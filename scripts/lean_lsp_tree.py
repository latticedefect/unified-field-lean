# /// script
# requires-python = ">=3.12"
# dependencies = ["lean-lsp-mcp==0.33.0"]
# ///
"""The lean-lsp MCP server for this tree: lean-lsp-mcp 0.33.0 with its search covering every folder on disk.

Run by `.mcp.json` as `uv run --script scripts/lean_lsp_tree.py`. Every other lean-lsp tool is unchanged. Upstream's
`lean_local_search` stops reading at 8 x `limit` matches, so which folders it reports changes from run to run; it matches
only the beginning of a name; and it follows the last file opened into a nested project (`.lake/ym_gap`, the lakefiles
under `intake/`) and then searches that project alone. Here:

* `lean_local_search` reads every Lean file, matches the query anywhere in a declaration's name, and reports how many
  matches each folder holds;
* `lean_tree_search` searches the text itself (statements, comments, numbers, notes, Sage, Python) by regular expression.

Both always search the whole tree unless a folder is named, and report the number of files read.
"""

from __future__ import annotations

import asyncio
import json
import os
import re
import subprocess
import sys
from collections import Counter
from itertools import zip_longest
from pathlib import Path
from typing import Annotated, Literal

TREE = Path(__file__).resolve().parents[1]
os.environ.setdefault("LEAN_PROJECT_PATH", str(TREE))

from mcp.types import ToolAnnotations  # noqa: E402
from pydantic import Field  # noqa: E402

import lean_lsp_mcp  # noqa: E402
from lean_lsp_mcp import server  # noqa: E402
from lean_lsp_mcp.file_utils import build_lean_path_policy  # noqa: E402
from lean_lsp_mcp.models import LocalSearchResult, LocalSearchResults, ToolOutputModel  # noqa: E402
from lean_lsp_mcp.search_utils import _resolve_namespaces  # noqa: E402
from lean_lsp_mcp.tool_registry import tool  # noqa: E402
from lean_lsp_mcp.tools import search as upstream  # noqa: E402
from lean_lsp_mcp.utils import LeanToolError  # noqa: E402

RG = ["rg", "--no-ignore", "--hidden", "--color", "never", "-g", "!.git/", "-g", "!/.lake/build/"]
# Compiled or binary files, which hold no text to search. PDFs are among them.
BINARY = "*.{pdf,png,jpg,jpeg,gif,gz,tgz,zip,tar,xz,npy,npz,sobj,o,a,so,dylib,ilean,trace,hash}"
FILES = {
    "lean": ["-a", "-g", "*.lean"],
    "notes": ["-g", "!*.lean", "-g", "!*.olean*", "-g", f"!{BINARY}"],
    "all": ["-g", "!*.olean*", "-g", f"!{BINARY}"],
}
# Folders whose subfolders are bodies of work of their own, with the depth to which they are counted apart.
DEPTH = {("Vendor", "Whole"): 3, ("intake", "raw"): 3, ("Vendor",): 2, ("intake",): 2, ("Ports",): 2, (".lake",): 2}

NAME = r"(?:«[^»]*»|[^\s:(){}\[\]⦃⦄,«»])"
LEAD = (
    r"^\s*(?:/--.*?-/\s*)?(?:(?:open|set_option|omit|include)\b.*?\bin\s+)*(?:@\[.*\]\s*)?"
    r"(?:(?:public|protected|private|noncomputable|partial|unsafe|scoped|local|nonrec|meta)\s+)*"
    r"(?P<kind>theorem|lemma|def|axiom|class|instance|structure|inductive|abbrev|opaque|alias|irreducible_def)\s+"
    r"(?:inductive\s+)?(?:\(priority[^)]*\)\s*)?"
)
DECL = re.compile(LEAD + f"(?P<name>{NAME}+)")


def folder_of(file: str) -> str:
    parts = Path(file).parts[:-1]
    if not parts:
        return "(root)"
    depth = DEPTH.get(parts[:2], DEPTH.get(parts[:1], 1))
    return "/".join(parts[:depth])


def by_folder(files) -> dict[str, int]:
    return dict(Counter(map(folder_of, files)).most_common())


def shown(path: str) -> str:
    """The path relative to the tree; absolute for a file outside it (the Lean standard library)."""
    p = Path(path)
    return str(p.relative_to(TREE)) if p.is_relative_to(TREE) else str(p)


def in_tree(folder: str | None) -> Path:
    path = (TREE / Path(folder).expanduser()).resolve() if folder else TREE
    if not path.exists():
        raise LeanToolError(f"No such folder: {path}")
    return path


def ripgrep(args: list[str], roots: list[Path]) -> tuple[list[dict], int, list[str]]:
    """All matches, the number of files read, and the files that could not be read. Never stops early."""
    done = subprocess.run([*RG, "--json", *args, "--", *map(str, roots)], cwd=TREE, stdin=subprocess.DEVNULL,
                          capture_output=True)
    errors = done.stderr.decode("utf-8", "replace").splitlines()
    matches, read = [], None
    for raw in done.stdout.splitlines():
        event = json.loads(raw)
        if event["type"] == "match":
            matches.append(event["data"])
        elif event["type"] == "summary":
            read = event["data"]["stats"]["searches"]
    if read is None:  # the pattern was refused, or ripgrep did not run to the end
        raise LeanToolError("ripgrep did not finish: " + "\n".join(errors[:20]))
    return matches, read, errors


def text_of(field: dict) -> str:
    if "text" in field:
        return field["text"]
    import base64

    return base64.b64decode(field["bytes"]).decode("utf-8", "replace")


class TreeLocalResults(LocalSearchResults):
    total: int = Field(0, description="Declarations found in the source text, before `limit`")
    folders: dict[str, int] = Field(default_factory=dict, description="Declarations found in each folder, before `limit`")
    files_read: int = Field(0, description="Lean files read")
    unreadable: list[str] = Field(default_factory=list, description="Files that could not be read, so not searched")


class TextHit(ToolOutputModel):
    file: str
    line: int
    text: str


class TreeTextResults(ToolOutputModel):
    items: list[TextHit] = Field(default_factory=list, description="Matching lines, taking the folders in turn")
    total_files: int = Field(0, description="Files that match, before `limit`")
    total_lines: int = Field(0, description="Lines that match, before `limit`")
    folders: dict[str, int] = Field(default_factory=dict, description="Matching files in each folder, before `limit`")
    files_read: int = Field(0, description="Files read")
    next_offset: int | None = Field(None, description="Pass as `offset` for the next files; null when all are shown")
    unreadable: list[str] = Field(default_factory=list, description="Files that could not be read, so not searched")


def find_declarations(query: str, limit: int, root: Path):
    terms = query.split()
    if not terms:
        raise LeanToolError("Empty query.")
    # The source gives a name without its `namespace`, so look for the last component and narrow once it is known.
    last = terms[0].rstrip(".").rsplit(".", 1)[-1]
    policy = build_lean_path_policy(TREE)
    roots = [root] + ([policy.stdlib_root] if root == TREE and policy.stdlib_root else [])
    pattern = LEAD.replace("?P<kind>", "") + f"{NAME}*(?i:{re.escape(last)})"
    matches, read, errors = ripgrep([*FILES["lean"], "-e", pattern], roots)

    found, wanted = [], [t.casefold() for t in terms]
    for m in matches:
        decl = DECL.match(text_of(m["lines"]))
        if decl and last.casefold() in decl["name"].casefold():
            found.append((decl["name"].rstrip("."), decl["kind"], Path(text_of(m["path"])), m["line_number"]))

    def qualify(rows):
        lines: dict[Path, set[int]] = {}
        for _, _, path, line in rows:
            lines.setdefault(path, set()).add(line)
        spaces = {path: _resolve_namespaces(path, at) for path, at in lines.items()}
        full = [(".".join(filter(None, (spaces[p].get(n, ""), name))), kind, p, n) for name, kind, p, n in rows]
        return [(name.rsplit("_root_.", 1)[-1], kind, p, n) for name, kind, p, n in full]

    def rank(row):
        name, _, path, line = row
        base = name if "." in terms[0] else name.rsplit(".", 1)[-1]
        fold, file = base.casefold(), shown(str(path))
        place = 0 if fold == wanted[0] else 1 if fold.startswith(wanted[0]) else 2
        outside = file.startswith((".lake/packages/", "/"))
        return place, terms[0] not in base, outside, len(base), base, file, line

    if len(terms) > 1 or "." in terms[0]:
        found = [row for row in qualify(found) if all(t in row[0].casefold() for t in wanted)]
        best = sorted(found, key=rank)[:limit]
    else:
        best = qualify(sorted(found, key=rank)[:limit])
    items = [{"name": n, "kind": k, "file": policy.display_path(p)} for n, k, p, _ in best]
    return items, len(found), by_folder(policy.display_path(p) for _, _, p, _ in found), read, errors


@tool(
    "lean_local_search",
    annotations=ToolAnnotations(title="Local Search", read_only_hint=True, idempotent_hint=True, open_world_hint=False),
)
async def local_search(
    ctx: server.ToolContext,
    query: Annotated[str, Field(description="Any part of a declaration name; several words must all occur in it")],
    limit: Annotated[int, Field(description="Max matches listed (all are counted)", ge=1)] = 30,
    project_root: Annotated[str | None, Field(description="Folder to search instead of the whole tree")] = None,
) -> TreeLocalResults:
    """Search the declaration names of every Lean file in the tree (Vendor, Ports, intake, .lake sources, all of it),
    Mathlib and the standard library, ignoring case. `total` and `folders` count every match, listed or not: raise
    `limit` or name a folder to see the rest. For words in statements, comments or notes, use lean_tree_search."""
    query = query.strip()
    items, total, folders, read, errors = await asyncio.to_thread(find_declarations, query, limit, in_tree(project_root))
    status = upstream.IndexStatus.unavailable
    if project_root is None:
        items, status = await upstream._with_index_matches(items, query, limit, build_lean_path_policy(TREE))
    indexed = status in {upstream.IndexStatus.consulted, upstream.IndexStatus.warming}
    return TreeLocalResults(
        items=[LocalSearchResult(**item) for item in items],
        sources_searched=["source_text", "symbol_index"] if indexed else ["source_text"],
        index=status, total=total, folders=folders, files_read=read, unreadable=errors,
    )


def find_text(pattern: str, files: str, root: Path, limit: int, offset: int, lines_per_file: int):
    count = subprocess.run([*RG, "--stats", "-c", "-H", "--null", "-S", *FILES[files], "-e", pattern, "--", str(root)],
                           cwd=TREE, stdin=subprocess.DEVNULL, capture_output=True)
    out = count.stdout.decode("utf-8", "surrogateescape")
    errors = count.stderr.decode("utf-8", "replace").splitlines()
    read = re.search(r"^(\d+) files searched$", out, re.M)
    if read is None:
        raise LeanToolError("ripgrep did not finish: " + "\n".join(errors[:20]))
    counts = {shown(f): int(n) for f, n in re.findall(r"^([^\0\n]+)\0(\d+)$", out, re.M)}

    groups: dict[str, list[str]] = {}
    for file in sorted(counts, key=lambda f: (f.startswith(".lake/packages/"), f)):
        groups.setdefault(folder_of(file), []).append(file)
    order = [f for turn in zip_longest(*groups.values()) for f in turn if f is not None]
    page = order[offset : offset + limit]
    hits: dict[str, list[TextHit]] = {f: [] for f in page}
    if page:
        lines, _, more = ripgrep(["-S", "-a", "-m", str(lines_per_file), "-e", pattern], [TREE / f for f in page])
        errors += more
        for m in lines:
            text = text_of(m["lines"]).rstrip("\n")
            start = m["submatches"][0]["start"] if m["submatches"] else 0
            start = len(text.encode()[:start].decode("utf-8", "ignore"))
            cut = max(0, start - 100) if len(text) > 300 else 0
            file = shown(text_of(m["path"]))
            hits[file].append(TextHit(file=file, line=m["line_number"], text=text[cut : cut + 300].strip()))
    after = offset + len(page)
    return TreeTextResults(
        items=[h for f in page for h in hits[f]], total_files=len(order), total_lines=sum(counts.values()),
        folders=by_folder(order), files_read=int(read[1]), next_offset=after if after < len(order) else None,
        unreadable=errors,
    )


@tool(
    "lean_tree_search",
    annotations=ToolAnnotations(title="Tree Search", read_only_hint=True, idempotent_hint=True, open_world_hint=False),
)
async def tree_search(
    ctx: server.ToolContext,
    pattern: Annotated[str, Field(description="Regular expression (ripgrep), e.g. `196560` or `kissing|minimal vectors`; "
                                              "case is ignored unless it contains a capital")],
    files: Annotated[Literal["lean", "notes", "all"],
                     Field(description="`lean`; `notes`: every other text file (md, sage, py, tex, txt, json); or `all`")] = "all",
    folder: Annotated[str | None, Field(description="Folder to search instead of the whole tree")] = None,
    limit: Annotated[int, Field(description="Max files listed (all are counted)", ge=1, le=500)] = 40,
    offset: Annotated[int, Field(description="Files to skip: `next_offset` of the page before", ge=0)] = 0,
    lines_per_file: Annotated[int, Field(description="Matching lines listed per file", ge=1, le=50)] = 1,
) -> TreeTextResults:
    """Search the text of every file in the tree, no folder left out: statements, proofs, comments, key numbers, notes,
    Sage and Python, with Mathlib. `folders` counts the matching files in every folder, and the listing takes the folders
    in turn. Page with `offset`. PDFs and compiled files hold no text and are not read."""
    return await asyncio.to_thread(find_text, pattern, files, in_tree(folder), limit, offset, lines_per_file)


# The server collects its tools from the attributes of upstream's modules.
upstream.local_search = local_search
upstream.tree_search = tree_search
server.INSTRUCTIONS = """## Searching this tree
- **lean_local_search**: declaration names, any part of the name, in every folder on disk.
- **lean_tree_search**: any text in every folder on disk (statements, comments, numbers, notes, Sage, Python).
Both count the matches in every folder (`folders`), listed or not, and give paths relative to the tree's root.

""" + server.INSTRUCTIONS

if __name__ == "__main__":
    sys.exit(lean_lsp_mcp.main())
