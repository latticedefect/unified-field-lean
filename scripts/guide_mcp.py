# /// script
# requires-python = ">=3.9"
# dependencies = []
# ///
"""guide_mcp.py: a read-only MCP server that shows a visitor round this repository. Standard library only.

With no clone, the files are read from GitHub as they are asked for:
    uv run --no-project https://raw.githubusercontent.com/latticedefect/unified-field-lean/main/scripts/guide_mcp.py
In a clone, the files are read from disk:
    python3 scripts/guide_mcp.py

It holds no facts of its own. Every answer is cut from AGENTS.md, README.md, docs/ and the Lean, so it is as current as they are. It speaks MCP over stdin and stdout, one JSON
message to a line, writes nothing to disk, and reads only files that git tracks. What its tools do is in AGENTS.md.
"""
import json
import math
import posixpath
import re
import subprocess
import sys
import urllib.error
import urllib.parse
import urllib.request
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

REPO = "latticedefect/unified-field-lean"
RAW = f"https://raw.githubusercontent.com/{REPO}/main/"
BLOB = f"https://github.com/{REPO}/blob/main/"
try:
    HERE = Path(__file__).resolve().parents[1]
    ROOT = HERE if (HERE / "docs/ARCHITECTURE.md").is_file() and (HERE / ".git").exists() else None
except (NameError, IndexError):
    ROOT = None

MAP = "docs/ARCHITECTURE.md"
# The maps `find` reads, the ones that state results first. The dated notes are left out: they keep superseded statuses.
PAGES = ["README.md", "docs/RESULTS.md", "docs/record/open.md", MAP, "docs/record/standing.md", "docs/record/dictionary.md", "docs/record/claims.md", "docs/SEARCH_VOCABULARY.md",
         "docs/record/gravity.md", "docs/record/gauge-theory.md", "docs/record/networks-and-waves.md", "docs/record/primes-and-zeta.md", "docs/record/arithmetic.md",
         "docs/record/hodge-and-frobenius.md", "docs/record/lattices-and-codes.md", "docs/record/the-step.md", "docs/record/positive-geometry.md", "docs/record/collatz.md"]
TEXT = {".lean", ".md", ".txt", ".tex", ".py", ".sage", ".sh", ".yaml", ".yml", ".toml", ".json", ".tsv", ".csv", ".js", ".html", ""}
KINDS = "theorem|lemma|def|structure|abbrev|class|inductive|instance|opaque|axiom"
DECL = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|public|nonrec|scoped|unsafe|partial)\s+)*(" + KINDS + r")\s+([^\s:({\[]+)")
LIMIT = 24000  # characters in one answer


class Problem(Exception):
    """Something to tell the person asking, not a fault of the server."""


# ---- reading files, from disk or from GitHub ----

_cache = {}


def git(*args):
    r = subprocess.run(["git", "-C", str(ROOT), *args], stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    if r.returncode > 1:
        raise Problem("git: " + r.stderr.decode("utf-8", "replace").strip()[:300])
    return r.stdout.decode("utf-8", "replace")


def load(path):
    """The text of one tracked file."""
    path = posixpath.normpath(path.strip().replace("\\", "/"))
    if path.startswith(("/", "..")) or path == ".":
        raise Problem("Give a path inside the repository, such as docs/RESULTS.md.")
    if posixpath.splitext(path)[1].lower() not in TEXT:
        raise Problem(f"{path} is not a text file. See it at {BLOB}{urllib.parse.quote(path)}")
    if ROOT:
        f = (ROOT / path).resolve()
        if ROOT not in f.parents or not f.is_file() or not git("ls-files", "--", ":(literal)" + path).strip():
            raise Problem(f"No tracked file {path}.")
        return f.read_text(encoding="utf-8", errors="replace")
    if path not in _cache:
        try:
            with urllib.request.urlopen(RAW + urllib.parse.quote(path), timeout=30) as r:
                _cache[path] = r.read().decode("utf-8", "replace")
        except urllib.error.HTTPError as e:
            raise Problem(f"No file {path} on GitHub." if e.code == 404 else f"GitHub answered {e.code} for {path}. Try again shortly.")
        except OSError as e:
            raise Problem(f"Could not reach GitHub for {path}: {e}")
    return _cache[path]


def link(path, line=None):
    return BLOB + urllib.parse.quote(path) + (f"#L{line}" if line else "")


def absolute(text, page):
    """Relative links of a page made into full ones, so they still work outside it."""
    def fix(m):
        t = m.group(1)
        if re.match(r"[a-z]+:", t):
            return m.group(0)
        p, _, a = t.partition("#")
        p = posixpath.normpath(posixpath.join(posixpath.dirname(page), p)) if p else page
        return f"]({BLOB}{p}{'#' + a if a else ''})"
    return re.sub(r"\]\(([^)\s]+)\)", fix, text)


def sections(text):
    """(level, heading, body) for each heading of a page, a body running to the next heading of its level or above."""
    L = text.split("\n")
    heads, fence = [], False
    for i, l in enumerate(L):
        if l.startswith("```"):
            fence = not fence
        m = None if fence else re.match(r"(#{1,6}) (.+)", l)
        if m:
            heads.append((i, len(m.group(1)), m.group(2).strip()))
    for k, (i, lv, h) in enumerate(heads):
        end = next((j for j, v, _ in heads[k + 1:] if v <= lv), len(L))
        yield lv, h, "\n".join(L[i + 1:end]).strip()


def section(page, heading):
    for _, h, body in sections(load(page)):
        if h.lower() == heading.lower():
            return body
    raise Problem(f"{page} no longer has a section '{heading}'. Read the page with read_file.")


# ---- the tools ----

def orient():
    where = f"this clone, {ROOT}" if ROOT else f"GitHub, {REPO} at main (no clone here, so search_lean is off)"
    return f"Reading from {where}.\n\n" + absolute(load("AGENTS.md"), "AGENTS.md")


def subject_list():
    on, out = False, []
    for lv, h, body in sections(load(MAP)):
        if lv == 2:
            on = h == "By subject"
        elif on and lv == 3:
            out.append((h, body))
    if not out:
        raise Problem(f"{MAP} no longer lists its subjects where this tool looks. Read the page with read_file.")
    return out


def subjects(name=""):
    S = subject_list()
    if not name.strip():
        rows = [f"- **{h}**: {absolute(b.split(chr(10) + chr(10))[0].replace(chr(10), ' '), MAP)}" for h, b in S]
        return "The subjects. Ask again with a word of a name for that subject's theorems and folders.\n\n" + "\n".join(rows)
    w = words(name)
    best = max(S, key=lambda s: sum(x in s[0].lower() for x in w))
    if not any(x in best[0].lower() for x in w):
        raise Problem(f"No subject is called '{name}'. They are: " + "; ".join(h for h, _ in S) + ". For a topic, use find.")
    return f"# {best[0]}\n\nFrom {link(MAP)}\n\n" + absolute(best[1], MAP)


STOP = set("the a an of in on for and or to is are was with by from at as it its this that what which how does do about any there be has have".split())


def words(q):
    w = [x for x in re.findall(r"[^\s,;:?!\"“”()]+", q.lower()) if x not in STOP]
    return w or [q.lower().strip()]


def warm(page):
    try:
        load(page)
    except Problem:
        pass


def entries():
    """Every bullet, table row and paragraph of the maps: (page, line, heading, text)."""
    if not ROOT and PAGES[-1] not in _cache:
        with ThreadPoolExecutor(8) as pool:
            list(pool.map(warm, PAGES))
    for page in PAGES:
        try:
            L = load(page).split("\n")
        except Problem:
            continue  # a page that has been renamed does not stop the search
        head, start, buf, fence = "", 0, [], False
        for i, l in enumerate(L + [""], 1):
            fence ^= l.startswith("```")
            new = l.startswith("| ") or re.match(r"\s{0,3}([-*]|\d+\.) ", l)
            if buf and (new or not l.strip() or l.startswith(("#", "```"))):
                yield page, start, head, " ".join(buf)
                buf = []
            if fence or l.startswith(("```", "|-", "|:", "| -")) or not l.strip():
                continue
            if l.startswith("#"):
                head = l.lstrip("# ").strip()
                continue
            if not buf:
                start = i
            buf.append(l.strip())


LEAN_NAME = re.compile(r"`[\w.']*[a-zA-Z]{2}[\w.']*[_A-Z.][\w.']*`")  # an entry that names a theorem comes before one that introduces a page
HEADLINES = ("Physics", "Number theory", "Connections", "Joining the two")  # the tables of main results


def find(query, limit=12):
    w = words(query)
    E = [(p, n, h, t, (h + " " + t).lower()) for p, n, h, t in entries()]
    df = {x: sum(x in low for *_, low in E) for x in w}
    hits = []
    for p, n, h, t, low in E:
        got = [x for x in w if x in low]
        if got:
            s = sum(math.log(1 + len(E) / df[x]) * (1.3 if x in t.lower() else 1) for x in got) * (len(got) / len(w))
            s *= 1.0 - 0.02 * PAGES.index(p) + (0.5 if LEAN_NAME.search(t) else 0) + (0.3 if h in HEADLINES else 0) - min(len(t), 3000) / 20000
            hits.append((s, p, n, h, t))
    if not hits:
        raise Problem(f"The maps do not mention '{query}'. Try the name it has in another subject (number theory, gravity, gauge theory), one word at a time"
                      + (", or search_lean." if ROOT else ", or search_lean in a clone."))
    hits.sort(key=lambda x: -x[0])
    out, seen = [], set()
    for s, p, n, h, t in hits:
        key = re.sub(r"\W+", "", re.sub(r"\]\([^)]*\)", "", t))[:90]
        if key in seen:
            continue
        seen.add(key)
        t = absolute(t, p)
        out.append(f"**{h}** ({link(p, n)})\n{t if len(t) < 1500 else t[:1500].rstrip() + '…'}")
        if len(out) >= max(1, min(int(limit), 40)):
            break
    gone = [x for x in w if not df[x]]
    return (f"{len(hits)} entries mention it; the best {len(out)}. † marks a step that uses a proof not compiled here.\n"
            + (f"Not mentioned anywhere: {', '.join(gone)}.\n" if gone else "") + "\n" + "\n\n".join(out))


def statement(text, n):
    """What the declaration at line n says: (kind, full name, docstring, statement)."""
    L = text.split("\n")
    m = DECL.match(L[n - 1])
    kind, name = m.group(1), m.group(2)
    scope = []  # the namespaces and sections open at that line
    for l in L[:n - 1]:
        if k := re.match(r"(?:noncomputable\s+|public\s+|@\[expose\]\s+)*(namespace|section)\b\s*(\S*)", l):
            scope.append((k.group(1), k.group(2)))
        elif re.match(r"end\b", l) and scope:
            scope.pop()
    full = name[7:] if name.startswith("_root_.") else ".".join([s for k, s in scope if k == "namespace" and s] + [name])
    i = n - 2
    while i >= 0 and (L[i].lstrip().startswith("@[") or re.match(r"(set_option|open|omit|include)\b.*\bin\s*$", L[i])):
        i -= 1
    doc = ""
    if i >= 0 and L[i].rstrip().endswith("-/"):
        j = i
        while j >= 0 and not L[j].lstrip().startswith(("/--", "/-!", "/-")):
            j -= 1
        if j >= 0 and L[j].lstrip().startswith("/--"):
            doc = re.sub(r"^\s*/--\s*|\s*-/\s*$", "", "\n".join(L[j:i + 1]))
    body = []
    for l in L[n - 1:n + 119]:
        if body and (DECL.match(l) or l.startswith(("/--", "end ", "namespace ", "#"))):
            break
        # A theorem's statement ends at its proof. A definition is its body, so all of it is kept.
        if kind in ("theorem", "lemma") and re.search(r":=\s*(by\b.*)?$|:= (?!.*[,∧→↔])", l) and depth("\n".join(body + [l.split(":=")[0]])) == 0:
            body.append(l[:l.rindex(":=")].rstrip())
            break
        if kind in ("theorem", "lemma") and re.search(r"\bwhere\s*$", l):
            body.append(re.sub(r"\s*where\s*$", "", l))
            break
        body.append(l)
    return kind, full, doc.strip(), "\n".join(body).strip()


def depth(s):
    return sum(s.count(c) for c in "([{⟨") - sum(s.count(c) for c in ")]}⟩")


def declared(short):
    """Where a name is declared: (path, line)."""
    if ROOT:
        ours = [":(glob)*.lean", ":(glob)Vendor/**/*.lean", ":(glob)Theorems/**/*.lean", ":(glob)Definitions/**/*.lean", ":(glob)Certificates/**/*.lean"]
        rest = [":(glob)Solutions/**/*.lean", ":(glob)Ports/**/*.lean", ":(glob)intake/**/*.lean"]
        for where in (ours, rest):
            out = git("grep", "-nF", "-e", short, "--", *where)  # a plain word is the quickest search; DECL then keeps the declarations
            hits = []
            for l in out.split("\n"):
                p = l.split(":", 2)
                if len(p) == 3 and (m := DECL.match(p[2])) and m.group(2).split(".")[-1] == short:
                    hits.append((p[0], int(p[1])))
            if hits:
                return hits
        return []
    # With no clone: the Lean files that the maps link under this name, then those linked in an entry that mentions it.
    named, beside = [], []
    for p, _, _, t in entries():
        if re.search(r"(?<![\w'])" + re.escape(short) + r"(?![\w'])", t):
            under = re.findall(r"\[`(?:[^`]*\.)?" + re.escape(short) + r"`\]\(([^)#\s]+\.lean)", t)
            for to, fs in ((named, under), (beside, re.findall(r"\]\(([^)#\s]+\.lean)", t))):
                to += [posixpath.normpath(posixpath.join(posixpath.dirname(p), f)) for f in fs]

    def look(f):
        try:
            return [(f, i) for i, l in enumerate(load(f).split("\n"), 1) if (m := DECL.match(l)) and m.group(2).split(".")[-1] == short]
        except Problem:
            return []
    with ThreadPoolExecutor(8) as pool:
        return [h for hs in pool.map(look, list(dict.fromkeys(named + beside))[:24]) for h in hs]


def credit(full, path):
    """The row of the README's Credits for this declaration, if it has one: the same file, or the full name."""
    for row in section("README.md", "Credits").split("\n"):
        if row.startswith("| ") and (f"[`{full.split('.')[-1]}`]({path})" in row or f"`{full}`" in row):
            return absolute(row, "README.md")
    return ""


def theorem(name):
    name = name.strip().strip("`")
    if not re.fullmatch(r"[^\s/\\\"]+", name):
        raise Problem("Give one Lean name, such as wilson_loop_area or RH.CurvatureGap.gap_ranges. For words, use find.")
    short = name.split(".")[-1]
    found = [(f, n, *statement(load(f), n)) for f, n in declared(short)[:40]]
    if "." in name:
        exact = [x for x in found if x[3] == name or x[3].endswith("." + name)]
        other = [] if exact else found
        found = exact or found
    else:
        other = []
    if not found:
        raise Problem(f"No declaration called {short}" + (" in the tracked Lean." if ROOT else " in the files that the maps link to. A clone searches every file. Here, try find.")
                      + " Some names in the notes belong to proofs by others that are cited and not in this repository.")
    found.sort(key=lambda x: (x[2] not in ("theorem", "lemma"), x[0] if ROOT else ""))
    out = [f"No declaration is called exactly {name}. With the same last part:"] if other else []
    for f, n, kind, full, doc, st in found[:4]:
        b = [f"## {full}", f"{kind}, {link(f, n)}"]
        if kind not in ("theorem", "lemma", "instance"):
            b.append(f"**This is a {kind}, not a theorem.** It gives something a name. If it is a statement, its being here does not say that it is proved.")
        if f.startswith("intake/"):
            b.append("This file is a copy of an outside source or a working file, kept under intake/.")
        elif f.startswith(("Ports/", "Vendor/FLT/")):
            b.append("This is a proof by others, adapted to this version of Lean. README.md, Credits, says whose.")
        if c := credit(full, f):
            b.append("**The proof is by others.** From Credits in README.md:\n" + c)
        if doc:
            b.append("What its docstring says (prose, not checked by Lean):\n> " + doc[:2500].replace("\n", "\n> "))
        b.append("What the Lean says:\n```lean\n" + (st if len(st) < 6000 else st[:6000] + "\n-- cut here; read the rest with read_file") + "\n```")
        if kind in ("theorem", "lemma"):
            b.append(f"To check it, build `{f[:-5].replace('/', '.')}` and run `#print axioms {full}`. Proved means only propext, Classical.choice and Quot.sound appear. "
                     "This server has not run that. Whatever stands in brackets between the name and the conclusion is assumed, not proved.")
        out.append("\n\n".join(b))
    if not ROOT:
        out.append("Looked only in the files that the maps link to. Other declarations may share this last name; a clone searches every file.")
    if len(found) > 4:
        out.append("Also: " + ", ".join(f"{x[3]} ({x[0]}:{x[1]})" for x in found[4:20]))
    return "\n\n".join(out)


def open_problems():
    return ("# What is not proved\n\nFrom README.md. The full list, with the Lean name of each open statement, is docs/record/open.md: " + link("docs/record/open.md")
            + "\n\n" + absolute(section("README.md", "Open problems and work in progress"), "README.md")
            + "\n\n# The hypothesis about nature, which is not a theorem\n\n" + absolute(section("README.md", "The hypothesis"), "README.md"))


def read_file(path, start=1, lines=200):
    L = load(path).split("\n")
    start, lines = max(1, int(start)), max(1, min(int(lines), 800))
    if start > len(L):
        raise Problem(f"{path} has {len(L)} lines.")
    part, size, i = [], 0, start - 1
    while i < min(len(L), start - 1 + lines) and (not part or size + len(L[i]) < LIMIT - 600):
        part.append(L[i][:LIMIT - 600])
        size += len(part[-1]) + 1
        i += 1
    more = f" Continue with start={i + 1}." if i < len(L) else ""
    return f"{path}, lines {start} to {i} of {len(L)}. {link(path)}{more}\n\n" + "\n".join(part)


def search_lean(pattern, folder="", limit=40):
    if not ROOT:
        raise Problem("search_lean needs a clone, because GitHub does not serve text search without an account. Use find, or clone the repository (about 3 GB) and run "
                      "python3 scripts/guide_mcp.py in it. In a browser: https://github.com/search?type=code&q=" + urllib.parse.quote(f"repo:{REPO} {pattern}"))
    folder = posixpath.normpath(folder.strip().strip("/")) if folder.strip().strip("/") else ""
    if folder.startswith("..") or folder.startswith(":"):
        raise Problem("Give a folder inside the repository, such as Vendor/Whole/Dec24.")
    out = [l for l in git("grep", "-nIiE", "-e", pattern, "--", f":(glob){folder + '/' if folder else ''}**/*.lean", ":!work_unit*").split("\n") if l]
    if not out:
        raise Problem(f"No Lean file matches {pattern}" + (f" under {folder}" if folder else "") + ". It may be here under another name: try find.")
    rank = ("Vendor/Whole", "Physics", "Theorems", "Definitions", "Solutions", "Vendor", "Ports")
    out.sort(key=lambda l: (next((i for i, r in enumerate(rank) if l.startswith(r)), 9), not re.search(r":\s*(theorem|lemma)\b", l)))
    limit = max(1, min(int(limit), 200))
    return f"{len(out)} lines match; {min(limit, len(out))} shown, this project's own Lean first.\n\n" + "\n".join(l[:300] for l in out[:limit])


S, N = {"type": "string"}, {"type": "integer"}
TOOLS = [
    (orient, "Start here. What this repository is, the four kinds of claim in it (proved here, proved by others, resting on a proof not compiled here, hypothesis or open), mistakes to avoid, "
             "and where to read next. Call it before answering any question about the repository.", {}, []),
    (subjects, "The subjects of the repository. With a name (gravity, gauge, zeta, elliptic, lattices, Collatz…), that subject's theorems, their Lean names and folders.",
     {"name": {**S, "description": "A word of the subject's name. Leave it out for the list."}}, []),
    (find, "Search the project's own maps for results about a topic, in plain words. Gives the statement, its scope and where it is written. Use it before saying that something is not here: "
           "the same object often has another name in another subject.",
     {"query": {**S, "description": "A few words, such as 'mass gap SU(3)' or 'congruent numbers'."}, "limit": {**N, "description": "How many entries, 12 if left out."}}, ["query"]),
    (theorem, "The exact Lean statement of one declaration, with its docstring, a link and how to check it. Use it before saying what a theorem proves. It says when a name is a definition and not a theorem.",
     {"name": {**S, "description": "A Lean name, full or its last part: gap_ranges, RH.GravityLaw.Root.RootI."}}, ["name"]),
    (open_problems, "What is not proved: the open problems, the work in progress, and the hypothesis about nature that the project keeps apart from its theorems.", {}, []),
    (read_file, "Read part of one text file of the repository, such as README.md, docs/RESULTS.md or a Lean file.",
     {"path": {**S, "description": "From the top of the repository."}, "start": {**N, "description": "First line, 1 if left out."}, "lines": {**N, "description": "How many lines, 200 if left out."}}, ["path"]),
    (search_lean, "Search the text of every tracked Lean file with an extended regular expression, ignoring case. Needs a clone.",
     {"pattern": S, "folder": {**S, "description": "Only under this folder."}, "limit": {**N, "description": "How many lines, 40 if left out."}}, ["pattern"]),
]
BY_NAME = {f.__name__: (f, props, req) for f, _, props, req in TOOLS}
INSTRUCTIONS = ("A guide to github.com/latticedefect/unified-field-lean: number theory and physics in Lean 4. Call `orient` first. Then `find` for a topic, `theorem` for an exact statement, and "
                "`open_problems` before saying that anything is solved. For each claim you repeat, say whether it is proved here, proved by others, rests on a proof not compiled here, or is a "
                "hypothesis. Do not settle a status from memory: several inputs were proved in late 2026.")
VERSIONS = ["2025-11-25", "2025-06-18", "2025-03-26", "2024-11-05"]


# ---- MCP ----

def call(name, args):
    if name not in BY_NAME:
        raise Problem(f"No tool {name}. There are: {', '.join(BY_NAME)}.")
    f, props, req = BY_NAME[name]
    if miss := [r for r in req if not str(args.get(r, "")).strip()]:
        raise Problem(f"{name} needs {', '.join(miss)}.")
    text = f(**{k: v for k, v in args.items() if k in props and v is not None})
    return text if len(text) <= LIMIT else text[:LIMIT] + "\n\n[Cut here. Use read_file on the page named above for the rest.]"


def answer(msg):
    m, p = msg.get("method"), msg.get("params") or {}
    if m == "initialize":
        v = p.get("protocolVersion")
        return {"protocolVersion": v if v in VERSIONS else VERSIONS[0], "capabilities": {"tools": {}},
                "serverInfo": {"name": "unified-field-guide", "version": "1.0.0"}, "instructions": INSTRUCTIONS}
    if m == "ping":
        return {}
    if m == "tools/list":
        return {"tools": [{"name": f.__name__, "description": d, "inputSchema": {"type": "object", "properties": props, "required": req},
                           "annotations": {"readOnlyHint": True, "openWorldHint": ROOT is None}} for f, d, props, req in TOOLS]}
    if m == "tools/call":
        try:
            return {"content": [{"type": "text", "text": call(p.get("name"), p.get("arguments") or {})}]}
        except Problem as e:
            return {"content": [{"type": "text", "text": str(e)}], "isError": True}
        except Exception as e:  # one bad call must not end the session
            return {"content": [{"type": "text", "text": f"The guide failed on this call: {type(e).__name__}: {e}"}], "isError": True}
    return None


def main():
    for s in (sys.stdin, sys.stdout):
        s.reconfigure(encoding="utf-8")
    for line in sys.stdin:
        if not line.strip():
            continue
        try:
            msg = json.loads(line)
        except ValueError:
            out = {"jsonrpc": "2.0", "id": None, "error": {"code": -32700, "message": "not JSON"}}
        else:
            if not isinstance(msg, dict) or "id" not in msg or "method" not in msg:
                continue  # a notification, or a reply: nothing to answer
            r = answer(msg)
            out = {"jsonrpc": "2.0", "id": msg["id"], **({"result": r} if r is not None else {"error": {"code": -32601, "message": f"no method {msg['method']}"}})}
        print(json.dumps(out, ensure_ascii=False), flush=True)


if __name__ == "__main__":
    main()
