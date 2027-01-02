# Start here

Number theory and physics as one theory, in Lean 4.

1. **[The overview](https://latticedefect.github.io/unified-field-lean/overview.html)**: the whole project on one page, with every result linked to its Lean. The same text is in [README.md](README.md).
2. **The one theory**, [OneTheory/Theory.lean](Vendor/Whole/Jan01/OneTheory/Theory.lean): the number theory, the physics and the bridges between them as a single theorem, one line to a result. The physics on its own is [Physics.lean](Physics.lean).
3. **The Lagrangian**, [OneLagrangian](Vendor/Whole/Jan01/OneLagrangian): one action on the lattice. Vary the electron and it is Dirac's equation, vary light and it is Maxwell's ([Action.lean](Vendor/Whole/Jan01/OneLagrangian/Action.lean),
   [Limit.lean](Vendor/Whole/Jan01/OneLagrangian/Limit.lean)); the strength of light is in [Between.lean](Vendor/Whole/Jan01/OneLagrangian/Between.lean).

To find a folder, [docs/ARCHITECTURE.md](docs/ARCHITECTURE.md). To find a thing by any of its names, [docs/SEARCH_VOCABULARY.md](docs/SEARCH_VOCABULARY.md). To build and check, [Verifying a result](README.md#verifying-a-result).

## Ask the repository

[scripts/guide_mcp.py](scripts/guide_mcp.py) is an MCP server that answers from the current pages and Lean. No clone is needed. With [uv](https://docs.astral.sh/uv/), in Claude Code:

```bash
claude mcp add unified-field-guide -- uv run --no-project https://raw.githubusercontent.com/latticedefect/unified-field-lean/main/scripts/guide_mcp.py
```

In any other MCP client, the command is `uv` with the arguments `run`, `--no-project` and that address.
