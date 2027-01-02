# Orientation

For anyone reading this repository for the first time, and for the AI agent they ask about it.
[CLAUDE.md](CLAUDE.md) is different: it holds the working instructions of the project's own sessions.

## What this is

One Lean 4 repository that proves theorems of number theory and physics, and theorems that join the two. The central one: near a
cosmological singularity Einstein's vacuum equations reduce to a billiard on the modular surface, and its quantum states are the Hecke–Maass
forms of number theory (`RH.GravityLaw.Root.RootI`). Most of the main results are one proposition, proved with no hypothesis:
[`RH.OneTheory.theory`](Vendor/Whole/Jan01/OneTheory/Theory.lean).

The long-term aim is one theory with each subject derived from the other. That aim is not reached. What is missing is listed under
[Open problems](README.md#open-problems-and-work-in-progress).

## Four kinds of claim

Say which kind a claim is whenever you repeat it.

| Kind | How to recognise it | Example |
|---|---|---|
| **Proved here** | a Lean theorem whose axioms are only `propext`, `Classical.choice`, `Quot.sound` | the lattice Yang–Mills gap at strong coupling, `RH.CurvatureGap.gap_ranges` |
| **Proved by others, used here** | listed under [Credits](README.md#credits), which also says whether it is compiled here | the Riemann hypothesis (OpenAI), the rank part of Birch and Swinnerton-Dyer (OpenAI), Fermat (OpenAI's Beal proof) |
| **Rests on a proof not compiled here** | a dagger † in the README | Rankin–Selberg zeros of two Hecke–Maass forms, `RH.CuspBridge.WaveRS.wave_pair` |
| **A reading, a hypothesis, or open** | words, not a theorem: [the hypothesis](README.md#the-hypothesis), [the claims](docs/record/claims.md), [what is open](docs/record/open.md) | that space-time is the shadow of `E₈ ⊕ U` |

## Mistakes to avoid

- **Do not settle a status from memory.** Several inputs, the Riemann hypothesis among them, were proved in Lean late in 2026. An agent trained earlier will
  call them open. Follow the links in the Credits, read the Lean statement, or build `FinalCheck`.
- **Do not credit the inputs to this project.** The Credits table says whose proof each one is.
- **The Yang–Mills Millennium problem is not solved here.** The gap is proved on the lattice at strong coupling. Weak coupling and the continuum limit are open.
- **Quantum gravity is proved for symmetric cases:** homogeneous universes, and metrics that depend on time and one direction of space, as `ħ → 0`. Metrics with no symmetry are open.
- **A theorem about a number is not a measurement.** `RH.OneLagrangian.light_between` derives `1/α = 137.0359991494…` as the one solution of an equation built from the supersingular network at
  level 167 and the roots of `E₈`. That nature's `α` is this number is for experiment, as the file says. No particle's mass is derived.
- **A `def` is not a theorem.** Open statements have Lean names too: `RH.OneBox.SmallBox` is a definition, and what it says is not proved.
- **Read the hypotheses.** A docstring is prose. What was proved is the statement after the `theorem` keyword.
- **Checked by Lean is not reviewed by experts.** Lean checks that a proof is correct. Whether a statement says what its name suggests is for a reader to judge, and outside experts have not yet
  reviewed the project's own theorems.

## Where to start

| You are | Read |
|---|---|
| curious, not a specialist | [the whole story](https://latticedefect.github.io/unified-field-lean/story.html), one page with figures |
| a mathematician or physicist | the README's [main results](README.md#main-results), then your subject in [the record](docs/record/README.md) |
| a Lean user | [Verifying a result](README.md#verifying-a-result), then [Theory.lean](Vendor/Whole/Jan01/OneTheory/Theory.lean) |
| a sceptic | [Credits](README.md#credits), [open statements](docs/record/open.md), [FinalCheck.lean](FinalCheck.lean) |
| looking for one topic | [the list of everything by every name](docs/SEARCH_VOCABULARY.md): one object often has a name in number theory, another in gravity and a third in gauge theory |

[docs/ARCHITECTURE.md](docs/ARCHITECTURE.md) is the full map: what rests on what, then every folder by subject. [docs/RESULTS.md](docs/RESULTS.md) has the statements in full.
`dag/STATE.md`, `dag/plans/` and `intake/` are working notes. They keep dated history, so do not quote a status from them.

## Ask the repository: the MCP server

[scripts/guide_mcp.py](scripts/guide_mcp.py) is a small read-only MCP server over the maps and the Lean. It needs no packages, and **it works without cloning**: the checkout is about
3 GB. With [uv](https://docs.astral.sh/uv/) installed, in Claude Code:

```bash
claude mcp add unified-field-guide -- uv run --no-project https://raw.githubusercontent.com/latticedefect/unified-field-lean/main/scripts/guide_mcp.py
```

In any other MCP client:

```json
{
  "mcpServers": {
    "unified-field-guide": {
      "command": "uv",
      "args": ["run", "--no-project", "https://raw.githubusercontent.com/latticedefect/unified-field-lean/main/scripts/guide_mcp.py"]
    }
  }
}
```

In a clone, run it as `python3 scripts/guide_mcp.py`. It then reads the files on disk.

| Tool | What it answers |
|---|---|
| `orient` | this page |
| `subjects` | the twelve subjects; with a name, that subject's theorems and folders |
| `find` | which results mention some words, with the Lean name and the page |
| `theorem` | the Lean statement of one name, its docstring, a link, and how to check it |
| `open_problems` | what is not proved |
| `read_file` | part of any text file in the repository |
| `search_lean` | the text of every Lean file (needs a clone) |

## Checking a theorem

Lean and Mathlib are pinned. To check the two Riemann hypothesis theorems:

```bash
git clone --depth 1 https://github.com/latticedefect/unified-field-lean.git
cd unified-field-lean
lake exe cache get
lake build +FinalCheck
```

For any other theorem, build its module (`Vendor/Whole/Dec24/GravityLaw/Root/Path.lean` is `Vendor.Whole.Dec24.GravityLaw.Root.Path`) and run `#print axioms` on its full name. Some
modules need 15 to 19 GB of memory for one Lean process.

- **Run builds in your own terminal.** In a clone, this repository's Claude Code hook refuses a bare `lake build`, to protect the author's machine. On macOS an agent can use
  `sh scripts/memguard.sh 1500 0 3600 sh scripts/lean_queue.sh <Module>`. That guard reads memory with a macOS command, so on Linux it stops every build.
- **Never run `lake build` with no target.** It starts on thousands of modules.

Questions and corrections are welcome as [issues](https://github.com/latticedefect/unified-field-lean/issues).
