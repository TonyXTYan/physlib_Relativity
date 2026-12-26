# AGENTS.md

## Project

Lean 4 reference proofs for special and general relativity: boosts, Doppler shift and aberration, accelerated observers, and light and orbits around a Schwarzschild black hole. It adds what Physlib does not have yet and builds on Tony's [Physlib fork](https://github.com/TonyXTYan/physlib), pinned by commit. The Lake package is `PhysLib_Relativity` and the library is `PhysLibRelativity`, both with a capital L.

The repository is public: name no private repository and no unreleased project in its files, commits or pull requests.

**Look a result up in [docs/README.md](docs/README.md)**, the plain-text reference made from the compiled library: `grep` in `docs/declarations.tsv` finds a theorem by name or keyword, and its page gives the statement with every hypothesis. The [README](README.md) says what is proved and under which conditions.

Folders in `PhysLibRelativity/`: `SR` and `GR`. Units `c = 1` and `G = 1`, signature `(+, −, …, −)` as in Physlib. Proofs about the algorithms of [SRKit](https://github.com/TonyXTYan/SRKit) and [GRKit](https://github.com/TonyXTYan/GRKit) go in the `lean/` folder of each kit, not here.

## Build and check

```sh
lake exe cache get                               # prebuilt Mathlib
lake build                                       # or one file: lake build PhysLibRelativity.GR.RayFate
lake env lean scripts/CheckAxioms.lean           # no sorry, standard axioms only
lake env lean --run scripts/AgentDocs.lean       # writes docs/ again; commit the result
```

- Write `docs/` again, after `lake build`, whenever a statement or a docstring changes or a file is added. Never edit `docs/` by hand. CI fails if it is out of date, and prints the missing change as a patch.
- CI (`.github/workflows/lean.yml`) runs the build, the axiom check and the `docs/` check on every push and pull request. Check locally first and push in batches. `docs-site.yml` makes the [website](https://tonyxtyan.github.io/physlib_Relativity/) again when the library or the README changes on `main`.

## Proofs

- No `sorry`, no `native_decide` and no added axioms: only `propext`, `Classical.choice` and `Quot.sound`. Report the last line of the axiom check with each result.
- Say plainly which steps are still hypotheses, in the docstring, in the README row and in the pull request. A hypothesis that no object can meet proves nothing: check that something satisfies it.
- Design the proof before you write it, and look in Mathlib and Physlib first, so that nothing is proved twice.
- A new file starts with this header, is imported in `PhysLibRelativity.lean`, and gets a row or a mention in the README table of its topic:

  ```
  /-
  Copyright (c) 2026 Tony Yan. All rights reserved.
  Released under Apache 2.0 license as described in the file LICENSE.
  -/
  ```

## Where work goes

- General, reusable results belong here. Results for one paper or one program stay with that paper or program. Work meant for Physlib itself goes through the [fork](https://github.com/TonyXTYan/physlib).
- Prefer a Lake dependency or a fork over copied code. Forks keep the upstream names.
- The `physlib_*` libraries share one Physlib commit and one version of Lean and Mathlib, so that they can be used together. Don't move these pins in one library alone.

## Branches and pull requests

- `main` is Tony's. Work on a topic branch (`formalise/<topic>`, `fix/<topic>`, `docs/<topic>`) and open a pull request. It is merged only when its checks pass and Tony has agreed, for that pull request or in advance.
- GRKit's proofs pin a commit of this library. If you rename or restate a theorem, say so in the pull request, so that the pin can move with the change.
- Keep edits small and to the point, with no broad refactors unless asked. If an instruction is ambiguous and a wrong guess would be hard to undo, ask Tony first.

## Writing and decision records

- Write docs, comments and other text in British English.
- Settled decisions go in `.ai/memory/results/<yyyy-mm-dd>-<topic>.md`, each opening with its date and status, then the decision. Record one only when Tony asks for it or accepts it. What is built but still waits for his decision goes in `.ai/memory/project_<topic>.md`.
- When a result is superseded, move it to `.ai/memory/deprecated/` and prepend `> DEPRECATED YYYY-MM-DD: superseded by results/<new-file>.md: <reason>`. Never delete memory or deprecated files.

## AI workspace

- `.ai/` holds the agents' records; durable documentation goes in this file, the README or the docstrings. Read `.ai/memory/MEMORY.md` first: it is the index, one line for each file. Open only the files that a task needs, and add a line for every new one.
- `.ai/` is as public as the code: no private repository or project names, no paths of anyone's computer and no unpublished data, in notes and in commit messages.
- Session notes go in `.ai/sessions/<yyyy-mm-dd>-<topic>/`.
