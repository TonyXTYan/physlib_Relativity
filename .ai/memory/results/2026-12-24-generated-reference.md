# Two references, both made from the compiled library

Date: 24 Dec 2026. Status: settled. Merged in [pull request 3](https://github.com/TonyXTYan/physlib_Relativity/pull/3).

- `docs/` is the plain-text reference for agents and `grep`, written by `scripts/AgentDocs.lean`. The build fails if it is out of date.
- The [website](https://tonyxtyan.github.io/physlib_Relativity/) is for people, made by `docs-site.yml` with doc-gen4 for this library alone. Names from Mathlib and Physlib link to their own projects.
- Both print the statements as Lean checked them. Where a docstring and a statement seem to differ, the statement counts.
- `scripts/AgentDocs.lean` and `scripts/docs_site.py` are the same files in the `physlib_*` libraries. Change them in all of them together.
