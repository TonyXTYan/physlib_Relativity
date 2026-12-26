# Light that falls in: rays with a finite life

Date: 25 Dec 2026. Status: settled. Merged in [pull request 4](https://github.com/TonyXTYan/physlib_Relativity/pull/4).

- `Ray` asks for `r > 0` at every affine parameter `l ≥ 0`. A ray that falls in reaches `r = 0` at a finite one, so the first versions of these theorems had conditions that no ray meets.
- `RayTo` is a ray on `[0, T)`. `RayTo.absorbed_of_sub`, `RayTo.absorbed_of_super` and `RayTo.stays_inside` replace the theorems of the same names under `Ray`. The escape theorems stay under `Ray`.
- Still a hypothesis: the radial equation inside the horizon. For `r > 2M` it follows from Physlib's metric. The critical case `b = 3√3 M` is not covered.
