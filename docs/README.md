# PhysLibRelativity: reference in plain text

Start here to look up what this library proves without running Lean or opening a browser. It covers
193 theorems and 51 definitions (with structures and instances) in
17 files.

**How to find something**

- By name or keyword: search `docs/declarations.tsv`, one line per declaration with the columns `name`,
  `kind`, `page`, `source` and `summary`. For example `grep -i boost docs/declarations.tsv`.
- By topic: use the list of files below. Each page follows its Lean file from top to bottom.
- By formula: search all pages, for example `grep -rn "Real.sqrt" docs/`.

**How to read an entry**

- The statement in the first code block is printed by Lean from the compiled library, with every variable
  and every hypothesis, also those that the source file declares once with `variable`. It is what is proved.
- `⋯` in a statement stands for a proof that Lean leaves out when it prints, never for a missing hypothesis.
- *Hypotheses* repeats the arguments that are propositions. A structure among the other arguments can carry
  more assumptions: they are the fields shown in its own entry.
- The text above the statement is the docstring from the source, a summary for readers. Where the two
  seem to differ, the statement counts.
- Definitions, structures and instances also show the text that defines them.
- A hypothesis is assumed, not proved. What the library as a whole assumes is in the
  [README](../README.md).

`lake env lean scripts/CheckAxioms.lean` checks that no declaration uses `sorry` or an axiom beyond
`propext`, `Classical.choice` and `Quot.sound`.

These files are generated: do not edit them. After a change to a statement or a docstring run
`lake build` and then `lake env lean --run scripts/AgentDocs.lean`, and commit the result. CI fails if
they are out of date.

**Files**

`GR/`

- [Local light cones and coordinate observers](PhysLibRelativity/GR/LocalLight.md): `PhysLibRelativity.GR.LocalLight`, 4 theorems, 1 definition
- [Link to Physlib's Schwarzschild metric](PhysLibRelativity/GR/PhyslibSchwarzschild.md): `PhysLibRelativity.GR.PhyslibSchwarzschild`, 7 theorems, 0 definitions
- [Light rays on a finite stretch of affine parameter](PhysLibRelativity/GR/RadialRay.md): `PhysLibRelativity.GR.RadialRay`, 18 theorems, 3 definitions
- [Where a light ray in the Schwarzschild exterior ends up](PhysLibRelativity/GR/RayFate.md): `PhysLibRelativity.GR.RayFate`, 23 theorems, 1 definition
- [Orbits in the Schwarzschild exterior: photon sphere and ISCO](PhysLibRelativity/GR/SchwarzschildOrbits.md): `PhysLibRelativity.GR.SchwarzschildOrbits`, 18 theorems, 5 definitions
- [Radial light rays in the Schwarzschild exterior](PhysLibRelativity/GR/SchwarzschildRadialNull.md): `PhysLibRelativity.GR.SchwarzschildRadialNull`, 11 theorems, 3 definitions
- [First-order Shapiro delay for moving endpoints](PhysLibRelativity/GR/ShapiroDelay.md): `PhysLibRelativity.GR.ShapiroDelay`, 2 theorems, 1 definition

- [SR](PhysLibRelativity/SR.md): `PhysLibRelativity.SR`, 2 theorems, 0 definitions

`SR/`

- [Aberration of light and the Doppler shift in any direction](PhysLibRelativity/SR/Aberration.md): `PhysLibRelativity.SR.Aberration`, 8 theorems, 0 definitions
- [A repeating two-station Bell schedule](PhysLibRelativity/SR/BellLocality.md): `PhysLibRelativity.SR.BellLocality`, 12 theorems, 9 definitions
- [Bell stations with uncertain positions and times](PhysLibRelativity/SR/BellRegion.md): `PhysLibRelativity.SR.BellRegion`, 11 theorems, 14 definitions
- [Event-ready trials at two stations](PhysLibRelativity/SR/BellTrial.md): `PhysLibRelativity.SR.BellTrial`, 12 theorems, 6 definitions
- [Hyperbolic motion and the Rindler horizon](PhysLibRelativity/SR/HyperbolicMotion.md): `PhysLibRelativity.SR.HyperbolicMotion`, 14 theorems, 4 definitions
- [Special-relativistic kinematics from Physlib's axis boosts](PhysLibRelativity/SR/Kinematics.md): `PhysLibRelativity.SR.Kinematics`, 22 theorems, 1 definition
- [A plane wave observed from a moving frame](PhysLibRelativity/SR/PlaneWave.md): `PhysLibRelativity.SR.PlaneWave`, 5 theorems, 1 definition
- [Retarded time for a bounded source](PhysLibRelativity/SR/RetardedTime.md): `PhysLibRelativity.SR.RetardedTime`, 13 theorems, 2 definitions
- [Non-collinear boosts: the Thomas–Wigner effect](PhysLibRelativity/SR/ThomasWigner.md): `PhysLibRelativity.SR.ThomasWigner`, 11 theorems, 0 definitions
