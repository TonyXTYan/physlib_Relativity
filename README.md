# physlib_Relativity

Lean reference proofs for special and general relativity, separate from the
SRKit and GRKit Rust implementations. Built on
[TonyXTYan/physlib](https://github.com/TonyXTYan/physlib) (fork of
leanprover-community/physlib), pinned to commit `9e41c32` (Lean `v4.36.0`), the
same pin as physlib_QuantumOptics. Physlib already has the Lorentz group, axis
and generalised boosts, proper time, an instantaneous twin paradox, causal
structure, and (in `PhyslibAlpha`) the Schwarzschild metric with its Ricci
tensor; this library adds results Physlib does not have yet.

**Read the proofs:** [documentation website](https://tonyxtyan.github.io/physlib_Relativity/), with every
statement and its hypotheses. AI agents: start at [docs/README.md](docs/README.md), the same reference as
plain text.

Units `c = 1` (and `G = 1` in GR), except for the plane waves below, which keep `c` explicit. The Lorentz
boosts use Physlib's `(+, −, …, −)` signature. The local light cone and Schwarzschild metric use
`(−, +, …, +)`.

## Contents

| Result | Lean | Status |
|---|---|---|
| Discrete causal gap bound for light reception by a receiver moving no faster than light (SRKit early rejection) | `SR.coordinateGapBound`, `SR.notReachedOfTooLittleAdvance` | proved (`Nat`) |
| Unique retarded time at a fixed receiver, with a sharp error bound of one source radius when using the centre of the enclosing ball. A periodic trajectory gives periodic light travel time. | `SR.RetardedTime.existsUnique`, `emission_bound`, `emission_bound_sharp`, `delay_periodic` | proved for a bounded trajectory on the whole real line with endpoint distance strictly less than elapsed time for every pair of distinct events. Travel time is metric distance. |
| Emission-time error is at most the sum of the absolute reported residual and its error bound, divided by 1 − β. Direct approach attains the lower arrival slope. | `SR.RetardedTime.arrival_dist_bounds`, `emission_error`, `emission_error_of_estimates`, `arrival_lower_sharp`, `emission_dist_le` | Requires displacement at most β times elapsed time, β < 1 and a fixed receiver. The residual error bound is an input and can include separate source, receiver, reception time and arithmetic errors. The result for two reception times also uses the bounded trajectory above. |
| Unit-energy future light directions give extreme radial rates v ± ‖p‖ with product −gʳʳ. For inward orientation in Kerr, every rate is negative iff Δ < 0 and the greatest is zero iff Δ = 0. | `GR.LocalLight.extrema`, `extrema_product`, `kerr_inward` | proved in a local orthonormal frame with dr = (v,p) and a nontrivial spatial inner product space. Kerr assumes v < 0 and gʳʳ = Δ/Σ with Σ > 0. No global escape claim. |
| Speed of a fixed-coordinate observer relative to the slice normal, β² = 1 − gₜₜ gᵗᵗ < 1 | `GR.LocalLight.coordinate_speed` | proved for positive lapse α, shift s, gₜₜ = −α² + ‖s‖² < 0 and gᵗᵗ = −1/α², using local velocity s/α |
| Rate of the first-order Shapiro delay for moving endpoints and a Gram determinant expression for its denominator | `GR.hasDerivAt_shapiroDelay`, `GR.shapiro_denominator` | assumes the one-way logarithmic delay and differentiable radius sum S and separation L with 0 ≤ L < S. The determinant formula requires a nonzero divisor. |
| Velocity addition `β₁ ⊕ β₂ = (β₁+β₂)/(1+β₁β₂)`: stays below `c`, `γ(β₁⊕β₂) = γ₁γ₂(1+β₁β₂)`, two collinear boosts compose to one boost (on vectors and in the Lorentz group) | `SR.addVel`, `SR.abs_addVel_lt_one`, `SR.γ_addVel`, `SR.boost_smul_boost_smul`, `SR.boost_mul_boost` | proved |
| Rapidities add: `tanh(r+s) = tanh r ⊕ tanh s`, `B(tanh r) B(tanh s) = B(tanh(r+s))` | `SR.tanh_add'`, `SR.boost_tanh_mul_boost_tanh` | proved |
| Time dilation (clock on `x = βt` has rest time `t/γ`), length contraction (lab length `L/γ`), relativity of simultaneity (`Δt' = −γβΔx`) | `SR.time_dilation`, `SR.length_contraction`, `SR.length_contraction_lab`, `SR.relativity_of_simultaneity`, `SR.relativity_of_simultaneity_ne` | proved |
| Longitudinal Doppler shift `√((1∓β)/(1±β))` for light along `±i` | `SR.γ_mul_one_sub`, `SR.γ_mul_one_add`, `SR.doppler_forward`, `SR.doppler_backward` | proved; light along the boost axis only, any direction in the next row |
| Doppler shift in any direction `ω' = γ(1 − β cos θ) ω` (transverse: `γω`); aberration `cos θ' = (cos θ − β)/(1 − β cos θ)`, stays in `[−1, 1]`; transverse components unchanged, `sin θ'` scales by the inverse Doppler factor; half-angle law `tan²(θ'/2) = ((1+β)/(1−β)) tan²(θ/2)`; headlight effect | `SR.doppler_general`, `SR.aberration`, `SR.abs_aberration_le`, `SR.transverse_unchanged`, `SR.sin_aberration`, `SR.aberration_halfAngle`, `SR.headlight` | proved; direction given by `kⁱ = cos θ · k⁰` (no null condition needed) |
| **Electromagnetic plane waves**. The wave vector (ω/c, (ω/c)s) is null and its Minkowski product with the event (ct,x) reproduces the harmonic phase. An axial boost gives both the measured frequency and the direction cosine. | [`SR.PlaneWave.phase`, `electricField_eq_profile`, `boost_observables`, `harmonic_electricField`](docs/PhysLibRelativity/SR/PlaneWave.md) | Physlib free space with c explicit, unit s, ω > 0 and subluminal boost for the observables. The general profile uses a nonzero phase scale. The +x harmonic check uses positive wave number. Polarisation is outside this result. |
| **Spacelike separation in a Bell test**. All pairs of events in the two station regions are spacelike separated exactly when the largest possible time difference is strictly below the minimum axial clearance. The two remote choice and outcome pairs stay spacelike under Lorentz transformations and translations | [`SR.Bell.Station.margin_iff`](docs/PhysLibRelativity/SR/BellRegion.md), [`Trial.separated_of_margin`, `Trial.reframe_separated_iff`, `Trial.Separated.local_tables`](docs/PhysLibRelativity/SR/BellTrial.md) | laboratory bounds on axial positions, clocks, switching and readout in 3+1 dimensions. Reducing response tables to local settings additionally assumes that remote dependence requires a causal path at fixed hidden state |
| **Event-ready schedule**. With stations at ±200 and heralds every 1000 units, separation is at least 394 and the maximum time difference is 70. Both notifications precede the respective choices and the trial intervals are disjoint | [`SR.Bell.station_budget`, `Timing.early`, `schedule`, `demo`](docs/PhysLibRelativity/SR/BellLocality.md), [`Schedule.window_unique`](docs/PhysLibRelativity/SR/BellTrial.md) | collinear stations with independent bounds per arm and trial. Position error ≤ 3, delay beyond light travel ≤ 10, clock error ≤ 5, switching ≤ 20 and readout ≤ 40. The example assumes these bounds and makes no claim about experimental rates or random settings |
| Thomas–Wigner effect: for boosts along different axes with nonzero speeds, `B_i B_j` has spatial entries `γ₁γ₂β₁β₂` and `0`, so it is not symmetric, not a boost along any axis, and `B_i B_j ≠ B_j B_i`; the composite frame velocity is `(β₁/γ₂, β₂)` versus `(β₁, β₂/γ₁)`: same speed, different direction | `SR.boost_mul_boost_apply_ij`, `SR.boost_mul_boost_not_symm`, `SR.boost_mul_boost_ne_boost`, `SR.boost_mul_boost_ne_comm`, `SR.inv_boost_mul_boost_smul_time`, `SR.composite_velocity_speed_eq`, `SR.composite_velocity_ne` | proved; the boost × rotation decomposition and the Wigner angle itself are not proved |
| Hyperbolic motion: worldline `x² − t² = 1/a²`, unit four-velocity, four-acceleration orthogonal with norm `−a²` (proper acceleration `\|a\|`), speed `tanh(aτ) < 1` | `SR.hypX_sq_sub_hypT_sq`, `SR.fourVelocity_norm`, `SR.fourAcceleration_norm`, `SR.fourVelocity_orthogonal_fourAcceleration`, `SR.abs_coordVelocity_lt_one` | proved (1+1 dimensions, plain real functions) |
| Accelerated receiver: a right-moving light ray from `(t₀, x₀)` is received at `τ` iff `x₀ − t₀ > 0`, `τ = −log(a(x₀ − t₀))/a` and the ray was sent no later than that, `t₀ ≤ t(τ)`; **Rindler horizon**: an event can influence the observer iff `t₀ < x₀` | `SR.receivesRightRay_iff`, `SR.causalPast_iff` | proved (1+1 dimensions; "causal" means `\|Δx\| ≤ Δt`) |
| Schwarzschild exterior, radial light: null condition `ṫ f = ±ṙ`; tortoise `dr*/dr = 1/f`; along any outgoing radial null curve `Δt = (r₂ − r₁) + 2M log((r₂−2M)/(r₁−2M))`; flat limit; divergence as `r₁ → 2M⁺`; equal coordinate spacing of arrivals and the static redshift ratio `√(f(r₁)/f(r₂))` | `GR.radialNull_iff`, `GR.hasDerivAt_tortoise`, `GR.outgoing_coordTime`, `GR.outgoing_coordTime_eq`, `GR.travelTime_flat`, `GR.tendsto_travelTime_horizon`, `GR.arrival_sub_arrival`, `GR.redshift_ratio` | proved; hypotheses: `M ≥ 0`, curve differentiable and in `r > 2M`, outgoing branch `ṫ f = ṙ`; static observer proper time `dτ = √f dt` taken as the definition; linked to PhyslibAlpha's `schwarzschild` metric in the last row |
| Schwarzschild orbits (equatorial, `ṙ² = E² − V`): photon sphere is the only circular light orbit, `r = 3M`, and the global maximum of `V_light` (unstable, value `L²/27M²`); light with impact parameter `b < 3√3 M` meets no turning point, and light with `b > 3√3 M` cannot be at `r = 3M`; massive circular orbits need `L²(r − 3M) = Mr²` and exist iff `r > 3M`, with `E² = (r − 2M)²/(r(r − 3M))`; exact Kepler law `Ω² = M/r³`; `V'' = 2M(r − 6M)/(r³(r − 3M))`, so stable iff `r > 6M` (**ISCO**), with `L² = 12M²`, `E² = 8/9` there; marginally bound at `r = 4M` | `GR.dVeffNull_eq_zero_iff`, `GR.VeffNull_le`, `GR.no_turning_point_of_lt`, `GR.photonSphere_forbidden_of_gt`, `GR.dVeff_eq_zero_iff`, `GR.exists_circular_iff`, `GR.Veff_circular`, `GR.kepler`, `GR.d2Veff_circular`, `GR.stable_iff`, `GR.isco_L2`, `GR.isco_E2`, `GR.marginally_bound` | proved; hypotheses: `M > 0`, conserved `E = fṫ`, `L = r²φ̇` (Killing vectors, not derived), equatorial motion |
| Where a light ray ends up, followed in time and not only by the potential. **Escape**: with `b < 3√3 M` an outgoing ray escapes from any start; with `b > 3√3 M` a ray that starts outside `r = 3M` escapes. **Falling in**: with `b < 3√3 M` every ingoing ray, and with `b > 3√3 M` every ray that starts inside `r = 3M`, passes the horizon `r = 2M` and every smaller radius, and ends at `r = 0`; the second kind never reaches `3M`. For `b = r sin ψ/√(1 − 2M/r)`, `b < 3√3 M` means `sin ψ < 3√3 M √(1 − 2M/r)/r`, the escape cone of a static source at `2M < r < 3M` | `GR.RayFate.Ray.escapes_of_sub`, `GR.RayFate.Ray.escapes_of_super`, `GR.RayFate.RayTo.absorbed_of_sub`, `GR.RayFate.RayTo.absorbed_of_super`, `GR.RayFate.RayTo.stays_inside`, `GR.RayFate.absorbed_sub`, `GR.RayFate.absorbed_super`, `GR.RayFate.escape_cone` | proved; hypotheses: `M > 0`, and `r̈ = −V'(r)/2` with `ṙ² = E² − V` at the start. The last row ties `ṙ² = E² − V` to Physlib's metric for `r > 2M` only; inside the horizon the same equation is assumed. The escape theorems are about rays with `r > 0` at every affine parameter `l ≥ 0`. The falling ones take any piece of a ray on `[0, T)`, or only the start, and continue it to its end. The critical case `b = 3√3 M` is not covered |
| Light rays from a start with `r > 0`: a ray exists, two rays with the same start agree, and a ray whose life is bounded continues to a maximal one, which can end only at `r = 0` | `GR.RayFate.exists_rayTo`, `GR.RayFate.RayTo.unique`, `GR.RayFate.RayTo.exists_maximal`, `GR.RayFate.MaximalRay.reaches` | proved; same radial equation, for any real `M` |
| Link to Physlib's `schwarzschild M` metric (PhyslibAlpha, proved Ricci-flat there): `f` is its `metricFn`; the radial null condition and both radial equations `ṙ² = E² − V` follow from its components `gComp` and `g(u,u) = −1` or `0`, on the equator for `r > 2M` | `GR.schwarzschild_metricFn_eq_lapse`, `GR.radialNull_iff_gComp`, `GR.radial_equation_massive`, `GR.radial_equation_null` | proved |

Proofs about the algorithms that [SRKit](https://github.com/TonyXTYan/SRKit) and
[GRKit](https://github.com/TonyXTYan/GRKit) run (arrival clocks, light delay, collisions, orbits,
Kerr, certified rounding) live with the code, in the `lean/` folder of each kit (for now on the branch `claude/dev`). They were written
here, in `PhysLibRelativity/Kits`, and moved on 23 December 2026; their history, and the notes on what
they turned up, end at commit
[`cadcb9e`](https://github.com/TonyXTYan/physlib_Relativity/tree/cadcb9e/PhysLibRelativity/Kits). GRKit's
proofs import this library for the Schwarzschild lapse.

No `sorry` and no added axioms: `scripts/CheckAxioms.lean` checks every
declaration in the library and fails unless it uses only `propext`,
`Classical.choice` and `Quot.sound`.

## Related libraries

These libraries share one Physlib commit and one version of Lean and Mathlib, so they can be used together:

- [physlib_QuantumMechanics](https://github.com/TonyXTYan/physlib_QuantumMechanics): general quantum
  mechanics, from square wells and spin to Bragg pulses and the CHSH inequality.
- [physlib_QuantumOptics](https://github.com/TonyXTYan/physlib_QuantumOptics): mode overlap, two-photon
  interference, squeezed light and frequency combs.
- [physlib_ColdAtoms](https://github.com/TonyXTYan/physlib_ColdAtoms): trapped gases, condensates and
  collisions of cold atoms.

An overview of all four is at [tonyxtyan.github.io/lean](https://tonyxtyan.github.io/lean/).

## Building

```
lake exe cache get   # prebuilt Mathlib, if your network allows cache.mathlib.org
lake build
lake env lean scripts/CheckAxioms.lean
```

After a change to a statement or a docstring, run `lake env lean --run scripts/AgentDocs.lean` and commit
`docs/`.

CI builds, checks axioms and checks that `docs/` is up to date on every push and pull request, using the
prebuilt Mathlib cache; superseded runs are cancelled. The website is made again when `main` changes.

The [SRKit regression cases](https://github.com/TonyXTYan/SRKit/blob/00a704982cdaf3304dabd6390a28bd120387a10e/crates/srkit-core/tests/accelerated_reception.rs)
exercise the implementation, including an accelerating receiver. These Lean
results prove mathematical statements, not floating-point correctness or game
scheduling behaviour.

Notes for agents who change this library: [AGENTS.md](AGENTS.md). Settled decisions: `.ai/memory/results/`.

## Licence

Released under the Apache License 2.0, the same licence as Physlib; see [LICENSE](LICENSE).
