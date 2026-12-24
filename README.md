# PhysLib_Relativity

Lean reference proofs for special and general relativity, separate from the
SRKit and GRKit Rust implementations. Built on
[TonyXTYan/physlib](https://github.com/TonyXTYan/physlib) (fork of
leanprover-community/physlib), pinned to commit `9e41c32` (Lean `v4.36.0`), the
same pin as physlib_QuantumOptics. Physlib already has the Lorentz group, axis
and generalised boosts, proper time, an instantaneous twin paradox, causal
structure, and (in `PhyslibAlpha`) the Schwarzschild metric with its Ricci
tensor; this library adds results Physlib does not have yet.

Units `c = 1` (and `G = 1` in GR). Signature `(+, −, …, −)` as in Physlib.

## Contents

| Result | Lean | Status |
|---|---|---|
| Discrete causal gap bound for light reception by a receiver moving no faster than light (SRKit early rejection) | `SR.coordinateGapBound`, `SR.notReachedOfTooLittleAdvance` | proved (`Nat`) |
| Velocity addition `β₁ ⊕ β₂ = (β₁+β₂)/(1+β₁β₂)`: stays below `c`, `γ(β₁⊕β₂) = γ₁γ₂(1+β₁β₂)`, two collinear boosts compose to one boost (on vectors and in the Lorentz group) | `SR.addVel`, `SR.abs_addVel_lt_one`, `SR.γ_addVel`, `SR.boost_smul_boost_smul`, `SR.boost_mul_boost` | proved |
| Rapidities add: `tanh(r+s) = tanh r ⊕ tanh s`, `B(tanh r) B(tanh s) = B(tanh(r+s))` | `SR.tanh_add'`, `SR.boost_tanh_mul_boost_tanh` | proved |
| Time dilation (clock on `x = βt` has rest time `t/γ`), length contraction (lab length `L/γ`), relativity of simultaneity (`Δt' = −γβΔx`) | `SR.time_dilation`, `SR.length_contraction`, `SR.length_contraction_lab`, `SR.relativity_of_simultaneity`, `SR.relativity_of_simultaneity_ne` | proved |
| Longitudinal Doppler shift `√((1∓β)/(1±β))` for light along `±i` | `SR.γ_mul_one_sub`, `SR.γ_mul_one_add`, `SR.doppler_forward`, `SR.doppler_backward` | proved; light along the boost axis only (no aberration yet) |
| Doppler shift in any direction `ω' = γ(1 − β cos θ) ω` (transverse: `γω`); aberration `cos θ' = (cos θ − β)/(1 − β cos θ)`, stays in `[−1, 1]`; transverse components unchanged, `sin θ'` scales by the inverse Doppler factor; half-angle law `tan²(θ'/2) = ((1+β)/(1−β)) tan²(θ/2)`; headlight effect | `SR.doppler_general`, `SR.aberration`, `SR.abs_aberration_le`, `SR.transverse_unchanged`, `SR.sin_aberration`, `SR.aberration_halfAngle`, `SR.headlight` | proved; direction given by `kⁱ = cos θ · k⁰` (no null condition needed) |
| Thomas–Wigner effect: for boosts along different axes with nonzero speeds, `B_i B_j` has spatial entries `γ₁γ₂β₁β₂` and `0`, so it is not symmetric, not a boost along any axis, and `B_i B_j ≠ B_j B_i`; the composite frame velocity is `(β₁/γ₂, β₂)` versus `(β₁, β₂/γ₁)`: same speed, different direction | `SR.boost_mul_boost_apply_ij`, `SR.boost_mul_boost_not_symm`, `SR.boost_mul_boost_ne_boost`, `SR.boost_mul_boost_ne_comm`, `SR.inv_boost_mul_boost_smul_time`, `SR.composite_velocity_speed_eq`, `SR.composite_velocity_ne` | proved; the boost × rotation decomposition and the Wigner angle itself are not proved |
| Hyperbolic motion: worldline `x² − t² = 1/a²`, unit four-velocity, four-acceleration orthogonal with norm `a²`, speed `tanh(aτ) < 1` | `SR.hypX_sq_sub_hypT_sq`, `SR.fourVelocity_norm`, `SR.fourAcceleration_norm`, `SR.fourVelocity_orthogonal_fourAcceleration`, `SR.abs_coordVelocity_lt_one` | proved (1+1 dimensions, plain real functions) |
| Accelerated receiver: a right-moving light ray from `(t₀, x₀)` is received iff `x₀ − t₀ > 0`, at `τ = −log(a(x₀ − t₀))/a`; **Rindler horizon**: an event can influence the observer iff `t₀ < x₀` | `SR.receivesRightRay_iff`, `SR.causalPast_iff` | proved (1+1 dimensions; "causal" means `\|Δx\| ≤ Δt`) |
| Schwarzschild exterior, radial light: null condition `ṫ f = ±ṙ`; tortoise `dr*/dr = 1/f`; along any outgoing radial null curve `Δt = (r₂ − r₁) + 2M log((r₂−2M)/(r₁−2M))`; flat limit; divergence as `r₁ → 2M⁺`; equal coordinate spacing of arrivals and the static redshift ratio `√(f(r₁)/f(r₂))` | `GR.radialNull_iff`, `GR.hasDerivAt_tortoise`, `GR.outgoing_coordTime`, `GR.outgoing_coordTime_eq`, `GR.travelTime_flat`, `GR.tendsto_travelTime_horizon`, `GR.arrival_sub_arrival`, `GR.redshift_ratio` | proved; hypotheses: `M ≥ 0`, curve differentiable and in `r > 2M`, outgoing branch `ṫ f = ṙ`; static observer proper time `dτ = √f dt` taken as the definition; not yet linked to PhyslibAlpha's `schwarzschild` metric |
| Schwarzschild orbits (equatorial, `ṙ² = E² − V`): photon sphere is the only circular light orbit, `r = 3M`, and the global maximum of `V_light` (unstable, value `L²/27M²`); capture iff impact parameter `b < 3√3 M`; massive circular orbits need `L²(r − 3M) = Mr²` and exist iff `r > 3M`, with `E² = (r − 2M)²/(r(r − 3M))`; exact Kepler law `Ω² = M/r³`; `V'' = 2M(r − 6M)/(r³(r − 3M))`, so stable iff `r > 6M` (**ISCO**), with `L² = 12M²`, `E² = 8/9` there; marginally bound at `r = 4M` | `GR.dVeffNull_eq_zero_iff`, `GR.VeffNull_le`, `GR.no_turning_point_of_lt`, `GR.photonSphere_forbidden_of_gt`, `GR.dVeff_eq_zero_iff`, `GR.exists_circular_iff`, `GR.Veff_circular`, `GR.kepler`, `GR.d2Veff_circular`, `GR.stable_iff`, `GR.isco_L2`, `GR.isco_E2`, `GR.marginally_bound` | proved; hypotheses: `M > 0`, conserved `E = fṫ`, `L = r²φ̇` (Killing vectors, not derived), equatorial motion |
| Where a light ray ends up, followed in time and not only by the potential: with `b < 3√3 M` an outgoing ray escapes and an ingoing one reaches `r = 2M`, from any start; with `b > 3√3 M` a ray that starts inside `r = 3M` falls in and one that starts outside escapes; the escape cone `sin ψ < 3√3 M √(1 − 2M/r)/r` of a static source | `GR.RayFate.Ray.escapes_of_sub`, `GR.RayFate.Ray.absorbed_of_sub`, `GR.RayFate.Ray.absorbed_of_super`, `GR.RayFate.Ray.escapes_of_super`, `GR.RayFate.escape_cone` | proved; hypotheses: `M > 0`, `r > 0` and `r̈ = −V'(r)/2` along the ray, and `ṙ² = E² − V` at its start |
| Link to Physlib's `schwarzschild M` metric (PhyslibAlpha, proved Ricci-flat there): `f` is its `metricFn`; the radial null condition and both radial equations `ṙ² = E² − V` follow from its components `gComp` and `g(u,u) = −1` or `0` | `GR.schwarzschild_metricFn_eq_lapse`, `GR.radialNull_iff_gComp`, `GR.radial_equation_massive`, `GR.radial_equation_null` | proved |

Proofs about the algorithms that [SRKit](https://github.com/TonyXTYan/SRKit) and
[GRKit](https://github.com/TonyXTYan/GRKit) run (arrival clocks, light delay, collisions, orbits,
Kerr, certified rounding) live with the code, in the `lean/` folder of each kit. They were written
here, in `PhysLibRelativity/Kits`, and moved on 23 December 2026; their history, and the notes on what
they turned up, end at commit
[`cadcb9e`](https://github.com/TonyXTYan/physlib_Relativity/tree/cadcb9e/PhysLibRelativity/Kits). GRKit's
proofs import this library for the Schwarzschild lapse.

No `sorry` and no added axioms: `scripts/CheckAxioms.lean` checks every
declaration in the library and fails unless it uses only `propext`,
`Classical.choice` and `Quot.sound`.

## Building

```
lake exe cache get   # prebuilt Mathlib, if your network allows cache.mathlib.org
lake build
lake env lean scripts/CheckAxioms.lean
```

CI builds and checks axioms on every push and pull request, using the prebuilt
Mathlib cache; superseded runs are cancelled.

The [SRKit regression cases](https://github.com/TonyXTYan/SRKit/blob/00a704982cdaf3304dabd6390a28bd120387a10e/crates/srkit-core/tests/accelerated_reception.rs)
exercise the implementation, including an accelerating receiver. These Lean
results prove mathematical statements, not floating-point correctness or game
scheduling behaviour.

## Licence

Released under the Apache License 2.0, the same licence as Physlib; see [LICENSE](LICENSE).
