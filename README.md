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
| Hyperbolic motion: worldline `x² − t² = 1/a²`, unit four-velocity, four-acceleration orthogonal with norm `a²`, speed `tanh(aτ) < 1` | `SR.hypX_sq_sub_hypT_sq`, `SR.fourVelocity_norm`, `SR.fourAcceleration_norm`, `SR.fourVelocity_orthogonal_fourAcceleration`, `SR.abs_coordVelocity_lt_one` | proved (1+1 dimensions, plain real functions) |
| Accelerated receiver: a right-moving light ray from `(t₀, x₀)` is received iff `x₀ − t₀ > 0`, at `τ = −log(a(x₀ − t₀))/a`; **Rindler horizon**: an event can influence the observer iff `t₀ < x₀` | `SR.receivesRightRay_iff`, `SR.causalPast_iff` | proved (1+1 dimensions; "causal" means `\|Δx\| ≤ Δt`) |
| Schwarzschild exterior, radial light: null condition `ṫ f = ±ṙ`; tortoise `dr*/dr = 1/f`; along any outgoing radial null curve `Δt = (r₂ − r₁) + 2M log((r₂−2M)/(r₁−2M))`; flat limit; divergence as `r₁ → 2M⁺`; equal coordinate spacing of arrivals and the static redshift ratio `√(f(r₁)/f(r₂))` | `GR.radialNull_iff`, `GR.hasDerivAt_tortoise`, `GR.outgoing_coordTime`, `GR.outgoing_coordTime_eq`, `GR.travelTime_flat`, `GR.tendsto_travelTime_horizon`, `GR.arrival_sub_arrival`, `GR.redshift_ratio` | proved; hypotheses: `M ≥ 0`, curve differentiable and in `r > 2M`, outgoing branch `ṫ f = ṙ`; static observer proper time `dτ = √f dt` taken as the definition; not yet linked to PhyslibAlpha's `schwarzschild` metric |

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
