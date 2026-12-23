# Proofs about the algorithms in SRKit and GRKit

Which algorithms in [SRKit](https://github.com/TonyXTYan/SRKit) and
[GRKit](https://github.com/TonyXTYan/GRKit) are worth proving, and a first batch.
Read against SRKit `e43cb08` (and `8a45146` for the seen lead) and GRKit `6e20781`, 23 December 2026.

**What a proof here means.** Lean checks mathematics about definitions copied from the code by hand.
It does not check that the Rust, JavaScript or GLSL implements them. The real-number results say
nothing about `f64` rounding. There are two exceptions. The integer clock has no rounding, so only the transcription
stands between proof and program; and the interval files are about binary64 itself, given a processor that follows
IEEE 754. The kits' own tests are still needed.

## Ranking

By what a proof buys: how silent an error would be, how blind the tests are to it, how close the
statement sits to the code.

| # | Algorithm | Where | Tested now | A proof adds | State |
|---|---|---|---|---|---|
| 1 | Exact arrival: `c g n ≥ f \|Δx\|` in integers, 128- and 512-bit paths, integer square root, first tick, settling a moving receiver | SRKit `causal.rs`, `time.rs` | oracle rows, property tests against each other; settling only for a receiver at rest | every input, every carry; the exact condition under which "first tick" is well defined | **proved**, one gap found |
| 2 | One light ray per swept angle | GRKit `grkit-arrival::image`, `grkit-schwarzschild::image` | 400-step scans for four pairs of radii | the crate's one stated assumption | **proved** |
| 3 | Light-delay solve on straight worldlines: seen position, reception, intercept, lead from the image | SRKit `roots.rs`, `segment.rs`, `shoot.rs` | 60-digit golden vectors, property tests | the returned root is the physical one and the only one | **proved** |
| 4 | Light-delay solve under constant proper acceleration | SRKit `Hyperbolic::cone_closed_form` | against bisection | equivalence with the light cone, discriminant never negative, at most one root on each side in time | **proved** |
| 5 | Dormand–Prince 5(4), Yoshida weights, angular momentum | GRKit `ode.rs`, SRKit `nbody.rs` | against closed forms, energy drift | a typo in a table fraction cannot hide | **proved** (order conditions; Butcher's theorem is cited) |
| 6 | Outward rounding, Taylor remainders, the ray bracket, the tick decision | GRKit `grkit-arrival` | against `mpmath`, `m = 1` and `m = 0` only | the word "certified"; the only item where rounding itself is the claim | **proved** given IEEE 754, one gap found |
| 6b | Ball arithmetic | GRKit `grkit-prec` | against `mpmath` | the same, for the wide types | open, next |
| 7 | Geodesic invariants: `g^{μν}p_μp_ν`, `E`, `L`, Carter's constant commute with the Hamiltonian | GRKit `geodesic.rs`, `kerr_newman.rs` | drift to tolerance | separates a wrong constant from integration error (the integrator itself conserves only linear invariants) | open, plain algebra |
| 8 | Collisions, contact, moving-sphere entry | SRKit `collide.rs`, `shoot.rs` | conservation to `1e-13` | first contact is the first; four-momentum exactly | open, easy |
| 9 | Boost composition and the closed-form Wigner angle | SRKit `lorentz.rs` | against matrix products | the sign and the half-angle formula | open; `SR/ThomasWigner.lean` has the non-commuting part |
| 10 | Universal-variable Kepler step | SRKit `kepler.rs` | against `srkit_core::kepler` | `F′ = r > 0`, so one root | open |
| 11 | Kerr closed forms, Carlson and Jacobi functions | GRKit `kerr_cf.rs`, `kerr/ray.rs` | `mpmath`, independent integrator | much, but Mathlib has no Carlson integrals yet | open, expensive |

Already proved elsewhere in this library and used by the kits: velocity addition, Doppler and aberration,
Rindler horizon, photon sphere, ISCO, radial light travel time, SRKit's early-rejection bound
(`SR.coordinateGapBound`).

## What is proved

**`ExactClock.lean`** (over `ℕ`). `arrived_iff_light`: the integer test holds exactly when
`|Δx| ≤ (c g/f) n`. `compareWide_eq`, `compareNarrow_eq`: both code paths return it, overflow exits and
carries included. `lightTicks_isLeast`: `light_ticks` is the first tick at which light has arrived.
`settle_sound`, `settle_eq_first`, `settle_complete`: what `settle_arrival` returns and when.

**`LightCone.lean`** (over `ℝ`). For `|v| < 1`, `|w + u v| = u` with `u ≥ 0` has exactly one solution, and
`light_meets_line` returns it on both branches (`lightMeetsLine_iff`; `recv_inertial`, `send_inertial`,
`lightIntercept_iff` for the callers). `seen_lead`: a target seen at angle `θ` from its motion is hit by
leading the image by `2 arctan(β sin θ/(1 + β cos θ))`, after `d(1 + 2β cos θ + β²)/(1 − β²)`.
`cone_disc_nonneg`: the accelerated case always has real roots, so its `disc < 0` exit can only be
rounding (the caller then falls back to a bracketed search, which is right).

**`Integrators.lean`**. All 17 order conditions for the propagated Dormand–Prince solution, the 8 up to
order 4 for the embedded one, and that it fails at order 5. Yoshida's weights are the only real solution.
Kicks along pair lines and drifts keep angular momentum exactly, at any step size (Newtonian forces
without delay; the 1PN and delayed forces are not of this form).

**`RaySweep.lean`**. With `y = r_p/r`, `ε = 2m/r_p`,

    φ = ∫_{r_p/r}^{1} dy / √(1 − y² − ε(1 − y³)).

Lowering the periapsis `r_p` widens the range and raises the integrand, so the sweep rises
(`sweepTurning_strictAnti`). On the branch that does not turn, `dφ/dr` rises with `b`
(`sweepDirect_strictMono`). The branches meet at the grazing ray, so a sweep fixes the ray
(`ray_unique`; with both ends at one radius only turning rays sweep anything, and
`turningTotal_strictAnti` covers them). That a ray *exists* is what the code's own bracket shows. `legCode_eq` identifies the code's own integral with `φ`; `periapsis_root`,
`periapsis_gt`, `periapsis_unique` cover `Roots::new`. This settles the crate's "Assumed … not proved: that
ray is the only one of its order".

**`Interval.lean`** (binary64, from the bits). If `x` is a float nearest to `z`, then `z` lies between the floats either side of `x`:
if the next float up were still below `z` it would have been nearer. So stepping one float outwards encloses,
at every size, subnormals and overflow included (`le_up_of_rounds`, `down_le_of_rounds`), and
`+ − × ÷ √`, `hull`, `powi` and `pi()` hold the exact result, infinite ends and NaN included (`Ivl.mem_*`). The
processor's side is a hypothesis, `Arith`: results are nearest floats, with IEEE 754's rules for infinities.

**`Quadrature.lean`**. On a cell with middle `μ`,

    ∫ₐᶜ g = Σ_{k<8} g_k(μ) ∫ xᵏ dx + g_8(ξ) ∫ x⁸ dx,   g_k = g⁽ᵏ⁾/k!,

with a single `ξ`, because `x⁸ ≥ 0` (`taylor_mean`). `Tay`'s recurrences are Leibniz's rule solved for the new
coefficient, so they keep the true coefficients inside (`Jet.*`); the rounded midpoint stays in the cell
(`mid_mem`); hence `integrate_mem`, whatever the adaptive splitting decides.

**`CertifiedArrival.lean`**. The chain closed: the four leg integrals (`sweepLeg_mem`, `timeLeg_mem`,
`sweepBetween_mem`, `timeBetween_mem`), the bisection's invariant (`bracket_spec`), the two branches of `image`
(`turning_ray`, `direct_ray`: the ray is unique and every returned interval holds its value) and the tick
decision over whole numbers (`arrival_sound`), `ceil_scaled` included. Two hypotheses are left to the reader of
the code: the turning branch needs an interval that holds `3m` (next section), and the other branch starts its
bracket below the grazing ray's impact parameter, as the code does.

## Gap 1: settling a fast receiver

`settle_arrival` says its result is "the first tick that passes the exact check", because "for a receiver
slower than light the check, once true, stays true, so the answer is unique up to the rounding of positions
to the grid". The rounding matters more than that suggests. Light gains only `(1 − β)L` grid steps per
tick on a receiver running away, `L` being light's steps per tick, while rounding moves a position by up to
half a step on each axis. So the check can go true, false, true.

Nanosecond ticks, millimetre grid (`L = 299.79`), a receiver 10 mm ahead receding at `0.9995 c`:

| tick | 65 | 66 | 67 | 68 | 69 |
|---|---|---|---|---|---|
| arrived | no | yes | yes | **no** | yes |

`settle_arrival` returns 66 from the estimate 63 and 69 from the estimate 72, both within its guard. *Proved*
(`runaway_not_monotone`, `settle_depends_on_estimate`) and *reproduced* by running SRKit `e43cb08`. SRKit's
property test `settle_does_not_depend_on_the_estimate` uses a receiver at rest, so it does not see this.

`arrived_mono_of_speed` gives the safe range: `1 − β ≥ √3/L`, that is `γ ≤ √(L/2√3)` closely.

| clock | `L` | safe up to |
|---|---|---|
| millisecond, metre (default) | 299 792 | `γ ≈ 294` |
| microsecond, metre | 299.8 | `γ ≈ 9.3` |
| nanosecond, millimetre | 299.8 | `γ ≈ 9.3` |

Beyond it the spread is about `1/((1 − β)L)` ticks: 310 ms was seen at `γ = 7071` on the default clock. The
returned tick always passes the check and its predecessor always fails (`settle_sound`), and an estimate
good to a tick stays near the true arrival. What is lost is that every estimate gives the same tick.
A finer grid raises the limit as `√L`. Nothing in SRKit was changed.

## Gap 2: `3m` is rounded before it is trusted

`leg_from_periapsis` writes `p(3.0 * m)`: the product is rounded, then taken as exact. `3m` needs up to 55 bits, so
for most `m` the "interval" is a single float that is not `3m` (`Ivl.three_mul_not_mem`: `m = 1 + 2⁻⁵²`). The crate's
tests use `m = 1` and `m = 0`, where `3m` is exact. The doubled mass `2.0 * m` is always exact.

What it does, *tested* with GRKit's own code at `6e20781` against 40-digit `mpmath` values:

| `image(m, r_e, r_o, Δφ, 7, 1e-14)` | periapsis interval | true periapsis |
|---|---|---|
| `1.7707021487393226, 9.694751458789852, 11.730261070609018, 1.8730360744823347` | `[5.312163442528166, 5.312163442528167]` | `5.31216344252816714707…` |
| `1.9111017833735, 18.728011116141147, 9.684238089561802, 0.6417572656164459` | `[5.733341871798148, 5.733341871798149]` | `5.73334187179814762078…` |

Both miss by less than one unit in the last place. In 60 random rays no flight time, impact parameter or sweep
missed. *Inferred*: tick decisions are safe in practice. In both rows the flight-time interval is over `1e-10` wide,
against a shift in `3m` below `1e-15`. The claim "certain to contain" still fails as written.

`p(3.0) * p(m)` holds `3m` for every `m` (*proved*, `Ivl.three_mul_mem`); with that one change in a scratch copy
both rows hold and 60 further rays had no miss (*tested*). Nothing in GRKit was changed.

## Not covered

- The transcription from Rust, and the JavaScript and GLSL copies. It was *tested* once, by comparing values
  (one-off runs, not kept here): the clock definitions against SRKit on 6000 random cases with no
  mismatch, on the light cone, one tick either side and beyond the 128-bit range; the ray sweeps and the
  periapsis against `grkit-schwarzschild` at 30 points, to `2.2e-14`; `up` and `down` on 1013 bit patterns and
  `ceil_scaled` on 1500 cases (1, 2 and 6 limbs) against `grkit-arrival`, no mismatch. The interval operations, the
  series and the bracket were compared with the source by reading only.
- `f64` rounding outside `grkit-arrival`, including the rounded Dormand–Prince fractions.
- That the processor and compiler follow IEEE 754 round-to-nearest (a hypothesis, `Arith`), and that Rust's
  `f64::min`, `max` and comparisons do what the definitions say.
- Error returns of the clock (`Overflow` at the end of the epoch range, errors from `displacement_at`).
- The step-size control and the convergence of the integrators.

## Where these should live

Recommended: here. This library already has the Lean setup, the axiom check and the physics the proofs
lean on, and the kits stay free of a Lean toolchain. Each file names the source file it copies; the kits
could point back with one comment line per algorithm. The cost is that a change in a kit does not break a
proof, so the transcription has to be re-read when that code changes.
