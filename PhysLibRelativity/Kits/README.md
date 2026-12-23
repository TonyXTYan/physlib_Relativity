# Proofs about the algorithms in SRKit and GRKit

Which algorithms in [SRKit](https://github.com/TonyXTYan/SRKit) and
[GRKit](https://github.com/TonyXTYan/GRKit) are worth proving, and the proofs so far.
Read against SRKit `e43cb08` (and `8a45146` for the seen lead) and GRKit `6e20781`, 23 December 2026.

**What a proof here means.** Lean checks mathematics about definitions copied from the code by hand.
It does not check that the Rust, JavaScript or GLSL implements them. The real-number results say
nothing about `f64` rounding. There are two exceptions. The integer clock has no rounding, so only the transcription
stands between proof and program; and the interval files are about binary64 itself, given a processor that follows
IEEE 754. The kits' own tests are still needed.

## Coverage

[`coverage.tsv`](coverage.tsv) lists every `pub fn` in both kits with its status, the theorems that cover it and what
they leave out. `python3 scripts/kit_coverage.py` counts it and checks that each theorem named exists;
`--kits <SRKit> <GRKit>` also checks the map against the kits' sources.

| | proved | part | open | coverage | plumbing | unsuited |
|---|---|---|---|---|---|---|
| SRKit | 265 | 22 | 1 | 92% | 289 | 7 |
| GRKit | 217 | 15 | 18 | 86% | 85 | 121 |
| both | 482 | 37 | 19 | 89% | 374 | 128 |

*Proved* means that the mathematics the function computes is a theorem here, almost always over the real numbers. It
does not mean that the Rust is verified, that a Newton loop converges, or that `f64` is accurate; the last column of
the map says which. *Part* means some of what it claims. *Unsuited* functions are fits, heuristic quadratures, image
loops and GPU previews, where a test is the right check. Coverage is proved / (proved + part + open). The Python and
JavaScript bindings and the GLSL are not counted: they wrap or copy these functions.

Eleven of SRKit's are bracketed searches. `reach` always finishes (`reach_finishes`). The other ten (`newton`, `recv`,
`send` and their callers) do not always, so they count as *part*: see Gap 4. So do GRKit's `r_at` and `disc_hit`.

Of the 56 left, 22 cannot be proved as the code stands, because what they claim can fail: the bracketed searches (Gap 4),
`rest_state`, which searches the same way, the fast-receiver clock (Gap 1), `arrival_tick` and `eccentric_anomaly` (fixed on
unmerged branches), and the conversions of subnormal results. The other 34 are of low value: double-double arithmetic,
for which the kit claims no bound (9); drivers of adaptive integrators (6); curvature and jets, whose code is the
definition (5); numerical circular orbits checked against closed forms (3); two weak-deflection series; the steps and
energies of the gravity patch (4); and five small ones.

### The new numerical methods

Later the same day some methods were replaced on unmerged branches. The table above does not count them.
[`coverage_new.tsv`](coverage_new.tsv) does, function by function, private ones included; `python3 scripts/kit_coverage.py --new`:

| | proved | part | open | coverage | plumbing | unsuited |
|---|---|---|---|---|---|---|
| SRKit | 14 | 1 | 0 | 93% | 5 | 2 |
| GRKit | 24 | 8 | 2 | 70% | 0 | 1 |
| both | 38 | 9 | 2 | 77% | 5 | 3 |

With them, 18 of the 22 become proved. The four left are `settle_arrival` in its three forms (Gap 1) and `arrival_tick`, whose
positions are still rounded to the grid. One goes the other way: GRKit's `image` was proved with bisection, and its new search is
proved to keep the root, not to finish in the 200 steps it allows itself. Only tested, besides that: the error of the 16-node
quadrature, the step control for close passes, and all rounding outside the interval and integer code.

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
| 6b | Ball arithmetic | GRKit `grkit-prec` | against `mpmath` | the same, for the wide types | **proved**, with `exp`, `ln`, `sin`, `cos`, `atan`, `π` and `ln 2` |
| 7 | Geodesic invariants: `g^{μν}p_μp_ν`, `E`, `L`, Carter's constant commute with the Hamiltonian | GRKit `geodesic.rs`, `kerr_newman.rs` | drift to tolerance | separates a wrong constant from integration error (the integrator itself conserves only linear invariants) | **proved**, the first three for any metric |
| 8 | Collisions, contact, moving-sphere entry | SRKit `collide.rs`, `shoot.rs` | conservation to `1e-13` | first contact is the first; four-momentum exactly | **proved** |
| 9 | Boost composition and the closed-form Wigner angle | SRKit `lorentz.rs` | against matrix products | the sign and the half-angle formula | **proved** |
| 10 | Universal-variable Kepler step | SRKit `kepler.rs` | against `srkit_core::kepler` | `F′ = r > 0`, so one root | **proved**, one fault found in the elliptic solver |
| 11 | Kerr closed forms, Carlson and Jacobi functions | GRKit `kerr_cf.rs`, `kerr/ray.rs` | `mpmath`, independent integrator | Mathlib has no elliptic integrals, so the whole chain from the integral to the code's formula | **proved**, but for the theta series of `sn` in `grkit-prec` and the radial part of `φ` in the ray tracer, which is a quadrature |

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

**`Balls.lean`** (integers). A midpoint of exactly `P` bits and a 64-bit radius rounded up: every sum, difference,
product, quotient and square root holds the exact result (`mem_add` … `mem_sqrt`), and `le_i64` answers only when
the answer is certain (`leInt_sound`). The integer square root's starting guess is a hypothesis.

**`BallTools.lean`, `BallFunctions.lean`**. The same for `exp`, `ln`, `sin`, `cos`, `atan`, `π` (Machin), `√max(x, 0)`, hulls
and widening, wherever the series' stopping tests fall (`mem_exp`, `mem_ln`, `mem_sinCos`, `mem_atan`, `mem_pi`). The kit's
stored digits of `ln 2` are right to the last of the 130 it uses (`ln2_digits`, by exact integers in Lean's kernel).
A hypothesis for `exp` and `sin`, `cos`: the multiple of `ln 2` or `π/2` picked in `f64` leaves at most 1.

**Special relativity.** `Boost.lean`: the vector boost keeps the interval, its inverse, composition of velocities,
centre-of-momentum frame, elastic collisions, first contact. `LightDirections.lean`: Doppler, aberration, radar, the
lit front, as consequences of that one boost. `Spinors.lean`: `SL(2, ℂ)`, polar split, and

    B(φ₁, m) B(φ₂, n) = B(w₁₂) R(−Ω),   tan(Ω/2) = sin θ s₁s₂/(c₁c₂ + cos θ s₁s₂),   s, c = sinh, cosh(φ/2).

`Motion.lean`: hyperbolic motion, burns, the rocket equation, trips. `Observers.lean`: Born-rigid bodies, horizons for
any event, steered acceleration, circular orbits, Sagnac.

**Orbits.** `Kepler.lean`: the universal-variable step solves `ẍ = −μx/r³` on every branch, with one root. `NBody.lean`:
the softened Newtonian forces keep momentum, angular momentum and energy. (SRKit's gravity crate is a gravity patch to
special relativity, not general relativity.)

**Curved spacetime.** `Tensor.lean`, for any metric: the 4 × 4 inverse, Christoffel symbols, `g^{μν}p_μp_ν` conserved by
`geodesic_rhs`, dual numbers. `Kerr.lean`: the Hamiltonian separates, Carter's constant is conserved, circular orbits,
the ISCO closed form, the shadow's edge. `Statics.lean`: Reissner–Nordström, Kottler, isotropic coordinates, Shapiro
delay, and the closed forms of SRKit's patch. `RayFate.lean`: below the critical impact parameter an outgoing ray escapes
from anywhere; above it a ray from inside the photon sphere falls in. `Expanding.lean`: the scale factor solves Friedmann's
equation; drag; horizons, given conformal time.

**`Roots.lean`, `ArrivalTicks.lean`**: bisection, Ferrari's quartic, clipping, `three_m`, and how late a rounded-up tick can be.

**Elliptic integrals** (`Carlson.lean`, `CarlsonSeries.lean`, `Elliptic.lean`), with no new dependency. They are defined as
the integrals they are, `R_F(x, y, z) = ½∫₀^∞ dt/√((t+x)(t+y)(t+z))`, `R_J` with a fourth factor `t + p`, and each step of the
code is a change of variable:

- duplication, `s = (t + XY + YZ + ZX − λ)/4` with `X = √(t+x)` and so on (`rf_duplication`, `rj_duplication`);
- the closing polynomial, from `∏(1 − X_i t)^{−b_i}`, with the error it leaves: `ε⁶/4` and `3ε⁶`, below `2⁻⁵³` at the
  kits' stopping rules (`rf_poly`, `rj_poly`, `Run.carlson_rf`, `Run.rj`);
- Legendre's `F, K, E, Π` by `t = sin²φ/sin²θ − 1` (`legendre_*`), and the arithmetic-geometric mean by
  `u = ½(v − ab/v)` (`ellip_k`). The light sweep in Schwarzschild follows (`sweep_cubic`).

**Jacobi's functions and Kerr** (`Jacobi.lean`, `KerrRays.lean`). Landen: `J(φ₀; a, b) = ½J(φ₁; (a+b)/2, √(ab))` for
`φ₀ = ½(φ₁ + asin((a−b)/(a+b) sin φ₁))` (`landen`, `descend`). The three functions obey their differential equations, which
fixes them (`jacobi_exists`, `jacobi_unique`), and those give the polar and radial motion (`polar_cn`, `polar_dn`,
`radial_bound`). Mino time to infinity, with `U = Y₁Y₂ + Y₃Y₄`, `Y_i = √(r − r_i)`: `dU/dr = VW/(2√R)`, so
`t = U(r)² − U(y)²` gives `2R_F(U², V², W²)`, for four real roots, two, or none (`mino_four`, `mino_two`, `mino_none`). With
no real root that needs `U` to rise, which the sign of the quartic's linear coefficient ensures (`none_pos`,
`linear_nonneg`). `t` and `φ` along bound orbits: `partial_fractions`, `brackets`.

**The expanding universe's light** (`Conformal.lean`). `F = ₂F₁(1, ½; c; y)` obeys `y(1−y)F′ + (c − 1 − y/2)F = c − 1`, so each
closed form is an antiderivative of `1/a` (`conformal_time`); horizons, last contact and thrust follow.

**`Views.lean`, `Tables.lean`, `Lensing.lean`**. SRKit's planes, rotation vectors, clocks along a chain, sampled motion,
inbox, last light. GRKit's splines (`C²`), Page and Thorne's disc flux from the orbits' `E` and `L` (`flux_bracket`,
`flux_integrand`), 256-bit positions, escalation. On both branches of the patch's ray search the swept angle is monotone in the impact parameter
(`turning_mono`, `between_mono`), which GRKit tests and its bisection relies on.

**`Searches.lean`**. The bracketed Newton search: Gap 4. `reach_finishes`: the rapidity after a burn is a convex function of
the burn time, so on `reach`'s equation `f f'` falls by 4 at every step from the right.

**`Theta.lean`** (GRKit). `sn` from the theta series behind its exact Kerr orbits. `sn_theta`: for `0 < m < 1` and every `u`, the sine of
the angle at which `F(φ | m) = u` is `(θ₃/θ₂) θ₁(v)/θ₄(v)`, `v = πu/2K`, with the nome `q = exp(−πK′/K)` (`nome_eq`). Rearranged double
series take the nome from `q` to `q²` (`T_mul`, `U_mul`), which is Gauss's transformation (`S_step`, `gauss_J`); at `q → 0` the series
is `sin v`. `U_cut`, `T_cut` are the two tails the kit adds to its radius.

**`Sight.lean`** (SRKit). Which event of a moving body's point is seen, the pivot of a ship under constant thrust, and where
`rest_state`'s search is safe: `|W·v| ≤ c²/5` (`rest_time`). **`KerrStep.lean`** (GRKit): the Kerr orbit of the precision tests.

**`Gaps.lean`**. `bl_to_ks` carries the Kerr–Newman metric from one chart to the other (`bl_to_ks_metric`); a gyroscope
carried round a circle turns by `−2π(γ − 1)` a lap (`thomas_turns`, solving Fermi–Walker transport); the patch's bend is
`4x + 2πx² + (32/3)x³ + O(x⁴)` (`patch_series`); fixed-point conversions, `normal_tetrad`'s legs, the `O(N²)` 1PN sums.

## The new methods

All on branches `claude/<name>-2026-12-23` of the kits. Real numbers, unless a line says otherwise.

**`KeplerOneShot.lean`** (SRKit, `kepler-one-shot`; `PolyCheck.lean`, `KeplerSigns.lean` are its tools). `one_shot`: for every `0 ≤ e ≤ 1` and
`0 < M ≤ PI`, Markley's cubic start and the one high-order correction after it give a value within `10⁻¹⁶ E` of the only root `E`.
The start leaves `|x − e sin x − M| ≤ 5·10⁻⁴ x (1 − e cos x)` (`start_residual`). With `sin` between Taylor polynomials that is the
sign of polynomials in two variables on a rectangle, which Lean's kernel checks in exact integers on boxes. The correction then
loses its error to the fifth order (`correction`). The module comment gives the start's Padé form as
`E(6α − (α − 1)E²)/(6α + E²)`. The code uses `E(6α − (α − 3)E²)/(6α + 3E²)`, which is the right one.

**`LightDelay.lean`** (SRKit, `exact-light-delay`). A path of constant thrust is null-separated from an event when a quadratic in `e^w`
vanishes, at any angle between thrust and motion (`steered_iff`) and on a burn or coast of a trip seen from off its line
(`piece_iff`, `coast_iff`). The two roots are one reception and one emission, and the code's sign test picks the right one
(`steered_side`, `piece_side`, `piece_unique`).

**`SearchFix.lean`** (SRKit, `root-search-run-out`; the same loop is in `rest_state`, and in GRKit's disc search). `fixed`: Newton's steps in
a bracket, then bisection of what is left if they run out, end within the stated tolerance for every rising function with slopes
between positive bounds. This closes Gap 4 on that branch.

**`ClosePass.lean`** (SRKit, `close-passes`; a gravity patch to SR). `on_orbit`, `same_conic`: for two bodies the leapfrog in `dt = ds/U` keeps energy,
angular momentum and the eccentricity vector exactly, whatever the step if the orbit is bound (if not, while the clock's
rate stays positive), so each point is on the true orbit and only the time errs.
`leap_back`: for any number of bodies, 1PN terms included, a step of `−h` undoes one of `h`. `extrapolate_exact`: the extrapolation
removes the even powers of the substep. That a symmetric step errs in even powers only is Gragg's theorem, cited here.

**`Mean.lean`** (GRKit, `wide-complete-integrals`). `certified`: with `M` the arithmetic-geometric mean, `K = π/2M` and `E = K(1 − Σ 2ⁿ⁻¹c_n²)` lie in the
balls the code returns, wherever its loop stops, for `0 ≤ m < 1`.

**`Radius.lean`** (GRKit, `exact-disc-and-images`, `integrals-and-elliptic`). The radius at a disc crossing as a rational function of `sn²` or `cn`
obeys `(dr/dτ)² = R(r)` for four real roots, two, and none (`four`, `two`, `none`). `level`, `sn_from_cs`: Jacobi's functions by divisions up
the levels of the mean. `reach`: a quadrature panel is exactly as long as its ellipse of analyticity allows.

**`Images.lean`** (GRKit, `exact-disc-and-images`, `light-time-speed`). `keeps`, `run_spec`: Chandrupatla's search always holds a root in its bracket. On 580 000
functions, random and made to be hard, a copy of it used at most 152 of its 200 steps (*tested*). `captured_P`, `captured_time`, `near_time`,
`excess_delta`: the variables that keep light times near the photon sphere free of cancellation.

**`Subnormal.lean`** (GRKit, `slips`; integers). `steps_nearest`, `steps_up`: below `2⁻¹⁰²²` the repaired conversions round once. `fits`: the
range test of the fixed-point conversion refuses exactly what does not fit.

## The four fixes of 23 December

| Branch | Theorem |
|---|---|
| SRKit `claude/fast-body-clock-2026-12-23` | `bodyClock`: `Δt/γ − v·r` is the clock's reading; `bodyClock_old`: the old form is the same number, so only digits were lost |
| SRKit `claude/arrival-tick-rounding-2026-12-23` | `fix_never_early`, `tick_delay`: rounding the emission up is never early, and late by at most `⌈1/(1 − β)⌉` ticks. Positions are still rounded to the grid, which these leave out |
| GRKit `claude/launch-inside-photon-sphere-2026-12-23` | `escapes_of_sub`, `absorbed_of_super`, `escape_cone` |
| GRKit `claude/arrival-3m-enclosure-2026-12-23` | `three_m`: both subtractions are exact and the result holds `3m` |

The comment on the second branch says that a signal can be late "only where it arrives within that 1.9 ps of a tick". For a
receiver running away the window is `1.9 ps/(1 − β)` (`delay_receding`).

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

Far from the origin `f64` positions are themselves spaced `s` grid steps apart, and the margin becomes
`1 − β ≥ √3 (1 + s)/L` (`arrived_mono_far`). On a metre grid `s` reaches 1 at `2⁵² m`, about half a light-year.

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
both rows hold and 60 further rays had no miss (*tested*). GRKit's branch `claude/arrival-3m-enclosure-2026-12-23` fixes
it another way, proved in `three_m`.

## Gap 3: `eccentric_anomaly` runs away for high eccentricity

`srkit_core::kepler::eccentric_anomaly` accepts `0 ≤ e < 1` and runs 16 Newton steps from `M + e sin M`, with no bracket.
Near periapsis the slope `1 − e cos E` is close to zero, and a step can be thrown far off. *Reproduced* with SRKit's own
code at `e43cb08`, on 400 000 values of `M` spread evenly in `log M` over `(1e-7, π]`, counting `|E − e sin E − M| > 1e-9`:

| `e` | ≤ 0.992 | 0.994 | 0.996 | 0.998 | 0.999 | 0.9999 |
|---|---|---|---|---|---|---|
| wrong | 0 | 2 289 | 10 042 | 16 974 | 15 600 | 48 923 |

(tried at 0.9, 0.95, 0.97, 0.98, 0.985, 0.99 and 0.992 below the first failure). `e = 0.999`, `M = 0.0067668` returns
`76.02`; the root lies in `[M − e, M + e]`. No error is raised.

*Proved*: that root is unique (`eccentric_anomaly_unique`), and Newton's method started at or above it within `[0, π]`,
say at `min(M + e, π)`, only ever moves down towards it (`newton_from_above`). *Inferred*: that start, or a bracket, is
the fix. SRKit's gravity crate brackets its own solver and is not affected. SRKit's branch
`claude/kepler-high-eccentricity-2026-12-23` (unmerged) holds every step in `[M − e, M + e]`. From there `newton_from_above`
applies while `M + e ≤ π`; beyond that, and its limit of 64 steps, is tested there, not proved here. The map still
rates `main`.

## Gap 4: the bracketed Newton search can swing for ever

`srkit_core::roots::newton` takes Newton's step where it stays inside the bracket and bisects otherwise, for at most 100
steps, and then returns the point it has. Its comment says that this "always converges". It does not: the steps can swing
between two points on either side of the root, each inside the bracket, so that nothing is ever bisected.

*Proved* ([`Searches.lean`](Searches.lean)): `never` is a function with slopes between `3/4` and `3` on which any number
of steps ends more than 1 from the root. `slow_body`: with slopes within a factor `3/2`, so for light up to `β = 1/5`,
every step halves the error. `repaired`: if the steps run out and the bracket that is left is bisected, the answer is
right for every rising function with slopes between positive bounds, and nothing changes where the search now stops
by its own test.

*Reproduced* with SRKit's own code at `e43cb08`, one million random events per row, counting answers more than `1e-6 d` off
the light cone:

| journey | wrong | worst |
|---|---|---|
| `Trip::new(10, 1.03, ∞, 0, false)`, 10 light-years at 1 g | 19 | 3.7 years |
| the same with a return | 25 | 3.8 years |
| 30 light-years with a return | 1 | 3.6 years |
| 1, 4.25, 100 and 25 000 light-years | 0 | |

`Trip::new(10, 1.03, ∞, 0, false)`'s `light_cone_tau(-5.228997269506897, -0.09249717334547158, 9.40446089886246, false)`
returns `0.42019477898802426`, 3.74 years off. A circle of radius 1 at `β = 0.8669277918189535` and phase
`2.3593740035108235` receives light sent at `t = 0` from `x = 368.00523426516156` at `368.71` by `Segment::recv`, 0.71 off;
that is rarer, about 1 in 5 million. Steered burns fail too, rarely. No error is raised. An earlier test here, 300 000
trips and 300 000 orbits, found none and was too small.

The repair was *tried* on a scratch copy: no wrong answer left on the same events. `srkit-gravity`'s own Kepler
solver has a guard already (it bisects unless the step at least halves).

GRKit's `Path::r_at` (`grkit-render/kerr/disc.rs`) searches the same way and *fails* the same way: 56 of 25.7 million random
rays used all 200 steps, 53 of them with the radius far off (the other three only dithered in the last digits). `a = 0.3842601081552415`, `r = 139.35287251510675`,
`θ = 0.16101859849249062`, direction `(−0.999335898053853, −0.021823039075204366, 0.029180778372433602)`, Mino time
`0.4979414802988556` returns `1.99`. It could show as stray pixels of a disc. Two more loops of this kind are in
`srkit-gravity`. That of `moving.rs` (`rest_state`) failed twice in 72 million trials, at `W·v = 0.85` and `0.87 c²`, and is
proved safe up to `c²/5`; that of `causal.rs` was not tested.

## Smaller: two conversions round wrongly for subnormal results

`grkit-prec`'s `Mag::to_f64_up` rounds to nearest, not up, when the result is subnormal. It is used in reports and tests
only.

`grkit_prec::dyadic_to_f64` says it is "correctly rounded for any `i128`". Below `2⁻¹⁰²²` it rounds twice, first to 53
bits and then to the subnormal's fewer bits. *Reproduced* with GRKit's own code at `6e20781`:
`dyadic_to_f64(17607424639124331, −1077)` returns bits `0x7d1bb8060c86e`; the value is `2200928079890541.375 × 2⁻¹⁰⁷⁴`, so
the nearest is `…86d`. In 60 000 random cases it was wrong for 24 of 18 327 subnormal results and for none of the others.
*Inferred*: no enclosure is lost, since `Iv::from_dyadic` widens such results by one unit on each side and the error stays
below one unit. Nothing in GRKit was changed.

## Not covered

- The transcription from Rust, and the JavaScript and GLSL copies. It was *tested* once, by comparing values
  (one-off runs, not kept here): the clock definitions against SRKit on 6000 random cases with no
  mismatch, on the light cone, one tick either side and beyond the 128-bit range; the ray sweeps and the
  periapsis against `grkit-schwarzschild` at 30 points, to `2.2e-14`; `up` and `down` on 1013 bit patterns and
  `ceil_scaled` on 1500 cases (1, 2 and 6 limbs) against `grkit-arrival`, no mismatch. The interval operations, the
  series and the bracket were compared with the source by reading only. Ball arithmetic was compared bit for bit with
  `grkit-prec` (`W = 2`) on 600 random pairs for each of 13 operations, no mismatch; its square roots were checked to
  enclose on 600. 37 of the closed forms in the later files were compared with the kits at 200 random
  points each, to `7e-12` or better, most to `1e-15`. For the elliptic, Kerr, conformal, spline and disc files 30 more
  quantities were compared at 10 to 600 points each with `mpmath`: `7e-15` or better but for Ellis's bend
  (`1.7e-13`, where the kit subtracts `π`). No sampled ray had a quartic without real roots, so `mino_none` and `polar_dn`
  rest on the proof and on reading. GRKit's `exp`, `ln`, `sin`, `cos`, `atan` and `√max(x, 0)` of a ball were checked on 5 100
  random balls of 128, 256 and 512 bits: the ball returned held the value at every one of 151 680 points. So were `sn`, `K`
  and the nome, at 3 750 values, `m` up to `1 − 2⁻⁴⁰`. The rest were compared by reading.
- `f64` rounding outside `grkit-arrival`, including the rounded Dormand–Prince fractions.
- That the processor and compiler follow IEEE 754 round-to-nearest (a hypothesis, `Arith`), and that Rust's
  `f64::min`, `max` and comparisons do what the definitions say.
- Error returns of the clock (`Overflow` at the end of the epoch range, errors from `displacement_at`).
- The step-size control and the convergence of the integrators.
- That Newton loops end within their fixed number of steps, but for `reach` (Gap 4 and Coverage).
- That SRKit's first post-Newtonian equation is the right one, and its light-delayed gravity.

## Where these should live

Recommended: here. This library already has the Lean setup, the axiom check and the physics the proofs
lean on, and the kits stay free of a Lean toolchain. Each file names the source file it copies; the kits
could point back with one comment line per algorithm. The cost is that a change in a kit does not break a
proof, so the transcription has to be re-read when that code changes.
