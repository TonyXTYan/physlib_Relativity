/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Radial light rays in the Schwarzschild exterior

Schwarzschild coordinates `(t, r, θ, φ)`, `G = c = 1`, mass `M ≥ 0`, exterior region `r > 2M`:
`ds² = −f(r) dt² + f(r)⁻¹ dr² + r² dΩ²` with `f(r) = 1 − 2M/r`.

## Results

* `radialNull_iff` : a radial tangent `(ṫ, ṙ)` is null iff `ṫ = ṙ/f` (outgoing branch when
  `ṙ > 0`) or `ṫ = −ṙ/f` (ingoing).
* `hasDerivAt_tortoise` : the tortoise coordinate `r* = r + 2M log(r − 2M)` has `dr*/dr = 1/f`.
* `outgoing_coordTime` : along any outgoing radial null curve in the exterior, parametrised by
  any parameter `λ` (no affine parametrisation needed), the elapsed coordinate time is
  `Δt = Δr* = (r₂ − r₁) + 2M log((r₂ − 2M)/(r₁ − 2M))`.
* `travelTime_flat` : for `M = 0` this is `r₂ − r₁` (flat space).
* `tendsto_travelTime_horizon` : for `M > 0` the coordinate travel time to a fixed `r₂` diverges
  as the emission radius tends to the horizon `2M` from outside.
* `arrival_sub_arrival` : two outgoing rays from `r₁` to `r₂` emitted `Δ` apart in coordinate time
  arrive `Δ` apart (the travel time depends only on the radii). This is the coordinate-time input
  to the static-observer gravitational redshift.

## Assumptions and scope

Only the radial part of the metric enters (`dθ = dφ = 0`). The curve's coordinate functions
are differentiable on the parameter interval and stay in `r > 2M`; the outgoing condition is
stated as `ṫ · f(r) = ṙ`, which `radialNull_iff` shows is the null condition's `+` branch.
Nothing here is about a numerical ray tracer.
-/

namespace PhysLibRelativity.GR

open Real Filter Topology Set

/-- The Schwarzschild lapse function `f(r) = 1 − 2M/r`. -/
noncomputable def lapse (M r : ℝ) : ℝ := 1 - 2 * M / r

/-- The tortoise coordinate `r* = r + 2M log(r − 2M)` (exterior). -/
noncomputable def tortoise (M r : ℝ) : ℝ := r + 2 * M * log (r - 2 * M)

/-- Coordinate time for an outgoing radial light ray from `r₁` to `r₂` in the exterior. -/
noncomputable def travelTime (M r₁ r₂ : ℝ) : ℝ :=
  (r₂ - r₁) + 2 * M * log ((r₂ - 2 * M) / (r₁ - 2 * M))

variable {M : ℝ}

lemma lapse_pos (hM : 0 ≤ M) {r : ℝ} (hr : 2 * M < r) : 0 < lapse M r := by
  have hr0 : 0 < r := by linarith
  rw [lapse, sub_pos, div_lt_one hr0]
  exact hr

lemma lapse_eq (hM : 0 ≤ M) {r : ℝ} (hr : 2 * M < r) : lapse M r = (r - 2 * M) / r := by
  have hr0 : r ≠ 0 := by linarith
  rw [lapse]; field_simp

/-- Radial null condition `−f ṫ² + ṙ²/f = 0` in the exterior. -/
theorem radialNull_iff (hM : 0 ≤ M) {r : ℝ} (hr : 2 * M < r) (tdot rdot : ℝ) :
    -lapse M r * tdot ^ 2 + rdot ^ 2 / lapse M r = 0 ↔
      tdot * lapse M r = rdot ∨ tdot * lapse M r = -rdot := by
  have hf0 : lapse M r ≠ 0 := (lapse_pos hM hr).ne'
  have key : -lapse M r * tdot ^ 2 + rdot ^ 2 / lapse M r
      = (rdot ^ 2 - (tdot * lapse M r) ^ 2) / lapse M r := by
    field_simp; ring
  rw [key, div_eq_zero_iff, or_iff_left hf0, sub_eq_zero, eq_comm,
    sq_eq_sq_iff_eq_or_eq_neg]

lemma hasDerivAt_tortoise (hM : 0 ≤ M) {r : ℝ} (hr : 2 * M < r) :
    HasDerivAt (tortoise M) (1 / lapse M r) r := by
  have hr2 : r - 2 * M ≠ 0 := by linarith
  have h : HasDerivAt (fun x => log (x - 2 * M)) (1 / (r - 2 * M)) r := by
    simpa using ((hasDerivAt_id' r).sub_const (2 * M)).log hr2
  have h' : HasDerivAt (fun x => x + 2 * M * log (x - 2 * M)) (1 + 2 * M * (1 / (r - 2 * M))) r :=
    (hasDerivAt_id' r).add (h.const_mul (2 * M))
  refine h'.congr_deriv ?_
  rw [lapse_eq hM hr]
  have hr0 : r ≠ 0 := by linarith
  field_simp
  ring

/-- **Coordinate time along an outgoing radial null curve.** Let `λ ↦ (t(λ), r(λ))` be a
curve on `[λ₁, λ₂]` that stays in the exterior `r > 2M` and satisfies the outgoing radial null
condition `ṫ f(r) = ṙ`. Then `t(λ₂) − t(λ₁) = r*(r(λ₂)) − r*(r(λ₁))`. -/
theorem outgoing_coordTime (hM : 0 ≤ M) {t r t' r' : ℝ → ℝ} {l₁ l₂ : ℝ} (hl : l₁ ≤ l₂)
    (ht : ∀ l ∈ Icc l₁ l₂, HasDerivAt t (t' l) l)
    (hr : ∀ l ∈ Icc l₁ l₂, HasDerivAt r (r' l) l)
    (hext : ∀ l ∈ Icc l₁ l₂, 2 * M < r l)
    (hnull : ∀ l ∈ Icc l₁ l₂, t' l * lapse M (r l) = r' l) :
    t l₂ - t l₁ = tortoise M (r l₂) - tortoise M (r l₁) := by
  -- `g = t − r* ∘ r` has zero derivative on the interval.
  set g : ℝ → ℝ := fun l => t l - tortoise M (r l)
  have hg : ∀ l ∈ Icc l₁ l₂, HasDerivAt g 0 l := by
    intro l hl'
    have h1 := (hasDerivAt_tortoise hM (hext l hl')).comp l (hr l hl')
    have h2 : HasDerivAt g (t' l - 1 / lapse M (r l) * r' l) l := (ht l hl').sub h1
    refine h2.congr_deriv ?_
    have hf := (lapse_pos hM (hext l hl')).ne'
    rw [← hnull l hl']
    field_simp
    ring
  have hcont : ContinuousOn g (Icc l₁ l₂) := fun l hl' => (hg l hl').continuousAt.continuousWithinAt
  have hconst := constant_of_has_deriv_right_zero hcont
    (fun l hl' => (hg l (Ico_subset_Icc_self hl')).hasDerivWithinAt) l₂ ⟨hl, le_rfl⟩
  simp only [g] at hconst
  linarith

lemma tortoise_sub {r₁ r₂ : ℝ} (h₁ : 2 * M < r₁) (h₂ : 2 * M < r₂) :
    tortoise M r₂ - tortoise M r₁ = travelTime M r₁ r₂ := by
  rw [tortoise, tortoise, travelTime, log_div (by linarith) (by linarith)]
  ring

/-- Closed form of the coordinate travel time along an outgoing radial null curve. -/
theorem outgoing_coordTime_eq (hM : 0 ≤ M) {t r t' r' : ℝ → ℝ} {l₁ l₂ : ℝ} (hl : l₁ ≤ l₂)
    (ht : ∀ l ∈ Icc l₁ l₂, HasDerivAt t (t' l) l)
    (hr : ∀ l ∈ Icc l₁ l₂, HasDerivAt r (r' l) l)
    (hext : ∀ l ∈ Icc l₁ l₂, 2 * M < r l)
    (hnull : ∀ l ∈ Icc l₁ l₂, t' l * lapse M (r l) = r' l) :
    t l₂ - t l₁ = travelTime M (r l₁) (r l₂) := by
  rw [outgoing_coordTime hM hl ht hr hext hnull,
    tortoise_sub (hext l₁ ⟨le_rfl, hl⟩) (hext l₂ ⟨hl, le_rfl⟩)]

/-- Flat-space check: with `M = 0` the travel time is `r₂ − r₁`. -/
lemma travelTime_flat (r₁ r₂ : ℝ) : travelTime 0 r₁ r₂ = r₂ - r₁ := by
  simp [travelTime]

/-- For `M > 0` the coordinate travel time out to a fixed radius `r₂ > 2M` diverges as the
emission radius approaches the horizon from outside. -/
theorem tendsto_travelTime_horizon (hM : 0 < M) {r₂ : ℝ} (h₂ : 2 * M < r₂) :
    Tendsto (fun r₁ => travelTime M r₁ r₂) (𝓝[>] (2 * M)) atTop := by
  -- `travelTime M r₁ r₂ = (r₂ − r₁) + 2M log(r₂ − 2M) − 2M log(r₁ − 2M)` near the horizon.
  have hlog : Tendsto (fun r₁ => log (r₁ - 2 * M)) (𝓝[>] (2 * M)) atBot := by
    have h0 : Tendsto (fun r₁ => r₁ - 2 * M) (𝓝[>] (2 * M)) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have h := ((continuous_sub_right (2 * M)).tendsto (2 * M)).mono_left
          (nhdsWithin_le_nhds (s := Ioi (2 * M)))
        simpa using h
      · filter_upwards [self_mem_nhdsWithin] with x (hx : 2 * M < x)
        simpa using hx
    exact tendsto_log_nhdsGT_zero.comp h0
  have hmain : Tendsto (fun r₁ => -(2 * M) * log (r₁ - 2 * M)) (𝓝[>] (2 * M)) atTop :=
    hlog.const_mul_atBot_of_neg (by linarith)
  have hrest : Tendsto (fun r₁ => (r₂ - r₁) + 2 * M * log (r₂ - 2 * M)) (𝓝[>] (2 * M))
      (𝓝 ((r₂ - 2 * M) + 2 * M * log (r₂ - 2 * M))) :=
    (((continuous_const.sub continuous_id).add continuous_const).tendsto (2 * M)).mono_left
      nhdsWithin_le_nhds (f := fun r₁ : ℝ => (r₂ - r₁) + 2 * M * log (r₂ - 2 * M))
  refine (hrest.add_atTop hmain).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r₁ (hr₁ : 2 * M < r₁)
  rw [travelTime, log_div (by linarith) (by linarith)]
  ring

/-- Two outgoing rays from `r₁` to `r₂`, emitted `Δ` apart in coordinate time, arrive `Δ` apart:
the coordinate travel time depends only on the radii (the metric is static). -/
theorem arrival_sub_arrival {r₁ r₂ : ℝ} {te ta te' ta' : ℝ}
    (hray : ta - te = travelTime M r₁ r₂) (hray' : ta' - te' = travelTime M r₁ r₂) :
    ta' - ta = te' - te := by
  linarith

/-- Gravitational redshift between static observers. A static observer at radius `r` has proper
time `dτ = √f(r) dt`. With equal coordinate intervals `Δ` at emitter `r₁` and receiver `r₂`
(`arrival_sub_arrival`), the received-to-emitted frequency ratio is `√(f(r₁)/f(r₂))`. -/
theorem redshift_ratio (hM : 0 ≤ M) {r₁ r₂ Δ : ℝ} (h₂ : 2 * M < r₂)
    (hΔ : 0 < Δ) :
    (√(lapse M r₁) * Δ) / (√(lapse M r₂) * Δ) = √(lapse M r₁ / lapse M r₂) := by
  have hf₂ := lapse_pos hM h₂
  rw [sqrt_div' _ hf₂.le, mul_div_mul_right _ _ hΔ.ne']

end PhysLibRelativity.GR
