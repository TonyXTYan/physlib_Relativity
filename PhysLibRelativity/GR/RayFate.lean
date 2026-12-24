/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhysLibRelativity.GR.SchwarzschildOrbits
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Where a light ray in the Schwarzschild exterior ends up

A ray of energy `E` and angular momentum `L` obeys `r̈ = −V'(r)/2`, `V = (1 − 2m/r) L²/r²`, and `ṙ² = E² − V`.
The barrier `V` peaks at `r = 3m` with height `L²/27m²`, so everything turns on whether `b² = L²/E²` is below or
above `27 m²`, and on which side of the peak the ray starts. The theorems follow the ray in time; they do not
only look at the potential. GRKit's `Schwarzschild::launch` decides by the same cases.

**Rays that fall in are not covered yet.** `Ray` asks for `r > 0` at every affine parameter `l ≥ 0`, and a ray
that falls in reaches `r = 0` at a finite one. So no ray satisfies the hypotheses of `Ray.absorbed_of_sub`,
`Ray.absorbed_of_super` and `Ray.stays_inside`, and these three say nothing about light.
-/

namespace PhysLibRelativity.GR.RayFate

open Real Set

/-- A ray for affine parameter `l ≥ 0`: the second-order equation, and the energy at the start. It has
`r > 0` for all `l ≥ 0`, which leaves out every ray that falls in. -/
structure Ray (M L E : ℝ) (r v : ℝ → ℝ) : Prop where
  pos : ∀ l, 0 ≤ l → 0 < r l
  dr : ∀ l, 0 ≤ l → HasDerivAt r (v l) l
  dv : ∀ l, 0 ≤ l → HasDerivAt v (-(dVeffNull M L (r l) / 2)) l
  start : v 0 ^ 2 = E ^ 2 - VeffNull M L (r 0)

namespace Ray

variable {M L E : ℝ} {r v : ℝ → ℝ} (h : Ray M L E r v)
include h

lemma contR : ContinuousOn r (Ici 0) := fun l hl => (h.dr l hl).continuousAt.continuousWithinAt
lemma contV : ContinuousOn v (Ici 0) := fun l hl => (h.dv l hl).continuousAt.continuousWithinAt

/-- `ṙ² + V` is conserved. -/
theorem energy {l : ℝ} (hl : 0 ≤ l) : v l ^ 2 = E ^ 2 - VeffNull M L (r l) := by
  have hd : ∀ x, 0 ≤ x → HasDerivAt (fun x => v x ^ 2 + VeffNull M L (r x)) 0 x := by
    intro x hx
    have h1 := (h.dv x hx).fun_pow 2
    have h2 := (hasDerivAt_VeffNull (M := M) (L := L) (h.pos x hx).ne').comp x (h.dr x hx)
    exact (h1.add h2).congr_deriv (by push_cast; ring)
  have := constant_of_has_deriv_right_zero (a := 0) (b := l)
    (f := fun x => v x ^ 2 + VeffNull M L (r x))
    (fun x hx => (hd x hx.1).continuousAt.continuousWithinAt)
    (fun x hx => (hd x hx.1).hasDerivWithinAt) l ⟨hl, le_rfl⟩
  have h0 := h.start
  linarith

/-- A velocity that cannot vanish keeps its sign. -/
lemma sign_kept (hne : ∀ l, 0 ≤ l → v l ≠ 0) (h0 : 0 < v 0) {l : ℝ} (hl : 0 ≤ l) : 0 < v l := by
  by_contra hc
  push Not at hc
  obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc' hl (h.contV.mono Icc_subset_Ici_self) ⟨hc, h0.le⟩
  exact hne x hx.1 hx0

omit h in
/-- Growth at least `c` per unit parameter. -/
lemma linear_growth {f f' : ℝ → ℝ} {a c : ℝ} (hd : ∀ l, a ≤ l → HasDerivAt f (f' l) l)
    (hc : ∀ l, a ≤ l → c ≤ f' l) {l : ℝ} (hl : a ≤ l) : f a + c * (l - a) ≤ f l := by
  have := (convex_Ici a).mul_sub_le_image_sub_of_le_deriv (f := f)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx => by rw [(hd x (interior_subset hx)).deriv]; exact hc x (interior_subset hx))
    a self_mem_Ici l hl hl
  linarith

variable (hM : 0 < M)
include hM

omit h hM in
lemma dV_eq (l : ℝ) : -(dVeffNull M L (r l) / 2) = L ^ 2 * (r l - 3 * M) / r l ^ 4 := by
  rw [dVeffNull]; ring

/-- **Below the critical impact parameter an outgoing ray escapes, from anywhere**, inside the photon sphere
too: `r` grows at least linearly. -/
theorem escapes_of_sub (hb : L ^ 2 < 27 * M ^ 2 * E ^ 2) (h0 : 0 < v 0) :
    ∃ c, 0 < c ∧ ∀ l, 0 ≤ l → r 0 + c * l ≤ r l := by
  have hgap : 0 < E ^ 2 - L ^ 2 / (27 * M ^ 2) := by
    rw [sub_pos, div_lt_iff₀ (by positivity)]; linarith
  have hv2 : ∀ l, 0 ≤ l → E ^ 2 - L ^ 2 / (27 * M ^ 2) ≤ v l ^ 2 := by
    intro l hl
    rw [h.energy hl]; have := VeffNull_le (L := L) hM (h.pos l hl); linarith
  have hv := fun l hl => h.sign_kept (fun l hl h0 => by have := hv2 l hl; rw [h0] at this; linarith) h0
    (l := l) hl
  refine ⟨√(E ^ 2 - L ^ 2 / (27 * M ^ 2)), sqrt_pos.mpr hgap, fun l hl => ?_⟩
  have := linear_growth (f := r) h.dr (fun x hx => (sqrt_le_left (hv x hx).le).mpr (hv2 x hx)) hl
  simpa using this

/-- **Applies to no ray, so this is not a result about absorption**: an ingoing ray below the critical impact
parameter would reach `r = 0` at a finite `l`, and `Ray` asks for `r > 0` at every `l ≥ 0`. -/
theorem absorbed_of_sub (hb : L ^ 2 < 27 * M ^ 2 * E ^ 2) (h0 : v 0 < 0) :
    ∃ l, 0 ≤ l ∧ r l ≤ 2 * M := by
  by_contra hc
  push Not at hc
  have hgap : 0 < E ^ 2 - L ^ 2 / (27 * M ^ 2) := by
    rw [sub_pos, div_lt_iff₀ (by positivity)]; linarith
  have hv2 : ∀ l, 0 ≤ l → E ^ 2 - L ^ 2 / (27 * M ^ 2) ≤ v l ^ 2 := by
    intro l hl
    rw [h.energy hl]; have := VeffNull_le (L := L) hM (h.pos l hl); linarith
  have hv : ∀ l, 0 ≤ l → v l < 0 := by
    intro l hl
    by_contra hc
    push Not at hc
    obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc hl (h.contV.mono Icc_subset_Ici_self) ⟨h0.le, hc⟩
    have := hv2 x hx.1; rw [hx0] at this; linarith
  set c := √(E ^ 2 - L ^ 2 / (27 * M ^ 2))
  have hcpos : 0 < c := sqrt_pos.mpr hgap
  have hg : ∀ l, 0 ≤ l → -r 0 + c * (l - 0) ≤ -r l := fun l hl =>
    linear_growth (f := fun x => -r x) (f' := fun x => -v x) (fun x hx => (h.dr x hx).neg)
      (fun x hx => (sqrt_le_left (by linarith [hv x hx])).mpr (by rw [neg_sq]; exact hv2 x hx)) hl
  have h1 := hg (r 0 / c) (div_nonneg (h.pos 0 le_rfl).le hcpos.le)
  have h2 := hc (r 0 / c) (div_nonneg (h.pos 0 le_rfl).le hcpos.le)
  rw [sub_zero, mul_div_cancel₀ _ hcpos.ne'] at h1
  linarith

/-- **Applies to no ray** (see `absorbed_of_super`, which has the same hypotheses). It says that above the
critical impact parameter a ray that starts inside the photon sphere stays below `3m`. -/
theorem stays_inside (hb : 27 * M ^ 2 * E ^ 2 < L ^ 2) (hr : r 0 < 3 * M) {l : ℝ} (hl : 0 ≤ l) :
    r l < 3 * M := by
  by_contra hc
  push Not at hc
  obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc hl (h.contR.mono Icc_subset_Ici_self) ⟨hr.le, hc⟩
  have h1 := h.energy hx.1
  rw [hx0] at h1
  have h2 := photonSphere_forbidden_of_gt (L := L) hM hb
  nlinarith [sq_nonneg (v x)]

/-- Above the critical impact parameter a ray that starts outside the photon sphere never reaches `3m`. -/
theorem stays_outside (hb : 27 * M ^ 2 * E ^ 2 < L ^ 2) (hr : 3 * M < r 0) {l : ℝ} (hl : 0 ≤ l) :
    3 * M < r l := by
  by_contra hc
  push Not at hc
  obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc' hl (h.contR.mono Icc_subset_Ici_self) ⟨hc, hr.le⟩
  have h1 := h.energy hx.1
  rw [hx0] at h1
  have h2 := photonSphere_forbidden_of_gt (L := L) hM hb
  nlinarith [sq_nonneg (v x)]

/-- **Applies to no ray, so this is not a result about absorption**: above the critical impact parameter a ray
that starts inside the photon sphere would reach `r = 0` at a finite `l`, and `Ray` asks for `r > 0` at every
`l ≥ 0`. -/
theorem absorbed_of_super (hb : 27 * M ^ 2 * E ^ 2 < L ^ 2) (hr : r 0 < 3 * M) :
    ∃ l, 0 ≤ l ∧ r l ≤ 2 * M := by
  by_contra hc
  push Not at hc
  -- the ray keeps a fixed distance from 3m, because the potential there exceeds E² by a fixed amount
  have hcont : ContinuousAt (VeffNull M L) (3 * M) :=
    (hasDerivAt_VeffNull (by positivity)).continuousAt
  have hev := hcont.eventually (lt_mem_nhds (photonSphere_forbidden_of_gt (L := L) hM hb))
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.mp hev
  have hfar : ∀ l, 0 ≤ l → r l ≤ 3 * M - δ := by
    intro l hl
    by_contra hcl
    push Not at hcl
    have h1 := h.stays_inside hM hb hr hl
    have h2 := hδ' (y := r l) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    have h3 := h.energy hl
    nlinarith [sq_nonneg (v l)]
  have hL : 0 < L ^ 2 := lt_of_le_of_lt (by positivity) hb
  set k := L ^ 2 * δ / (3 * M) ^ 4 with hk
  have hkpos : 0 < k := by positivity
  have hacc : ∀ l, 0 ≤ l → k ≤ -(-(dVeffNull M L (r l) / 2)) := by
    intro l hl
    have h1 := hfar l hl
    have h2 := h.pos l hl
    rw [dV_eq, hk, ← neg_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h3 : r l ^ 4 ≤ (3 * M) ^ 4 := pow_le_pow_left₀ h2.le (by linarith) 4
    have h4 : L ^ 2 * δ ≤ -(L ^ 2 * (r l - 3 * M)) := by nlinarith
    exact mul_le_mul h4 h3 (by positivity) (le_trans (by positivity) h4)
  -- so ṙ falls at least linearly
  have hv : ∀ l, 0 ≤ l → v l ≤ v 0 - k * l := by
    intro l hl
    have := linear_growth (f := fun x => -v x) (fun x hx => (h.dv x hx).neg) hacc hl
    simp only [sub_zero] at this; linarith
  -- after the time a it is below −1, and r cannot stay positive
  set a := (|v 0| + 1) / k
  have ha : 0 ≤ a := by positivity
  have hv1 : ∀ l, a ≤ l → 1 ≤ -v l := by
    intro l hl
    have h1 := hv l (ha.trans hl)
    have h2 : k * a = |v 0| + 1 := by simp only [a]; field_simp
    have h3 := mul_le_mul_of_nonneg_left hl hkpos.le
    have := le_abs_self (v 0); linarith
  have h5 := linear_growth (f := fun x => -r x) (f' := fun x => -v x) (a := a) (c := 1)
    (fun x hx => (h.dr x (ha.trans hx)).neg) hv1 (l := a + r a)
    (by linarith [h.pos a ha])
  have h6 := h.pos (a + r a) (by linarith [h.pos a ha])
  linarith

/-- **Above it every ray that starts outside the photon sphere escapes**, the ingoing ones after turning at
their periapsis. -/
theorem escapes_of_super (hb : 27 * M ^ 2 * E ^ 2 < L ^ 2) (hr : 3 * M < r 0) :
    ∃ a c, 0 ≤ a ∧ 0 < c ∧ ∀ l, a ≤ l → r a + c * (l - a) ≤ r l := by
  have hL : 0 < L ^ 2 := lt_of_le_of_lt (by positivity) hb
  have hacc : ∀ l, 0 ≤ l → 0 < -(dVeffNull M L (r l) / 2) := by
    intro l hl
    rw [dV_eq]
    have h1 := h.stays_outside hM hb hr hl
    have := h.pos l hl
    exact div_pos (mul_pos hL (by linarith)) (by positivity)
  -- once outgoing, always outgoing, at no less than the present rate
  have hgo : ∀ a, 0 ≤ a → 0 < v a → ∀ l, a ≤ l → r a + v a * (l - a) ≤ r l := by
    intro a ha _ l hl
    refine linear_growth (f := r) (fun x hx => h.dr x (ha.trans hx)) (fun x hx => ?_) hl
    have := linear_growth (f := v) (c := 0) (fun x hx => h.dv x (ha.trans hx))
      (fun x hx => (hacc x (ha.trans hx)).le) hx
    linarith
  by_contra hno
  have hv : ∀ l, 0 ≤ l → v l ≤ 0 := by
    intro l hl
    by_contra hc
    push Not at hc
    exact hno ⟨l, v l, hl, hc, hgo l hl hc⟩
  -- otherwise r never rises, stays in a bounded range off 3m, and the outward pull is bounded below
  have hdec : ∀ l, 0 ≤ l → r l ≤ r 0 := by
    intro l hl
    have := linear_growth (f := fun x => -r x) (f' := fun x => -v x) (a := 0) (c := 0)
      (fun x hx => (h.dr x hx).neg) (fun x hx => by linarith [hv x hx]) hl
    linarith
  have hcont : ContinuousAt (VeffNull M L) (3 * M) :=
    (hasDerivAt_VeffNull (by positivity)).continuousAt
  have hev := hcont.eventually (lt_mem_nhds (photonSphere_forbidden_of_gt (L := L) hM hb))
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.mp hev
  have hfar : ∀ l, 0 ≤ l → 3 * M + δ ≤ r l := by
    intro l hl
    by_contra hcl
    push Not at hcl
    have h1 := h.stays_outside hM hb hr hl
    have h2 := hδ' (y := r l) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    have h3 := h.energy hl
    nlinarith [sq_nonneg (v l)]
  have hr0 := h.pos 0 le_rfl
  set k := L ^ 2 * δ / r 0 ^ 4 with hk
  have hkpos : 0 < k := by positivity
  have hkl : ∀ l, 0 ≤ l → k ≤ -(dVeffNull M L (r l) / 2) := by
    intro l hl
    have h1 := hfar l hl
    have h2 := h.pos l hl
    rw [dV_eq, hk, div_le_div_iff₀ (by positivity) (by positivity)]
    have h3 : r l ^ 4 ≤ r 0 ^ 4 := pow_le_pow_left₀ h2.le (hdec l hl) 4
    have h4 : L ^ 2 * δ ≤ L ^ 2 * (r l - 3 * M) := by nlinarith
    exact mul_le_mul h4 h3 (by positivity) (le_trans (by positivity) h4)
  set a := (|v 0| + 1) / k
  have ha : 0 ≤ a := by positivity
  have h1 := linear_growth (f := v) h.dv hkl ha
  have h2 : k * (a - 0) = |v 0| + 1 := by simp only [a, sub_zero]; field_simp
  have h3 := hv a ha
  have := neg_abs_le (v 0)
  linarith

end Ray

/-- The code's test in the local angle: `b = r sin ψ/√(1 − 2m/r)`, so `b < b_c` is
`sin ψ < b_c √(1 − 2m/r)/r`, the escape cone of a start inside the photon sphere. -/
theorem escape_cone {M r s : ℝ} (hM : 0 < M) (hr : 2 * M < r) (hs : 0 ≤ s) :
    (r * s / √(1 - 2 * M / r)) ^ 2 < 27 * M ^ 2 ↔ s < √27 * M * √(1 - 2 * M / r) / r := by
  have h0 : 0 < r := by linarith
  have hw : 0 < √(1 - 2 * M / r) := sqrt_pos.mpr (by rw [sub_pos, div_lt_one h0]; exact hr)
  rw [show 27 * M ^ 2 = (√27 * M) ^ 2 by rw [mul_pow, sq_sqrt (by norm_num)],
    sq_lt_sq₀ (by positivity) (by positivity), div_lt_iff₀ hw, lt_div_iff₀ h0, mul_comm r s]

end PhysLibRelativity.GR.RayFate
