/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhysLibRelativity.GR.RadialRay

/-!
# Where a light ray in the Schwarzschild exterior ends up

A ray of energy `E` and angular momentum `L` obeys `r̈ = −V'(r)/2`, `V = (1 − 2m/r) L²/r²`, and `ṙ² = E² − V`.
The barrier `V` peaks at `r = 3m` with height `L²/27m²`, so everything turns on whether `b² = L²/E²` is below or
above `27 m²`, and on which side of the peak the ray starts. The theorems follow the ray in time; they do not
only look at the potential. GRKit's `Schwarzschild::launch` decides by the same cases.

**Rays that escape** last for every affine parameter `l ≥ 0`: `Ray`, `Ray.escapes_of_sub`,
`Ray.escapes_of_super`, `Ray.stays_outside`.

**Rays that fall in** reach `r = 0` at a finite affine parameter, so they are rays on `[0, T)` (`RayTo`).
`RayTo.absorbed_of_sub` and `RayTo.absorbed_of_super` take any such piece of a ray, however short, follow it as
far as it goes, and prove that it passes every radius below its start, the horizon included, and ends at
`r = 0`. `RayTo.stays_inside` holds along any piece. `absorbed_sub` and `absorbed_super` say the same from the
start data alone, so the hypotheses are met by a ray from every such start; `example_sub` and `example_super`
are two starts in numbers.
-/

namespace PhysLibRelativity.GR.RayFate

open Real Set Filter Topology

/-- A ray that lasts for every affine parameter `l ≥ 0`: the second-order equation, and the energy at the start.
Rays that escape are of this kind. Rays that fall in are not (`Ray.false_of_sub`, `Ray.false_of_super`): they
reach `r = 0` at a finite `l`, and are covered by `RayTo`. -/
structure Ray (M L E : ℝ) (r v : ℝ → ℝ) : Prop where
  pos : ∀ l, 0 ≤ l → 0 < r l
  dr : ∀ l, 0 ≤ l → HasDerivAt r (v l) l
  dv : ∀ l, 0 ≤ l → HasDerivAt v (-(dVeffNull M L (r l) / 2)) l
  start : v 0 ^ 2 = E ^ 2 - VeffNull M L (r 0)

/-- Any stretch of a ray that lasts for ever is a ray on that stretch. -/
lemma Ray.rayTo {M L E T : ℝ} {r v : ℝ → ℝ} (h : Ray M L E r v) (hT : 0 < T) : RayTo M L E r v T :=
  ⟨hT, fun l h0 _ => h.pos l h0, fun l h0 _ => h.dr l h0, fun l h0 _ => h.dv l h0, h.start⟩

/-! ### Rays that fall in -/

namespace RayTo

variable {M L E T : ℝ} {r v : ℝ → ℝ}

/-- **Above the critical impact parameter a ray that starts inside the photon sphere stays inside**, for as long
as it lasts. -/
theorem stays_inside (h : RayTo M L E r v T) (hM : 0 < M) (hb : 27 * M ^ 2 * E ^ 2 < L ^ 2)
    (hr : r 0 < 3 * M) {l : ℝ} (hl : 0 ≤ l) (hT : l < T) : r l < 3 * M := by
  by_contra hc
  push Not at hc
  obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc hl (h.contR hT) ⟨hr.le, hc⟩
  have h1 := h.energy hx.1 (hx.2.trans_lt hT)
  rw [hx0] at h1
  have h2 := photonSphere_forbidden_of_gt (L := L) hM hb
  nlinarith [sq_nonneg (v x)]

/-- Below the critical impact parameter an ingoing ray stays ingoing, at a rate of at least
`√(E² − L²/27M²)`. -/
lemma rate_of_sub (h : RayTo M L E r v T) (hM : 0 < M) (hb : L ^ 2 < 27 * M ^ 2 * E ^ 2) (h0 : v 0 < 0)
    {l : ℝ} (hl : 0 ≤ l) (hT : l < T) : √(E ^ 2 - L ^ 2 / (27 * M ^ 2)) ≤ -v l := by
  have hgap : 0 < E ^ 2 - L ^ 2 / (27 * M ^ 2) := by
    rw [sub_pos, div_lt_iff₀ (by positivity)]; linarith
  have hv2 : ∀ l, 0 ≤ l → l < T → E ^ 2 - L ^ 2 / (27 * M ^ 2) ≤ v l ^ 2 := by
    intro l hl hT
    rw [h.energy hl hT]; have := VeffNull_le (L := L) hM (h.pos l hl hT); linarith
  have hv : v l < 0 := by
    by_contra hc
    push Not at hc
    obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc hl (h.contV hT) ⟨h0.le, hc⟩
    have := hv2 x hx.1 (hx.2.trans_lt hT); rw [hx0] at this; linarith
  exact (sqrt_le_left (by linarith)).mpr (by rw [neg_sq]; exact hv2 l hl hT)

/-- Below the critical impact parameter an ingoing ray lasts at most `r(0)/√(E² − L²/27M²)`. -/
theorem life_le_of_sub (h : RayTo M L E r v T) (hM : 0 < M) (hb : L ^ 2 < 27 * M ^ 2 * E ^ 2)
    (h0 : v 0 < 0) : T ≤ r 0 / √(E ^ 2 - L ^ 2 / (27 * M ^ 2)) := by
  have hgap : 0 < E ^ 2 - L ^ 2 / (27 * M ^ 2) := by
    rw [sub_pos, div_lt_iff₀ (by positivity)]; linarith
  have hrate := fun l (hl : 0 ≤ l) (hT : l < T) => h.rate_of_sub hM hb h0 hl hT
  set c := √(E ^ 2 - L ^ 2 / (27 * M ^ 2))
  have hc : 0 < c := sqrt_pos.mpr hgap
  by_contra hlt
  push Not at hlt
  have hx : 0 ≤ r 0 / c := div_nonneg (h.pos 0 le_rfl h.life).le hc.le
  have h1 := growth_on (f := fun x => -r x) (f' := fun x => -v x) hx
    (fun x hx => (h.dr x hx.1 (hx.2.trans_lt hlt)).neg) (fun x hx => hrate x hx.1 (hx.2.trans_lt hlt))
  rw [sub_zero, mul_div_cancel₀ _ hc.ne'] at h1
  have := h.pos _ hx hlt
  linarith

/-- Above the critical impact parameter the rays from a start inside the photon sphere last at most a time that
depends only on `M`, `L`, `E` and the first velocity. -/
theorem exists_life_le_of_super (hM : 0 < M) (hb : 27 * M ^ 2 * E ^ 2 < L ^ 2) (v₀ : ℝ) :
    ∃ B, ∀ T r v, RayTo M L E r v T → r 0 < 3 * M → v 0 = v₀ → T ≤ B := by
  -- the ray keeps a fixed distance from 3m, because the potential there exceeds E² by a fixed amount
  have hcont : ContinuousAt (VeffNull M L) (3 * M) :=
    (hasDerivAt_VeffNull (by positivity)).continuousAt
  have hev := hcont.eventually (lt_mem_nhds (photonSphere_forbidden_of_gt (L := L) hM hb))
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.mp hev
  have hL : 0 < L ^ 2 := lt_of_le_of_lt (by positivity) hb
  set k := L ^ 2 * δ / (3 * M) ^ 4 with hk
  have hkpos : 0 < k := by positivity
  set a := (|v₀| + 1) / k
  have ha : 0 ≤ a := by positivity
  refine ⟨a + 3 * M, fun T r v h hr hv0 => ?_⟩
  by_contra hlt
  push Not at hlt
  have hfar : ∀ l, 0 ≤ l → l < T → r l ≤ 3 * M - δ := by
    intro l hl hT
    by_contra hcl
    push Not at hcl
    have h1 := h.stays_inside hM hb hr hl hT
    have h2 := hδ' (y := r l) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    have h3 := h.energy hl hT
    nlinarith [sq_nonneg (v l)]
  have hacc : ∀ l, 0 ≤ l → l < T → k ≤ -(-(dVeffNull M L (r l) / 2)) := by
    intro l hl hT
    have h1 := hfar l hl hT
    have h2 := h.pos l hl hT
    rw [dVeffNull_eq, hk, ← neg_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h3 : r l ^ 4 ≤ (3 * M) ^ 4 := pow_le_pow_left₀ h2.le (by linarith) 4
    have h4 : L ^ 2 * δ ≤ -(L ^ 2 * (r l - 3 * M)) := by nlinarith
    exact mul_le_mul h4 h3 (by positivity) (le_trans (by positivity) h4)
  -- so ṙ falls at least linearly, is below −1 after the time a, and r cannot stay positive
  have hv : ∀ l, 0 ≤ l → l < T → v l ≤ v₀ - k * l := by
    intro l hl hT
    have := growth_on (f := fun x => -v x) hl (fun x hx => (h.dv x hx.1 (hx.2.trans_lt hT)).neg)
      (fun x hx => hacc x hx.1 (hx.2.trans_lt hT))
    simp only [sub_zero, hv0] at this; linarith
  have hv1 : ∀ l, a ≤ l → l < T → 1 ≤ -v l := by
    intro l hl hT
    have h1 := hv l (ha.trans hl) hT
    have h2 : k * a = |v₀| + 1 := by simp only [a]; field_simp
    have h3 := mul_le_mul_of_nonneg_left hl hkpos.le
    have := le_abs_self v₀; linarith
  have h5 := growth_on (f := fun x => -r x) (f' := fun x => -v x) (a := a) (b := a + 3 * M) (c := 1)
    (by linarith) (fun x hx => (h.dr x (ha.trans hx.1) (hx.2.trans_lt hlt)).neg)
    (fun x hx => hv1 x hx.1 (hx.2.trans_lt hlt))
  have h6 := h.pos (a + 3 * M) (by positivity) hlt
  have h7 := h.stays_inside hM hb hr ha (by linarith)
  linarith

/-- **Below the critical impact parameter an ingoing ray falls in.** Any piece of such a ray, on `[0, T)`,
continues to a maximal one, on `[0, T')`. That one passes every radius between its start and `r = 0`, the horizon
`r = 2M` included, and tends to `r = 0`. It lasts at most `r(0)/√(E² − L²/27M²)`. -/
theorem absorbed_of_sub (h : RayTo M L E r v T) (hM : 0 < M) (hb : L ^ 2 < 27 * M ^ 2 * E ^ 2)
    (h0 : v 0 < 0) :
    ∃ r' v' T', MaximalRay M L E r' v' T' ∧ T ≤ T' ∧ (∀ l, l < T → r' l = r l ∧ v' l = v l) ∧
      (∃ l, 0 ≤ l ∧ l < T' ∧ r' l ≤ 2 * M) ∧ (∀ ρ, 0 < ρ → ρ ≤ r 0 → ∃ l, 0 ≤ l ∧ l < T' ∧ r' l = ρ) ∧
      Tendsto r' (𝓝[<] T') (𝓝 0) ∧ T' ≤ r 0 / √(E ^ 2 - L ^ 2 / (27 * M ^ 2)) := by
  obtain ⟨r', v', T', h1, h2, h3⟩ := h.exists_maximal
    (B := r 0 / √(E ^ 2 - L ^ 2 / (27 * M ^ 2))) (fun T' r' v' h1 h2 h3 => by
      rw [← h2]; exact h1.life_le_of_sub hM hb (h3 ▸ h0))
  have hr0 := (h3 0 h.life).1
  have hv0 := (h3 0 h.life).2
  have h0' : v' 0 < 0 := by rw [hv0]; exact h0
  refine ⟨r', v', T', h1, h2, h3, h1.crosses hM, fun ρ hρ hρr => h1.reaches hρ (by rw [hr0]; exact hρr),
    h1.tendsto_zero le_rfl h1.life fun l hl hT => ?_, by
      rw [← hr0]; exact h1.toRayTo.life_le_of_sub hM hb h0'⟩
  have := h1.toRayTo.rate_of_sub hM hb h0' hl hT
  linarith [sqrt_nonneg (E ^ 2 - L ^ 2 / (27 * M ^ 2))]

/-- **Above the critical impact parameter every ray that starts inside the photon sphere falls in**, the outgoing
ones after turning back below `3M`. Any piece of such a ray, on `[0, T)`, continues to a maximal one, on
`[0, T')`. That one stays inside `3M`, passes every radius between its start and `r = 0`, the horizon `r = 2M`
included, and tends to `r = 0`. -/
theorem absorbed_of_super (h : RayTo M L E r v T) (hM : 0 < M) (hb : 27 * M ^ 2 * E ^ 2 < L ^ 2)
    (hr : r 0 < 3 * M) :
    ∃ r' v' T', MaximalRay M L E r' v' T' ∧ T ≤ T' ∧ (∀ l, l < T → r' l = r l ∧ v' l = v l) ∧
      (∃ l, 0 ≤ l ∧ l < T' ∧ r' l ≤ 2 * M) ∧ (∀ ρ, 0 < ρ → ρ ≤ r 0 → ∃ l, 0 ≤ l ∧ l < T' ∧ r' l = ρ) ∧
      Tendsto r' (𝓝[<] T') (𝓝 0) ∧ ∀ l, 0 ≤ l → l < T' → r' l < 3 * M := by
  obtain ⟨B, hB⟩ := exists_life_le_of_super (E := E) hM hb (v 0)
  obtain ⟨r', v', T', h1, h2, h3⟩ := h.exists_maximal
    (B := B) (fun T' r' v' h1 h2 h3 => hB T' r' v' h1 (h2 ▸ hr) h3)
  have hr0 := (h3 0 h.life).1
  have hr' : r' 0 < 3 * M := by rw [hr0]; exact hr
  have hin := fun l (hl : 0 ≤ l) (hT : l < T') => h1.toRayTo.stays_inside hM hb hr' hl hT
  have hreach := fun ρ (hρ : 0 < ρ) (hρr : ρ ≤ r 0) => h1.reaches hρ (by rw [hr0]; exact hρr)
  -- somewhere on the way to half its first radius the ray moves inwards, and from then on it always does
  have hpos := h.pos 0 le_rfl h.life
  obtain ⟨b, hb0, hbT, hbr⟩ := hreach (r 0 / 2) (half_pos hpos) (by linarith)
  have hx : ∃ x, 0 ≤ x ∧ x < T' ∧ v' x ≤ 0 := by
    by_contra hc
    push Not at hc
    have := growth_on (f := r') (c := 0) hb0 (fun x hx => h1.dr x hx.1 (hx.2.trans_lt hbT))
      (fun x hx => (hc x hx.1 (hx.2.trans_lt hbT)).le)
    linarith
  obtain ⟨x, hx0, hxT, hxv⟩ := hx
  refine ⟨r', v', T', h1, h2, h3, h1.crosses hM, hreach, h1.tendsto_zero hx0 hxT fun l hl hT => ?_, hin⟩
  have h4 := growth_on (f := fun y => -v' y) (c := 0) hl
    (fun y hy => (h1.dv y (hx0.trans hy.1) (hy.2.trans_lt hT)).neg) (fun y hy => by
      have h5 := hin y (hx0.trans hy.1) (hy.2.trans_lt hT)
      have h6 := h1.pos y (hx0.trans hy.1) (hy.2.trans_lt hT)
      rw [dVeffNull_eq, ← neg_div]
      exact div_nonneg (by nlinarith [sq_nonneg L]) (by positivity))
  linarith

end RayTo

/-- **From the start data alone, below the critical impact parameter**: every start with `r₀ > 0`, `v₀ < 0` and
`v₀² = E² − V(r₀)` has a ray, and that ray passes the horizon and ends at `r = 0`. -/
theorem absorbed_sub {M L E r₀ v₀ : ℝ} (hM : 0 < M) (hb : L ^ 2 < 27 * M ^ 2 * E ^ 2) (hr : 0 < r₀)
    (hv : v₀ < 0) (hE : v₀ ^ 2 = E ^ 2 - VeffNull M L r₀) :
    ∃ r v T, MaximalRay M L E r v T ∧ r 0 = r₀ ∧ v 0 = v₀ ∧ (∃ l, 0 ≤ l ∧ l < T ∧ r l ≤ 2 * M) ∧
      Tendsto r (𝓝[<] T) (𝓝 0) := by
  obtain ⟨r, v, T, h, h1, h2⟩ := exists_rayTo hr hE
  obtain ⟨r', v', T', h3, -, h4, h5, -, h6, -⟩ := h.absorbed_of_sub hM hb (by rw [h2]; exact hv)
  exact ⟨r', v', T', h3, (h4 0 h.life).1.trans h1, (h4 0 h.life).2.trans h2, h5, h6⟩

/-- **From the start data alone, above the critical impact parameter**: every start with `0 < r₀ < 3M` and
`v₀² = E² − V(r₀)`, ingoing or outgoing, has a ray, and that ray passes the horizon and ends at `r = 0`. -/
theorem absorbed_super {M L E r₀ v₀ : ℝ} (hM : 0 < M) (hb : 27 * M ^ 2 * E ^ 2 < L ^ 2) (hr : 0 < r₀)
    (hr3 : r₀ < 3 * M) (hE : v₀ ^ 2 = E ^ 2 - VeffNull M L r₀) :
    ∃ r v T, MaximalRay M L E r v T ∧ r 0 = r₀ ∧ v 0 = v₀ ∧ (∃ l, 0 ≤ l ∧ l < T ∧ r l ≤ 2 * M) ∧
      Tendsto r (𝓝[<] T) (𝓝 0) := by
  obtain ⟨r, v, T, h, h1, h2⟩ := exists_rayTo hr hE
  obtain ⟨r', v', T', h3, -, h4, h5, -, h6, -⟩ := h.absorbed_of_super hM hb (by rw [h1]; exact hr3)
  exact ⟨r', v', T', h3, (h4 0 h.life).1.trans h1, (h4 0 h.life).2.trans h2, h5, h6⟩

/-- A start in numbers for `absorbed_sub`: `M = 1`, `L = 9`, `E = 7/4`, so `b = 36/7 ≈ 5.14`, just below
`3√3 ≈ 5.20`. From `r = 6`, outside the photon sphere, the ray moves in at `ṙ = −5/4` and falls in. -/
theorem example_sub : ∃ r v T, MaximalRay 1 9 (7 / 4) r v T ∧ r 0 = 6 ∧ v 0 = -(5 / 4) ∧
    (∃ l, 0 ≤ l ∧ l < T ∧ r l ≤ 2 * 1) ∧ Tendsto r (𝓝[<] T) (𝓝 0) :=
  absorbed_sub one_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num [VeffNull, lapse])

/-- A start in numbers for `absorbed_super`: `M = 1`, `L = 25`, `E = 9/2`, so `b = 50/9 ≈ 5.56`, above
`3√3 ≈ 5.20`. From `r = 5/2`, between the horizon and the photon sphere, the ray first moves out at `ṙ = 1/2`,
turns back below `r = 3` and falls in. -/
theorem example_super : ∃ r v T, MaximalRay 1 25 (9 / 2) r v T ∧ r 0 = 5 / 2 ∧ v 0 = 1 / 2 ∧
    (∃ l, 0 ≤ l ∧ l < T ∧ r l ≤ 2 * 1) ∧ Tendsto r (𝓝[<] T) (𝓝 0) :=
  absorbed_super one_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num [VeffNull, lapse])

/-! ### Rays that last for ever -/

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

/-- **No ingoing ray below the critical impact parameter lasts for ever**: it reaches `r = 0` first. -/
theorem false_of_sub (hb : L ^ 2 < 27 * M ^ 2 * E ^ 2) (h0 : v 0 < 0) : False := by
  have hr := h.pos 0 le_rfl
  have hT : 0 < r 0 / √(E ^ 2 - L ^ 2 / (27 * M ^ 2)) + 1 := by positivity
  have := (h.rayTo hT).life_le_of_sub hM hb h0
  linarith

/-- **No ray above the critical impact parameter that starts inside the photon sphere lasts for ever**: it
reaches `r = 0` first. -/
theorem false_of_super (hb : 27 * M ^ 2 * E ^ 2 < L ^ 2) (hr : r 0 < 3 * M) : False := by
  obtain ⟨B, hB⟩ := RayTo.exists_life_le_of_super (E := E) hM hb (v 0)
  have := hB _ r v (h.rayTo (by positivity : 0 < |B| + 1)) hr rfl
  linarith [le_abs_self B]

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
