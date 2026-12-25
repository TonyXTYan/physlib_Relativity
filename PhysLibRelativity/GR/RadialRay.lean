/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhysLibRelativity.GR.SchwarzschildOrbits
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique

/-!
# Light rays on a finite stretch of affine parameter

The radial motion of a light ray of energy `E` and angular momentum `L` obeys `r̈ = −V'(r)/2` and
`ṙ² = E² − V(r)`, with `V = (1 − 2M/r) L²/r²`. The equation is regular at every `r > 0`, the horizon `r = 2M`
included, and singular only at `r = 0`. A ray that falls in gets there at a finite affine parameter, so it
lives on a finite stretch `[0, T)`.

The radial equation is a hypothesis here. `PhysLibRelativity.GR.PhyslibSchwarzschild` ties `ṙ² = E² − V` to
Physlib's Schwarzschild metric for `r > 2M`; that it holds unchanged at and inside the horizon is assumed.

* `RayTo` : a ray on `0 ≤ l < T`.
* `MaximalRay` : a ray on `[0, T)` such that no ray with the same start lasts longer.
* `exists_rayTo` : every start with `r > 0` and `ṙ² = E² − V` has a ray.
* `RayTo.unique` : two rays with the same start agree as long as both last.
* `RayTo.exists_maximal` : if the rays from a start last at most `B`, each of them continues to a maximal one.
* `MaximalRay.reaches` : a maximal ray that lasts a finite time passes every radius between its start and
  `r = 0`. It cannot stop anywhere else.

The solutions come from Picard–Lindelöf, applied to the equation with `r` replaced by `max r ε` in the force.
That force is bounded and Lipschitz, and a solution is a ray for as long as `r > ε`.
-/

namespace PhysLibRelativity.GR.RayFate

open Real Set Filter Topology
open scoped NNReal

/-- A ray for affine parameter `0 ≤ l < T`: `r > 0`, the second-order equation, and the energy at the start.
Nothing is asked at or after `T`, so rays that fall in are covered. -/
structure RayTo (M L E : ℝ) (r v : ℝ → ℝ) (T : ℝ) : Prop where
  life : 0 < T
  pos : ∀ l, 0 ≤ l → l < T → 0 < r l
  dr : ∀ l, 0 ≤ l → l < T → HasDerivAt r (v l) l
  dv : ∀ l, 0 ≤ l → l < T → HasDerivAt v (-(dVeffNull M L (r l) / 2)) l
  start : v 0 ^ 2 = E ^ 2 - VeffNull M L (r 0)

/-- A ray followed as far as it goes: no ray with the same start lasts longer than `T`. -/
structure MaximalRay (M L E : ℝ) (r v : ℝ → ℝ) (T : ℝ) : Prop extends RayTo M L E r v T where
  longest : ∀ T' r' v', RayTo M L E r' v' T' → r' 0 = r 0 → v' 0 = v 0 → T' ≤ T

/-- Growth at least `c` per unit parameter on `[a, b]`. -/
lemma growth_on {f f' : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hd : ∀ l ∈ Icc a b, HasDerivAt f (f' l) l)
    (hc : ∀ l ∈ Icc a b, c ≤ f' l) : f a + c * (b - a) ≤ f b := by
  have := (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv (f := f)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx => by rw [(hd x (interior_subset hx)).deriv]; exact hc x (interior_subset hx))
    a (left_mem_Icc.mpr hab) b (right_mem_Icc.mpr hab) hab
  linarith

lemma dVeffNull_eq (M L x : ℝ) : -(dVeffNull M L x / 2) = L ^ 2 * (x - 3 * M) / x ^ 4 := by
  rw [dVeffNull]; ring

/-! ### The force with `r` replaced by `max r ε` -/

/-- The radial force `−V'(r)/2`, frozen below `r = ε`. -/
noncomputable def cutForce (M L ε x : ℝ) : ℝ := -(dVeffNull M L (max x ε) / 2)

lemma cutForce_eq {M L ε x : ℝ} (hx : ε ≤ x) : cutForce M L ε x = -(dVeffNull M L x / 2) := by
  rw [cutForce, max_eq_left hx]

lemma hasDerivAt_force (M L : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun x => -(dVeffNull M L x / 2)) (L ^ 2 * (12 * M - 3 * x) / x ^ 5) x := by
  have h0 := hx.ne'
  have h1 : HasDerivAt (fun x : ℝ => L ^ 2 * (x - 3 * M) / x ^ 4)
      ((L ^ 2 * 1 * x ^ 4 - L ^ 2 * (x - 3 * M) * ((4 : ℕ) * x ^ (4 - 1))) / (x ^ 4) ^ 2) x :=
    (((hasDerivAt_id x).sub_const (3 * M)).const_mul (L ^ 2)).div (hasDerivAt_pow 4 x) (by positivity)
  have h2 : (fun x => -(dVeffNull M L x / 2)) = fun x : ℝ => L ^ 2 * (x - 3 * M) / x ^ 4 :=
    funext fun x => dVeffNull_eq M L x
  rw [h2]
  refine h1.congr_deriv ?_
  push_cast
  field_simp
  ring

lemma cutForce_bound (M L : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C, 0 ≤ C ∧ ∀ x, |cutForce M L ε x| ≤ C := by
  refine ⟨L ^ 2 * (1 / ε ^ 3 + 3 * |M| / ε ^ 4), by positivity, fun x => ?_⟩
  have hy : ε ≤ max x ε := le_max_right _ _
  rw [cutForce, dVeffNull_eq]
  generalize max x ε = y at hy
  have hy0 : 0 < y := hε.trans_le hy
  have h1 : L ^ 2 * (y - 3 * M) / y ^ 4 = L ^ 2 * (1 / y ^ 3 - 3 * M / y ^ 4) := by field_simp
  rw [h1, abs_mul, abs_of_nonneg (sq_nonneg L)]
  refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add ?_ ?_)) (sq_nonneg L)
  · rw [abs_of_pos (by positivity)]; gcongr
  · rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < y ^ 4), abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    gcongr

lemma cutForce_lipschitz (M L : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ K : ℝ≥0, LipschitzWith K (cutForce M L ε) := by
  set K : ℝ := L ^ 2 * (12 * |M| / ε ^ 5 + 3 / ε ^ 4)
  have hK : 0 ≤ K := by positivity
  have h1 : LipschitzOnWith K.toNNReal (fun x => -(dVeffNull M L x / 2)) (Ici ε) := by
    refine (convex_Ici ε).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun x hx => (hasDerivAt_force M L (hε.trans_le hx)).hasDerivWithinAt) (fun y hy => ?_)
    have hy : ε ≤ y := hy
    have hy0 : 0 < y := hε.trans_le hy
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, Real.coe_toNNReal K hK]
    have h2 : L ^ 2 * (12 * M - 3 * y) / y ^ 5 = L ^ 2 * (12 * M / y ^ 5 - 3 / y ^ 4) := by field_simp
    rw [h2, abs_mul, abs_of_nonneg (sq_nonneg L)]
    refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add ?_ ?_)) (sq_nonneg L)
    · rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < y ^ 5),
        abs_of_pos (by norm_num : (0 : ℝ) < 12)]
      gcongr
    · rw [abs_of_pos (by positivity)]; gcongr
  refine ⟨K.toNNReal * 1, ?_⟩
  have h3 : LipschitzOnWith (1 : ℝ≥0) (fun x : ℝ => max x ε) univ :=
    (LipschitzWith.id.max_const ε).lipschitzOnWith
  have h4 := h1.comp h3 (fun x _ => le_max_right x ε)
  exact lipschitzOnWith_univ.mp h4

/-- `r̈ = g(r)` with `g` bounded and Lipschitz has a solution on any interval, from any start. -/
lemma exists_second_order {g : ℝ → ℝ} {K : ℝ≥0} {C : ℝ} (hg : LipschitzWith K g) (hC0 : 0 ≤ C)
    (hC : ∀ x, |g x| ≤ C) {S : ℝ} (hS : 0 < S) (r₀ v₀ : ℝ) :
    ∃ r v : ℝ → ℝ, r 0 = r₀ ∧ v 0 = v₀ ∧
      ∀ l, -S < l → l < S → HasDerivAt r (v l) l ∧ HasDerivAt v (g (r l)) l := by
  -- in the variables `(r, 2S ṙ)` the field is small enough for one Picard step on the whole interval
  set k : ℝ := 2 * S with hk
  have hk0 : 0 < k := by positivity
  set F : ℝ × ℝ → ℝ × ℝ := fun p => (k⁻¹ * p.2, k * g p.1) with hF
  have hlip : ∃ K' : ℝ≥0, LipschitzWith K' F := by
    have h1 : LipschitzWith (‖k⁻¹‖₊ * 1) (fun p : ℝ × ℝ => k⁻¹ * p.2) :=
      (lipschitzWith_smul k⁻¹).comp LipschitzWith.prod_snd
    have h2 : LipschitzWith (‖k‖₊ * (K * 1)) (fun p : ℝ × ℝ => k * g p.1) :=
      (lipschitzWith_smul k).comp (hg.comp LipschitzWith.prod_fst)
    exact ⟨_, h1.prodMk h2⟩
  obtain ⟨K', hK'⟩ := hlip
  set a : ℝ := |k * v₀| + k * C * S with ha
  have ha0 : 0 ≤ a := by positivity
  have hb : ∀ p ∈ Metric.closedBall ((r₀, k * v₀) : ℝ × ℝ) a, ‖F p‖ ≤ a / S := by
    intro p hp
    rw [mem_closedBall_iff_norm, Prod.norm_def, max_le_iff] at hp
    have hp2 : |p.2 - k * v₀| ≤ a := hp.2
    rw [Prod.norm_def, max_le_iff]
    constructor
    · change |k⁻¹ * p.2| ≤ a / S
      rw [abs_mul, abs_of_pos (inv_pos.mpr hk0), le_div_iff₀ hS]
      have h1 : |p.2| ≤ 2 * a := by
        have h2 : |p.2| ≤ |p.2 - k * v₀| + |k * v₀| := by
          simpa using abs_add_le (p.2 - k * v₀) (k * v₀)
        have h3 : 0 ≤ k * C * S := by positivity
        linarith
      calc k⁻¹ * |p.2| * S = |p.2| / 2 := by rw [hk]; field_simp
        _ ≤ a := by linarith
    · change |k * g p.1| ≤ a / S
      rw [abs_mul, abs_of_pos hk0, le_div_iff₀ hS]
      have h1 : k * |g p.1| * S ≤ k * C * S := by
        have := hC p.1
        gcongr
      have := abs_nonneg (k * v₀)
      linarith
  have h0 : (0 : ℝ) ∈ Icc (-S) S := ⟨by linarith, hS.le⟩
  have hP : IsPicardLindelof (fun _ : ℝ => F) (⟨0, h0⟩ : Icc (-S) S) (r₀, k * v₀)
      ⟨a, ha0⟩ 0 ⟨a / S, by positivity⟩ K' := by
    refine IsPicardLindelof.of_time_independent hb hK'.lipschitzOnWith ?_
    change a / S * max (S - 0) (0 - -S) ≤ a - 0
    rw [sub_zero, zero_sub, neg_neg, max_self, sub_zero, div_mul_cancel₀ _ hS.ne']
  obtain ⟨α, hα0, hα⟩ := hP.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hα0 : α 0 = (r₀, k * v₀) := hα0
  refine ⟨fun l => (α l).1, fun l => k⁻¹ * (α l).2, by simp [hα0], by simp [hα0, hk0.ne'],
    fun l h1 h2 => ?_⟩
  have hd : HasDerivAt α (F (α l)) l := (hα l ⟨h1.le, h2.le⟩).hasDerivAt (Icc_mem_nhds h1 h2)
  have hd1 : HasDerivAt (fun x => (α x).1) (k⁻¹ * (α l).2) l := by
    simpa using hd.hasFDerivAt.fst.hasDerivAt
  have hd2 : HasDerivAt (fun x => (α x).2) (k * g (α l).1) l := by
    simpa using hd.hasFDerivAt.snd.hasDerivAt
  constructor
  · exact hd1
  · refine (hd2.const_mul k⁻¹).congr_deriv ?_
    change k⁻¹ * (k * g (α l).1) = _
    rw [← mul_assoc, inv_mul_cancel₀ hk0.ne', one_mul]

/-- The solution of the cut equation is a ray for as long as `r > ε`. -/
lemma rayTo_of_cut {M L E ε T : ℝ} {r v : ℝ → ℝ} (hε : 0 < ε) (hT : 0 < T)
    (hgt : ∀ l, 0 ≤ l → l < T → ε < r l)
    (hd : ∀ l, 0 ≤ l → l < T → HasDerivAt r (v l) l ∧ HasDerivAt v (cutForce M L ε (r l)) l)
    (hE : v 0 ^ 2 = E ^ 2 - VeffNull M L (r 0)) : RayTo M L E r v T where
  life := hT
  pos l h0 h1 := hε.trans (hgt l h0 h1)
  dr l h0 h1 := (hd l h0 h1).1
  dv l h0 h1 := by rw [← cutForce_eq (hgt l h0 h1).le]; exact (hd l h0 h1).2
  start := hE

/-- **Every start has a ray**: `r > 0` and `ṙ² = E² − V(r)` at the start are enough. -/
theorem exists_rayTo {M L E r₀ v₀ : ℝ} (hr : 0 < r₀) (hE : v₀ ^ 2 = E ^ 2 - VeffNull M L r₀) :
    ∃ r v T, RayTo M L E r v T ∧ r 0 = r₀ ∧ v 0 = v₀ := by
  obtain ⟨K, hK⟩ := cutForce_lipschitz M L (half_pos hr)
  obtain ⟨C, hC0, hC⟩ := cutForce_bound M L (half_pos hr)
  obtain ⟨r, v, h1, h2, hd⟩ := exists_second_order hK hC0 hC one_pos r₀ v₀
  have hc : ContinuousAt r 0 := (hd 0 (by norm_num) one_pos).1.continuousAt
  have hev : ∀ᶠ l in 𝓝 0, r₀ / 2 < r l := hc.eventually (lt_mem_nhds (by rw [h1]; linarith))
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨r, v, min δ 1, rayTo_of_cut (half_pos hr) (lt_min hδ one_pos) (fun l h0 hl => ?_)
    (fun l h0 hl => hd l (by linarith) (hl.trans_le (min_le_right _ _))) (by rw [h1, h2]; exact hE), h1, h2⟩
  exact hδ' (by rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]; exact hl.trans_le (min_le_left _ _))

namespace RayTo

variable {M L E T : ℝ} {r v : ℝ → ℝ}

lemma contR (h : RayTo M L E r v T) {b : ℝ} (hb : b < T) : ContinuousOn r (Icc 0 b) :=
  fun l hl => (h.dr l hl.1 (hl.2.trans_lt hb)).continuousAt.continuousWithinAt

lemma contV (h : RayTo M L E r v T) {b : ℝ} (hb : b < T) : ContinuousOn v (Icc 0 b) :=
  fun l hl => (h.dv l hl.1 (hl.2.trans_lt hb)).continuousAt.continuousWithinAt

/-- `ṙ² + V` is conserved. -/
theorem energy (h : RayTo M L E r v T) {l : ℝ} (hl : 0 ≤ l) (hT : l < T) :
    v l ^ 2 = E ^ 2 - VeffNull M L (r l) := by
  have hd : ∀ x, 0 ≤ x → x < T → HasDerivAt (fun x => v x ^ 2 + VeffNull M L (r x)) 0 x := by
    intro x hx hxT
    have h1 := (h.dv x hx hxT).fun_pow 2
    have h2 := (hasDerivAt_VeffNull (M := M) (L := L) (h.pos x hx hxT).ne').comp x (h.dr x hx hxT)
    exact (h1.add h2).congr_deriv (by push_cast; ring)
  have := constant_of_has_deriv_right_zero (a := 0) (b := l)
    (f := fun x => v x ^ 2 + VeffNull M L (r x))
    (fun x hx => (hd x hx.1 (hx.2.trans_lt hT)).continuousAt.continuousWithinAt)
    (fun x hx => (hd x hx.1 (hx.2.trans hT)).hasDerivWithinAt) l ⟨hl, le_rfl⟩
  have h0 := h.start
  linarith

/-- **Two rays with the same start agree** as long as both last. -/
theorem unique {T' : ℝ} {r' v' : ℝ → ℝ} (h : RayTo M L E r v T) (h' : RayTo M L E r' v' T')
    (hr : r' 0 = r 0) (hv : v' 0 = v 0) {l : ℝ} (hl : 0 ≤ l) (hT : l < T) (hT' : l < T') :
    r' l = r l ∧ v' l = v l := by
  -- on `[0, l]` both stay above some `ε > 0`, where the cut force is the true one
  have hne : (Icc 0 l).Nonempty := ⟨0, le_rfl, hl⟩
  obtain ⟨x, hx, hxm⟩ := isCompact_Icc.exists_isMinOn hne (h.contR hT)
  obtain ⟨y, hy, hym⟩ := isCompact_Icc.exists_isMinOn hne (h'.contR hT')
  set ε := min (r x) (r' y)
  have hε : 0 < ε := lt_min (h.pos x hx.1 (hx.2.trans_lt hT)) (h'.pos y hy.1 (hy.2.trans_lt hT'))
  obtain ⟨K, hK⟩ := cutForce_lipschitz M L hε
  set F : ℝ × ℝ → ℝ × ℝ := fun p => (p.2, cutForce M L ε p.1)
  have hF : LipschitzWith (max 1 (K * 1)) F := LipschitzWith.prod_snd.prodMk (hK.comp LipschitzWith.prod_fst)
  have key : EqOn (fun t => (r' t, v' t)) (fun t => (r t, v t)) (Icc 0 l) := by
    refine ODE_solution_unique (v := fun _ => F) (K := max 1 (K * 1)) (fun _ => hF)
      ((h'.contR hT').prodMk (h'.contV hT')) (fun t ht => ?_)
      ((h.contR hT).prodMk (h.contV hT)) (fun t ht => ?_) (by simp only [hr, hv])
    · have h1 : ε ≤ r' t := (min_le_right _ _).trans (hym ⟨ht.1, ht.2.le⟩)
      change HasDerivWithinAt _ (v' t, cutForce M L ε (r' t)) _ _
      rw [cutForce_eq h1]
      exact ((h'.dr t ht.1 (ht.2.trans hT')).prodMk (h'.dv t ht.1 (ht.2.trans hT'))).hasDerivWithinAt
    · have h1 : ε ≤ r t := (min_le_left _ _).trans (hxm ⟨ht.1, ht.2.le⟩)
      change HasDerivWithinAt _ (v t, cutForce M L ε (r t)) _ _
      rw [cutForce_eq h1]
      exact ((h.dr t ht.1 (ht.2.trans hT)).prodMk (h.dv t ht.1 (ht.2.trans hT))).hasDerivWithinAt
  have := key ⟨hl, le_rfl⟩
  exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

/-- **A ray whose life is bounded continues to a maximal one**: glue all the rays with its start. -/
theorem exists_maximal {B : ℝ} (h : RayTo M L E r v T)
    (hB : ∀ T' r' v', RayTo M L E r' v' T' → r' 0 = r 0 → v' 0 = v 0 → T' ≤ B) :
    ∃ r' v' T', MaximalRay M L E r' v' T' ∧ T ≤ T' ∧ ∀ l, l < T → r' l = r l ∧ v' l = v l := by
  set A : Set ℝ := {T' | ∃ r' v', RayTo M L E r' v' T' ∧ r' 0 = r 0 ∧ v' 0 = v 0}
  have hA : BddAbove A := ⟨B, fun T' ⟨r', v', h1, h2, h3⟩ => hB T' r' v' h1 h2 h3⟩
  have hTA : T ∈ A := ⟨r, v, h, rfl, rfl⟩
  have hex : ∀ l, ∃ p : ℝ × ℝ, (l < 0 → p = (r l, v l)) ∧ ∀ T' r' v', RayTo M L E r' v' T' →
      r' 0 = r 0 → v' 0 = v 0 → 0 ≤ l → l < T' → p = (r' l, v' l) := by
    intro l
    by_cases hl : l < 0
    · exact ⟨(r l, v l), fun _ => rfl, fun _ _ _ _ _ _ h0 => absurd hl h0.not_gt⟩
    by_cases hx : ∃ T' r' v', RayTo M L E r' v' T' ∧ r' 0 = r 0 ∧ v' 0 = v 0 ∧ l < T'
    · obtain ⟨T₁, r₁, v₁, h1, h2, h3, h4⟩ := hx
      refine ⟨(r₁ l, v₁ l), fun h0 => absurd h0 hl, fun T' r' v' h5 h6 h7 h0 h8 => ?_⟩
      have := h5.unique h1 (h2.trans h6.symm) (h3.trans h7.symm) h0 h8 h4
      rw [this.1, this.2]
    · exact ⟨0, fun h0 => absurd h0 hl, fun T' r' v' h5 h6 h7 _ h8 => absurd ⟨T', r', v', h5, h6, h7, h8⟩ hx⟩
  choose p hp0 hp using hex
  have hpr : ∀ l, l < T → p l = (r l, v l) := fun l hl => by
    rcases lt_or_ge l 0 with h0 | h0
    · exact hp0 l h0
    · exact hp l T r v h rfl rfl h0 hl
  -- near every `l` of the life, the glued curve is one of the rays
  have hloc : ∀ l, 0 ≤ l → l < sSup A → ∃ r' v' T', RayTo M L E r' v' T' ∧ l < T' ∧
      ∀ᶠ x in 𝓝 l, p x = (r' x, v' x) := by
    intro l hl hlT
    rcases hl.eq_or_lt with rfl | hl
    · exact ⟨r, v, T, h, h.life, by
        filter_upwards [Iio_mem_nhds h.life] with x hx using hpr x hx⟩
    · obtain ⟨T', ⟨r', v', h1, h2, h3⟩, h4⟩ := exists_lt_of_lt_csSup ⟨T, hTA⟩ hlT
      exact ⟨r', v', T', h1, h4, by
        filter_upwards [Ioo_mem_nhds hl h4] with x hx using hp x T' r' v' h1 h2 h3 hx.1.le hx.2⟩
  have hT0 : T ≤ sSup A := le_csSup hA hTA
  have hp00 : p 0 = (r 0, v 0) := hpr 0 h.life
  refine ⟨fun l => (p l).1, fun l => (p l).2, sSup A, ⟨⟨h.life.trans_le hT0, ?_, ?_, ?_, ?_⟩, ?_⟩, hT0,
    fun l hl => by simp only [hpr l hl, and_self]⟩
  · intro l h0 hl
    obtain ⟨r', v', T', h1, h2, h3⟩ := hloc l h0 hl
    simp only [h3.self_of_nhds]
    exact h1.pos l h0 h2
  · intro l h0 hl
    obtain ⟨r', v', T', h1, h2, h3⟩ := hloc l h0 hl
    simp only [h3.self_of_nhds]
    exact (h1.dr l h0 h2).congr_of_eventuallyEq (h3.mono fun x hx => by simp only [hx])
  · intro l h0 hl
    obtain ⟨r', v', T', h1, h2, h3⟩ := hloc l h0 hl
    simp only [h3.self_of_nhds]
    exact (h1.dv l h0 h2).congr_of_eventuallyEq (h3.mono fun x hx => by simp only [hx])
  · simp only [hp00]; exact h.start
  · intro T' r' v' h1 h2 h3
    simp only [hp00] at h2 h3
    exact le_csSup hA ⟨r', v', h1, h2, h3⟩

end RayTo

/-- If the rays from a start last at most `B`, one of them passes any given radius below the start: a solution
of the cut equation that stayed above `ε` would be a ray that lasts too long. -/
lemma exists_ray_through {M L E r₀ v₀ B ρ : ℝ} (hE : v₀ ^ 2 = E ^ 2 - VeffNull M L r₀)
    (hB : ∀ T r v, RayTo M L E r v T → r 0 = r₀ → v 0 = v₀ → T ≤ B) (hρ : 0 < ρ) (hρr : ρ < r₀) :
    ∃ r v T, RayTo M L E r v T ∧ r 0 = r₀ ∧ v 0 = v₀ ∧ ∃ l, 0 ≤ l ∧ l < T ∧ r l = ρ := by
  have hε := half_pos hρ
  obtain ⟨K, hK⟩ := cutForce_lipschitz M L hε
  obtain ⟨C, hC0, hC⟩ := cutForce_bound M L hε
  have hS : 0 < max B 0 + 1 := by positivity
  obtain ⟨r, v, h1, h2, hd⟩ := exists_second_order hK hC0 hC hS r₀ v₀
  have hE' : v 0 ^ 2 = E ^ 2 - VeffNull M L (r 0) := by rw [h1, h2]; exact hE
  have hlow : ∃ l, 0 ≤ l ∧ l < max B 0 + 1 ∧ r l ≤ ρ / 2 := by
    by_contra hc
    push Not at hc
    have h3 := hB _ r v (rayTo_of_cut hε hS hc (fun l h0 hl => hd l (by linarith) hl) hE') h1 h2
    linarith [le_max_left B 0]
  obtain ⟨b, hb0, hbS, hb⟩ := hlow
  have hcont : ContinuousOn r (Icc 0 b) := fun l hl =>
    (hd l (by linarith [hl.1]) (hl.2.trans_lt hbS)).1.continuousAt.continuousWithinAt
  -- the first time at `ρ/2`
  have hcomp : IsCompact (Icc 0 b ∩ r ⁻¹' Iic (ρ / 2)) :=
    isCompact_Icc.of_isClosed_subset (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
      inter_subset_left
  obtain ⟨T, ⟨hTb, hTr⟩, hmin⟩ := hcomp.exists_isLeast ⟨b, ⟨hb0, le_rfl⟩, hb⟩
  have hTr : r T ≤ ρ / 2 := hTr
  have hT0 : 0 < T := by
    refine hTb.1.lt_of_ne fun h0 => ?_
    rw [← h0, h1] at hTr; linarith
  have hgt : ∀ l, 0 ≤ l → l < T → ρ / 2 < r l := by
    intro l h0 hl
    by_contra hc
    push Not at hc
    exact absurd (hmin ⟨⟨h0, hl.le.trans hTb.2⟩, hc⟩) hl.not_ge
  refine ⟨r, v, T, rayTo_of_cut hε hT0 hgt
    (fun l h0 hl => hd l (by linarith) (hl.trans (hTb.2.trans_lt hbS))) hE', h1, h2, ?_⟩
  obtain ⟨l, hl, hlρ⟩ := intermediate_value_Icc' hT0.le (hcont.mono (Icc_subset_Icc_right hTb.2))
    (⟨by linarith, by rw [h1]; exact hρr.le⟩ : ρ ∈ Icc (r T) (r 0))
  refine ⟨l, hl.1, hl.2.lt_of_ne fun h0 => ?_, hlρ⟩
  rw [h0] at hlρ; linarith

namespace MaximalRay

variable {M L E T : ℝ} {r v : ℝ → ℝ}

/-- **A maximal ray that lasts a finite time passes every radius between its start and `r = 0`.** -/
theorem reaches (h : MaximalRay M L E r v T) {ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ ≤ r 0) :
    ∃ l, 0 ≤ l ∧ l < T ∧ r l = ρ := by
  rcases hρr.eq_or_lt with h0 | h0
  · exact ⟨0, le_rfl, h.life, h0.symm⟩
  obtain ⟨r', v', T', h1, h2, h3, l, hl, hlT, hlρ⟩ := exists_ray_through h.start h.longest hρ h0
  have hT : l < T := hlT.trans_le (h.longest T' r' v' h1 h2 h3)
  exact ⟨l, hl, hT, by rw [← (h.toRayTo.unique h1 h2 h3 hl hT hlT).1, hlρ]⟩

/-- A maximal ray that lasts a finite time gets to the horizon `r = 2M`, or starts inside it. -/
theorem crosses (h : MaximalRay M L E r v T) (hM : 0 < M) : ∃ l, 0 ≤ l ∧ l < T ∧ r l ≤ 2 * M := by
  rcases le_total (2 * M) (r 0) with h0 | h0
  · obtain ⟨l, h1, h2, h3⟩ := h.reaches (by positivity) h0
    exact ⟨l, h1, h2, h3.le⟩
  · exact ⟨0, le_rfl, h.life, h0⟩

/-- A maximal ray that has stopped rising tends to `r = 0` at the end of its life. -/
theorem tendsto_zero (h : MaximalRay M L E r v T) {x : ℝ} (hx : 0 ≤ x) (hxT : x < T)
    (hv : ∀ l, x ≤ l → l < T → v l ≤ 0) : Tendsto r (𝓝[<] T) (𝓝 0) := by
  obtain ⟨y, hy, hym⟩ := isCompact_Icc.exists_isMinOn ⟨0, le_rfl, hx⟩ (h.contR hxT)
  have hy0 := h.pos y hy.1 (hy.2.trans_lt hxT)
  have hle : ∀ l ∈ Icc 0 x, r y ≤ r l := fun l hl => hym hl
  rw [Metric.tendsto_nhds]
  intro η hη
  set ρ := min η (r y) / 2
  have hm : 0 < min η (r y) := lt_min hη hy0
  have hρ : 0 < ρ := half_pos hm
  have hρ1 : ρ < η := (half_lt_self hm).trans_le (min_le_left _ _)
  have hρ2 : ρ < r y := (half_lt_self hm).trans_le (min_le_right _ _)
  obtain ⟨a, ha, haT, har⟩ := h.reaches hρ (hρ2.le.trans (hle 0 ⟨le_rfl, hx⟩))
  have hxa : x < a := by
    by_contra hc
    push Not at hc
    have := hle a ⟨ha, hc⟩; linarith
  filter_upwards [Ioo_mem_nhdsLT haT] with l hl
  have h1 := growth_on (f := fun x => -r x) (f' := fun x => -v x) (c := 0) hl.1.le
    (fun z hz => (h.dr z (ha.trans hz.1) (hz.2.trans_lt hl.2)).neg)
    (fun z hz => by linarith [hv z (hxa.le.trans hz.1) (hz.2.trans_lt hl.2)])
  have h2 := h.pos l (ha.trans hl.1.le) hl.2
  rw [Real.dist_eq, sub_zero, abs_of_pos h2]
  linarith

end MaximalRay

end PhysLibRelativity.GR.RayFate
