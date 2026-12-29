/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.IntermediateValue

/-!
# Retarded time for a bounded source

In units with `c = 1`, a signal emitted at time `t` arrives at the fixed receiver `p` at
`t + dist (x t) p`. In a real normed space the distance is `‖x t - p‖`. Only the metric
is needed. Strictly timelike separation of every pair of source events implies continuity
and uniqueness. Confinement to a ball ensures existence for every reception time.
-/

@[expose] public section

namespace PhysLibRelativity.SR.RetardedTime

variable {E : Type*} [MetricSpace E] {x : ℝ → E} {c : E} {R : ℝ}

/-- Every displacement takes strictly longer than light would take to cover it. -/
def Subluminal (x : ℝ → E) : Prop :=
  ∀ s t : ℝ, s < t → dist (x s) (x t) < t - s

/-- No differentiability or uniform speed bound strictly below one is required. -/
theorem Subluminal.continuous (hx : Subluminal x) : Continuous x := by
  suffices LipschitzWith 1 x from this.continuous
  rw [lipschitzWith_iff_dist_le_mul]
  intro s t
  rw [NNReal.coe_one, one_mul, Real.dist_eq]
  rcases lt_trichotomy s t with h | rfl | h
  · rw [abs_of_neg (sub_neg.mpr h), neg_sub]
    exact (hx s t h).le
  · simp
  · rw [abs_of_pos (sub_pos.mpr h), dist_comm]
    exact (hx t s h).le

/-- A fixed receiver sees emissions in their original order. -/
theorem arrival_strictMono (hx : Subluminal x) (p : E) :
    StrictMono (fun t => t + dist (x t) p) := by
  intro s t h
  change s + dist (x s) p < t + dist (x t) p
  linarith [hx s t h, dist_triangle (x s) (x t) p]

variable (hx : Subluminal x) (hb : ∀ t, dist (x t) c ≤ R)

include hx hb in
/-- Every reception time has a unique emission time for a bounded subluminal source. -/
theorem existsUnique (p : E) (T : ℝ) :
    ∃! t : ℝ, t + dist (x t) p = T := by
  let a := T - dist c p - R
  have hR : 0 ≤ R := dist_nonneg.trans (hb T)
  have ha : a ≤ T := by unfold a; linarith [dist_nonneg (x := c) (y := p)]
  have hlo : a + dist (x a) p ≤ T := by
    linarith [show a = T - dist c p - R from rfl, hb a, dist_triangle (x a) c p]
  have hhi : T ≤ T + dist (x T) p := le_add_of_nonneg_right dist_nonneg
  have hc : Continuous (fun t => t + dist (x t) p) :=
    continuous_id.add (hx.continuous.dist continuous_const)
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc ha hc.continuousOn ⟨hlo, hhi⟩
  exact ⟨t, ht, fun s hs => (arrival_strictMono hx p).injective (hs.trans ht.symm)⟩

/-- The retarded time at receiver `p` for reception time `T`. -/
noncomputable def emission (p : E) (T : ℝ) : ℝ :=
  (existsUnique hx hb p T).exists.choose

/-- Emission time plus the light travel time equals the reception time. -/
theorem emission_spec (p : E) (T : ℝ) :
    emission hx hb p T + dist (x (emission hx hb p T)) p = T :=
  (existsUnique hx hb p T).exists.choose_spec

/-- Replacing the source by the centre of its enclosing ball changes the retarded time
by at most the radius. A stationary source on the boundary can attain equality. -/
theorem emission_bound (p : E) (T : ℝ) :
    |emission hx hb p T - (T - dist c p)| ≤ R := by
  obtain ⟨hl, hu⟩ := abs_le.mp ((abs_dist_sub_le _ c p).trans (hb (emission hx hb p T)))
  rw [abs_le]
  constructor <;> linarith [emission_spec hx hb p T]

/-- Shifting reception by one source period shifts emission by the same amount. -/
theorem emission_add_period {P : ℝ} (hP : Function.Periodic x P) (p : E) (T : ℝ) :
    emission hx hb p (T + P) = emission hx hb p T + P := by
  apply (arrival_strictMono hx p).injective
  dsimp only
  rw [emission_spec, hP]
  linarith [emission_spec hx hb p T]

/-- The light travel time inherits every period of the source. -/
theorem delay_periodic {P : ℝ} (hP : Function.Periodic x P) (p : E) :
    Function.Periodic (fun T => T - emission hx hb p T) P := by
  intro T
  dsimp only
  rw [emission_add_period hx hb hP, add_sub_add_right_eq_sub]

/-- Sharpness on the real line with both centre and receiver at the origin. -/
theorem emission_bound_sharp (r T : ℝ) (hr : 0 ≤ r) :
    ∃ (y : ℝ → ℝ) (hy : Subluminal y) (hb' : ∀ t, dist (y t) 0 ≤ r),
      |emission hy hb' 0 T - (T - dist (0 : ℝ) 0)| = r := by
  have hy : Subluminal (fun _ => r) := by
    intro s t h
    simpa using sub_pos.mpr h
  have hb' : ∀ _ : ℝ, dist r 0 ≤ r := by simp [Real.dist_eq, abs_of_nonneg hr]
  refine ⟨fun _ => r, hy, hb', ?_⟩
  have h := emission_spec hy hb' 0 T
  simp only [Real.dist_eq, sub_zero, abs_of_nonneg hr] at h
  rw [dist_self, sub_zero, show emission hy hb' 0 T - T = -r by linarith, abs_neg,
    abs_of_nonneg hr]

end PhysLibRelativity.SR.RetardedTime
