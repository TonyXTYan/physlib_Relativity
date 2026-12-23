/-
Copyright (c) 2026 Tony Yan. All rights reserved.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Tactic.FinCases

/-!
# Order and conservation claims of the integrators

* GRKit integrates geodesics with Dormand–Prince 5(4) (`grkit-metric/src/ode.rs`). The method is a
  table of fractions, and "fifth order" is a finite list of polynomial identities on that table: the
  17 rooted-tree conditions of Butcher's theory. `dormandPrince_order5` checks them for `B5`,
  `dormandPrince_order4` the 8 up to fourth order for `B4`, and `dormandPrince_B4_not_order5` that the two really differ
  in order, so their difference estimates the error of the lower one. `dormandPrince_fsal` : the last
  stage may be reused as the next first stage.
* SRKit's gravity patch steps bodies with kick–drift–kick and Yoshida's composition of it
  (`srkit-gravity/src/nbody.rs`). `yoshida_order4` : the weights cancel the `h³` error of a
  symmetric second-order step, and are the only real ones that do. `kick_angularMomentum`,
  `drift_angularMomentum` : any step made of kicks along the lines between pairs and of drifts keeps
  the total angular momentum exactly.

What is *not* proved here: Butcher's theorem itself (that these conditions give a local error
`O(h⁶)`; Hairer, Nørsett and Wanner, *Solving ODEs I*, §II.2), the composition theorem behind Yoshida's
weights (Hairer, Lubich and Wanner, *Geometric Numerical Integration*, Thm II.4.1), and anything about
the adaptive step control. The fractions are exact here; the code rounds each to `f64`.
-/

namespace PhysLibRelativity.Kits.Integrators

open Matrix

/-! ### Dormand–Prince 5(4) -/

/-- `A`, copied from `ode.rs` (with the unused seventh column). -/
def dpA : Matrix (Fin 7) (Fin 7) ℚ :=
  !![0, 0, 0, 0, 0, 0, 0;
     1/5, 0, 0, 0, 0, 0, 0;
     3/40, 9/40, 0, 0, 0, 0, 0;
     44/45, -56/15, 32/9, 0, 0, 0, 0;
     19372/6561, -25360/2187, 64448/6561, -212/729, 0, 0, 0;
     9017/3168, -355/33, 46732/5247, 49/176, -5103/18656, 0, 0;
     35/384, 0, 500/1113, 125/192, -2187/6784, 11/84, 0]

/-- `C`. -/
def dpC : Fin 7 → ℚ := ![0, 1/5, 3/10, 4/5, 8/9, 1, 1]

/-- `B5`. -/
def dpB5 : Fin 7 → ℚ := ![35/384, 0, 500/1113, 125/192, -2187/6784, 11/84, 0]

/-- `B4`. -/
def dpB4 : Fin 7 → ℚ :=
  ![5179/57600, 0, 7571/16695, 393/640, -92097/339200, 187/2100, 1/40]

/-- The conditions up to order 4 on weights `b`, matrix `A` and nodes `c`: one for each rooted tree with
at most four vertices. -/
def Order4 (A : Matrix (Fin 7) (Fin 7) ℚ) (b c : Fin 7 → ℚ) : Prop :=
  b ⬝ᵥ 1 = 1 ∧
  b ⬝ᵥ c = 1/2 ∧
  b ⬝ᵥ (c * c) = 1/3 ∧ b ⬝ᵥ A *ᵥ c = 1/6 ∧
  b ⬝ᵥ (c * c * c) = 1/4 ∧ b ⬝ᵥ (c * A *ᵥ c) = 1/8 ∧ b ⬝ᵥ A *ᵥ (c * c) = 1/12 ∧
    b ⬝ᵥ A *ᵥ A *ᵥ c = 1/24

/-- The nine conditions of order 5. -/
def Order5 (A : Matrix (Fin 7) (Fin 7) ℚ) (b c : Fin 7 → ℚ) : Prop :=
  b ⬝ᵥ (c * c * c * c) = 1/5 ∧
  b ⬝ᵥ (c * c * A *ᵥ c) = 1/10 ∧
  b ⬝ᵥ (c * A *ᵥ (c * c)) = 1/15 ∧
  b ⬝ᵥ (c * A *ᵥ A *ᵥ c) = 1/30 ∧
  b ⬝ᵥ (A *ᵥ c * A *ᵥ c) = 1/20 ∧
  b ⬝ᵥ A *ᵥ (c * c * c) = 1/20 ∧
  b ⬝ᵥ A *ᵥ (c * A *ᵥ c) = 1/40 ∧
  b ⬝ᵥ A *ᵥ A *ᵥ (c * c) = 1/60 ∧
  b ⬝ᵥ A *ᵥ A *ᵥ A *ᵥ c = 1/120

instance (A b c) : Decidable (Order4 A b c) := by unfold Order4; infer_instance
instance (A b c) : Decidable (Order5 A b c) := by unfold Order5; infer_instance

/-- Each stage's node is the sum of its row, as the autonomous form of the conditions needs. -/
theorem dormandPrince_rowSum : dpA *ᵥ 1 = dpC := by decide +kernel

/-- Each stage uses only earlier ones: the method is explicit. -/
theorem dormandPrince_explicit : ∀ i j : Fin 7, i ≤ j → dpA i j = 0 := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)

/-- The propagated solution satisfies all 17 conditions up to order 5. -/
theorem dormandPrince_order5 : Order4 dpA dpB5 dpC ∧ Order5 dpA dpB5 dpC := by decide +kernel

/-- The embedded solution satisfies the 8 conditions up to order 4 … -/
theorem dormandPrince_order4 : Order4 dpA dpB4 dpC := by decide +kernel

/-- … and fails at order 5, so the difference of the two is a genuine fifth-order-in-`h` estimate. -/
theorem dormandPrince_B4_not_order5 : dpB4 ⬝ᵥ (dpC * dpC * dpC * dpC) ≠ 1/5 := by decide +kernel

/-- First same as last: the last row of `A` is `B5`, so the last stage is `f` at the new point. -/
theorem dormandPrince_fsal : dpA 6 = dpB5 := by decide +kernel

/-! ### Yoshida's weights -/

/-- `w₁ = 1/(2 - 2^{1/3})`. -/
noncomputable def yoshidaOuter : ℝ := 1 / (2 - (2 : ℝ) ^ (1 / 3 : ℝ))

/-- `w₀ = -2^{1/3} w₁`. -/
noncomputable def yoshidaInner : ℝ := -(2 : ℝ) ^ (1 / 3 : ℝ) * yoshidaOuter

lemma cbrt_two_cubed : ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num

lemma two_sub_cbrt_ne : 2 - (2 : ℝ) ^ (1 / 3 : ℝ) ≠ 0 := fun h => by
  have h1 := cbrt_two_cubed
  rw [show (2 : ℝ) ^ (1 / 3 : ℝ) = 2 by linarith] at h1
  norm_num at h1

/-- Three symmetric steps of sizes `w₁h, w₀h, w₁h` advance by `h` and cancel the `h³` term exactly for
these weights: `2w₁ + w₀ = 1` and `2w₁³ + w₀³ = 0`, with no other real solution. -/
theorem yoshida_order4 (w₁ w₀ : ℝ) :
    (2 * w₁ + w₀ = 1 ∧ 2 * w₁ ^ 3 + w₀ ^ 3 = 0) ↔ w₁ = yoshidaOuter ∧ w₀ = yoshidaInner := by
  have h3 := cbrt_two_cubed
  have hne := two_sub_cbrt_ne
  unfold yoshidaInner yoshidaOuter
  set r := (2 : ℝ) ^ (1 / 3 : ℝ)
  constructor
  · rintro ⟨h1, h2⟩
    have hcube : w₀ ^ 3 = (-(r * w₁)) ^ 3 := by linear_combination h2 + w₁ ^ 3 * h3
    have hw : w₀ = -(r * w₁) := (Odd.strictMono_pow (by decide : Odd 3)).injective hcube
    have hw1 : w₁ = 1 / (2 - r) := by
      rw [eq_div_iff hne]; rw [hw] at h1; linarith
    exact ⟨hw1, by rw [hw, ← hw1]; ring⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨by field_simp; ring, ?_⟩
    linear_combination -(1 / (2 - r)) ^ 3 * h3

/-! ### Angular momentum under kicks and drifts -/

section AngularMomentum

variable {ι : Type*} [Fintype ι]

/-- Total angular momentum `Σ m x × v`. -/
def angularMomentum (m : ι → ℝ) (x v : ι → Fin 3 → ℝ) : Fin 3 → ℝ := ∑ i, m i • (x i ⨯₃ v i)

/-- A drift by `h` changes nothing: `v × v = 0`. -/
theorem drift_angularMomentum (m : ι → ℝ) (x v : ι → Fin 3 → ℝ) (h : ℝ) :
    angularMomentum m (fun i => x i + h • v i) v = angularMomentum m x v := by
  unfold angularMomentum
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, cross_self, smul_zero, add_zero]

/-- A kick by accelerations `aᵢ = Σⱼ mⱼ s(i,j) (xⱼ - xᵢ)` with a symmetric strength `s` (Newtonian gravity,
softened or not) changes nothing: the torques of each pair cancel. The step may be any size. -/
theorem kick_angularMomentum (m : ι → ℝ) (x v : ι → Fin 3 → ℝ) (s : ι → ι → ℝ)
    (hs : ∀ i j, s i j = s j i) (h : ℝ) :
    angularMomentum m x (fun i => v i + h • ∑ j, (m j * s i j) • (x j - x i)) =
      angularMomentum m x v := by
  have torque : ∑ i, ∑ j, (m i * (m j * s i j)) • (x i ⨯₃ x j) = 0 := by
    have hswap : ∑ i, ∑ j, (m i * (m j * s i j)) • (x i ⨯₃ x j) =
        -∑ i, ∑ j, (m i * (m j * s i j)) • (x i ⨯₃ x j) := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← cross_anticomm, smul_neg, hs j i]
      congr 2; ring
    exact self_eq_neg.mp hswap
  unfold angularMomentum
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  have : ∀ i, m i • (x i ⨯₃ (v i + h • ∑ j, (m j * s i j) • (x j - x i))) - m i • (x i ⨯₃ v i) =
      h • ∑ j, (m i * (m j * s i j)) • (x i ⨯₃ x j) := fun i => by
    rw [map_add, map_smul, map_sum, smul_add, add_sub_cancel_left, smul_comm, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, map_sub, cross_self, sub_zero, smul_smul]
  rw [Finset.sum_congr rfl fun i _ => this i, ← Finset.smul_sum, torque, smul_zero]

end AngularMomentum

end PhysLibRelativity.Kits.Integrators
