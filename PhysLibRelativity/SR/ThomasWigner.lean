/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhysLibRelativity.SR.Kinematics

/-!
# Non-collinear boosts: the Thomas–Wigner effect

Two boosts along different axes `i ≠ j` (Physlib's `boost`, `c = 1`), with nonzero speeds.

## Results

* `boost_mul_boost_apply_ij`, `boost_mul_boost_apply_ji` : the two off-diagonal spatial
  entries of `B_i(β₁) B_j(β₂)` are `γ₁γ₂β₁β₂` and `0`.
* `boost_mul_boost_not_symm` : the product is not a symmetric matrix. Physlib's
  `boost_transpose_matrix_eq_self` says every axis boost is symmetric, so
  `boost_mul_boost_ne_boost` : the product is not a boost along any axis.
* `boost_mul_boost_ne_comm` : non-collinear boosts do not commute.
* `inv_boost_mul_boost_smul_time` : the frame reached by `B_i(β₁) B_j(β₂)` moves, relative to
  the original frame, with four-velocity `γ₁γ₂ (1, β₁/γ₂ eᵢ + β₂ eⱼ)`.
* `composite_velocity_speed_eq`, `composite_velocity_ne` : the two orders give the same speed
  but different directions (`(β₁/γ₂, β₂)` versus `(β₁, β₂/γ₁)`). The angle between them is the
  Wigner rotation; its explicit value and the decomposition of the product into a boost times a
  rotation are not proved here.
-/

namespace PhysLibRelativity.SR

open Lorentz LorentzGroup Real

/-- Matrix entries of a Lorentz transformation as components of its action on basis vectors. -/
lemma entry_eq_smul_basis {d : ℕ} (Λ : LorentzGroup d) (μ ν : Fin 1 ⊕ Fin d) :
    Λ.1 μ ν = (Λ • Vector.basis ν) μ := by
  simp [Vector.smul_eq_sum, Vector.basis_apply]

variable {d : ℕ} {i j : Fin d} {β₁ β₂ : ℝ}

lemma boost_mul_boost_apply_ij (hij : i ≠ j) (h₁ : |β₁| < 1) (h₂ : |β₂| < 1) :
    (boost i β₁ h₁ * boost j β₂ h₂).1 (Sum.inr i) (Sum.inr j) = γ β₁ * γ β₂ * β₁ * β₂ := by
  rw [entry_eq_smul_basis, mul_smul, Vector.boost_inr_self_eq,
    Vector.boost_inr_other_eq j i hij, Vector.boost_time_eq]
  simp [Vector.basis_apply, Ne.symm hij]
  ring

lemma boost_mul_boost_apply_ji (hij : i ≠ j) (h₁ : |β₁| < 1) (h₂ : |β₂| < 1) :
    (boost i β₁ h₁ * boost j β₂ h₂).1 (Sum.inr j) (Sum.inr i) = 0 := by
  rw [entry_eq_smul_basis, mul_smul, Vector.boost_inr_other_eq i j (Ne.symm hij),
    Vector.boost_inr_self_eq]
  simp [Vector.basis_apply, hij]

lemma γ_ne_zero (h : |β₁| < 1) : γ β₁ ≠ 0 := (γ_pos h).ne'

/-- The product of two non-collinear boosts is not symmetric. -/
theorem boost_mul_boost_not_symm (hij : i ≠ j) (h₁ : |β₁| < 1) (h₂ : |β₂| < 1)
    (hβ₁ : β₁ ≠ 0) (hβ₂ : β₂ ≠ 0) :
    Matrix.transpose (boost i β₁ h₁ * boost j β₂ h₂).1 ≠ (boost i β₁ h₁ * boost j β₂ h₂).1 := by
  intro h
  have := congrFun (congrFun h (Sum.inr i)) (Sum.inr j)
  rw [Matrix.transpose_apply, boost_mul_boost_apply_ij hij, boost_mul_boost_apply_ji hij] at this
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (γ_ne_zero h₁) (γ_ne_zero h₂)) hβ₁) hβ₂) this.symm

/-- The product of two non-collinear boosts is not a boost along any axis. -/
theorem boost_mul_boost_ne_boost (hij : i ≠ j) (h₁ : |β₁| < 1) (h₂ : |β₂| < 1)
    (hβ₁ : β₁ ≠ 0) (hβ₂ : β₂ ≠ 0) (k : Fin d) (β : ℝ) (hβ : |β| < 1) :
    boost i β₁ h₁ * boost j β₂ h₂ ≠ boost k β hβ := by
  intro h
  apply boost_mul_boost_not_symm hij h₁ h₂ hβ₁ hβ₂
  rw [h, boost_transpose_matrix_eq_self]

/-- Non-collinear boosts do not commute. -/
theorem boost_mul_boost_ne_comm (hij : i ≠ j) (h₁ : |β₁| < 1) (h₂ : |β₂| < 1)
    (hβ₁ : β₁ ≠ 0) (hβ₂ : β₂ ≠ 0) :
    boost i β₁ h₁ * boost j β₂ h₂ ≠ boost j β₂ h₂ * boost i β₁ h₁ := by
  intro h
  have e := congrArg (fun Λ : LorentzGroup d => Λ.1 (Sum.inr i) (Sum.inr j)) h
  rw [boost_mul_boost_apply_ij hij, boost_mul_boost_apply_ji (Ne.symm hij)] at e
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (γ_ne_zero h₁) (γ_ne_zero h₂)) hβ₁) hβ₂) e

/-- The four-velocity of the doubly boosted frame relative to the original frame, from
`(B_i(β₁) B_j(β₂))⁻¹ e₀ = B_j(−β₂) B_i(−β₁) e₀`. -/
theorem inv_boost_mul_boost_smul_time (hij : i ≠ j) (h₁ : |β₁| < 1) (h₂ : |β₂| < 1) :
    let u := (boost i β₁ h₁ * boost j β₂ h₂)⁻¹ • Vector.basis (Sum.inl 0)
    u (Sum.inl 0) = γ β₁ * γ β₂ ∧ u (Sum.inr i) = γ β₁ * β₁ ∧
      u (Sum.inr j) = γ β₁ * γ β₂ * β₂ := by
  intro u
  have hu : u = boost j (-β₂) (by simpa using h₂) • (boost i (-β₁) (by simpa using h₁) •
      Vector.basis (Sum.inl 0)) := by
    simp only [u, mul_inv_rev, boost_inverse, mul_smul]
  refine ⟨?_, ?_, ?_⟩
  · rw [hu, Vector.boost_time_eq, Vector.boost_inr_other_eq i j (Ne.symm hij),
      Vector.boost_time_eq, γ_neg, γ_neg]
    simp [Vector.basis_apply]
    ring
  · rw [hu, Vector.boost_inr_other_eq j i hij, Vector.boost_inr_self_eq, γ_neg]
    simp [Vector.basis_apply]
  · rw [hu, Vector.boost_inr_self_eq, Vector.boost_inr_other_eq i j (Ne.symm hij),
      Vector.boost_time_eq, γ_neg, γ_neg]
    simp [Vector.basis_apply]
    ring

lemma inv_γ_sq (h : |β₁| < 1) : 1 / γ β₁ ^ 2 = 1 - β₁ ^ 2 := by
  rw [γ_sq β₁ h]; field_simp

/-- Both orders of composition give the same speed: `(β₁/γ₂)² + β₂² = β₁² + (β₂/γ₁)²`. -/
theorem composite_velocity_speed_eq (h₁ : |β₁| < 1) (h₂ : |β₂| < 1) :
    (β₁ / γ β₂) ^ 2 + β₂ ^ 2 = β₁ ^ 2 + (β₂ / γ β₁) ^ 2 := by
  have e₁ := inv_γ_sq h₁
  have e₂ := inv_γ_sq h₂
  rw [div_pow, div_pow, div_eq_mul_one_div (β₁ ^ 2), div_eq_mul_one_div (β₂ ^ 2), e₁, e₂]
  ring

/-- … but different directions: the component along `i` is `β₁/γ₂` in one order and `β₁` in the
other, and these differ whenever both speeds are nonzero. -/
theorem composite_velocity_ne (h₂ : |β₂| < 1) (hβ₁ : β₁ ≠ 0) (hβ₂ : β₂ ≠ 0) :
    β₁ / γ β₂ ≠ β₁ := by
  intro h
  have hγ := γ_ne_zero h₂
  have h1 : γ β₂ = 1 := by
    rw [div_eq_iff hγ] at h
    exact (mul_left_cancel₀ hβ₁ (by linarith : β₁ * γ β₂ = β₁ * 1))
  have hsq := inv_γ_sq h₂
  rw [h1] at hsq
  have : β₂ ^ 2 = 0 := by linarith
  exact hβ₂ (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this)

end PhysLibRelativity.SR
