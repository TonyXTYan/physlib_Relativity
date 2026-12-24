/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Physlib.Relativity.LorentzGroup.Boosts.Apply

/-!
# Special-relativistic kinematics from Physlib's axis boosts

Builds on `LorentzGroup.boost i β hβ` from Physlib (units `c = 1`, signature `(+,−,…,−)`,
`(boost i β • p)⁰ = γ(p⁰ − β pⁱ)`, `(boost i β • p)ⁱ = γ(pⁱ − β p⁰)`).

## Results

* `addVel`, `abs_addVel_lt_one`, `γ_addVel` : relativistic velocity addition
  `β₁ ⊕ β₂ = (β₁ + β₂)/(1 + β₁β₂)` stays below `c`, and `γ(β₁ ⊕ β₂) = γ₁γ₂(1 + β₁β₂)`.
* `boost_smul_boost_smul`, `boost_mul_boost` : two collinear boosts compose to one boost with the
  added velocity (as an action on Lorentz vectors and as an identity in the Lorentz group).
* `tanh_add'`, `boost_tanh_mul_boost_tanh` : rapidities add.
* `time_dilation` : an event on the worldline `x = βt` of a clock moving at `β` has rest-frame
  time `t/γ` and rest-frame position `0`.
* `length_contraction` : for events simultaneous in the lab frame, the rest-frame separation is
  `γ` times the lab separation (a rod of rest length `L` measures `L/γ`).
* `relativity_of_simultaneity` : lab-simultaneous events have rest-frame time difference
  `−γβΔx`.
* `doppler_forward`, `doppler_backward`, `γ_mul_one_sub` : the frequency of light along `+i`
  (resp. `−i`) changes by `√((1 − β)/(1 + β))` (resp. `√((1 + β)/(1 − β))`).
-/

namespace PhysLibRelativity.SR

open Lorentz LorentzGroup Real

/-- Relativistic (collinear) velocity addition, `c = 1`. -/
noncomputable def addVel (β₁ β₂ : ℝ) : ℝ := (β₁ + β₂) / (1 + β₁ * β₂)

lemma one_add_mul_pos {β₁ β₂ : ℝ} (h₁ : |β₁| < 1) (h₂ : |β₂| < 1) : 0 < 1 + β₁ * β₂ := by
  have h : |β₁ * β₂| < 1 := by
    rw [abs_mul]
    nlinarith [abs_nonneg β₁, abs_nonneg β₂]
  linarith [neg_abs_le (β₁ * β₂)]

lemma one_sub_addVel_sq {β₁ β₂ : ℝ} (h₁ : |β₁| < 1) (h₂ : |β₂| < 1) :
    1 - addVel β₁ β₂ ^ 2 = (1 - β₁ ^ 2) * (1 - β₂ ^ 2) / (1 + β₁ * β₂) ^ 2 := by
  have h := (one_add_mul_pos h₁ h₂).ne'
  rw [addVel]
  field_simp
  ring

lemma one_sub_sq_pos {β : ℝ} (h : |β| < 1) : 0 < 1 - β ^ 2 := by
  have : β ^ 2 < 1 := by rwa [sq_lt_one_iff_abs_lt_one]
  linarith

/-- Adding two sub-light speeds gives a sub-light speed. -/
lemma abs_addVel_lt_one {β₁ β₂ : ℝ} (h₁ : |β₁| < 1) (h₂ : |β₂| < 1) :
    |addVel β₁ β₂| < 1 := by
  rw [← sq_lt_one_iff_abs_lt_one]
  have h := one_sub_addVel_sq h₁ h₂
  have : 0 < (1 - β₁ ^ 2) * (1 - β₂ ^ 2) / (1 + β₁ * β₂) ^ 2 := by
    have := one_sub_sq_pos h₁; have := one_sub_sq_pos h₂
    have := one_add_mul_pos h₁ h₂
    positivity
  linarith

lemma γ_addVel {β₁ β₂ : ℝ} (h₁ : |β₁| < 1) (h₂ : |β₂| < 1) :
    γ (addVel β₁ β₂) = γ β₁ * γ β₂ * (1 + β₁ * β₂) := by
  have hp := one_add_mul_pos h₁ h₂
  have a₁ := one_sub_sq_pos h₁
  have a₂ := one_sub_sq_pos h₂
  have s₁ : 0 < √(1 - β₁ ^ 2) := sqrt_pos.mpr a₁
  have s₂ : 0 < √(1 - β₂ ^ 2) := sqrt_pos.mpr a₂
  simp only [γ]
  rw [one_sub_addVel_sq h₁ h₂, sqrt_div' _ (by positivity), sqrt_sq hp.le,
    sqrt_mul a₁.le]
  field_simp

/-- **Velocity addition.** Two collinear boosts act on a Lorentz vector as one boost with the
relativistically added velocity. -/
theorem boost_smul_boost_smul {d : ℕ} (i : Fin d) {β₁ β₂ : ℝ} (h₁ : |β₁| < 1) (h₂ : |β₂| < 1)
    (p : Vector d) :
    boost i β₁ h₁ • (boost i β₂ h₂ • p) = boost i (addVel β₁ β₂) (abs_addVel_lt_one h₁ h₂) • p := by
  have hp := (one_add_mul_pos h₁ h₂).ne'
  have hp' : 1 + β₂ * β₁ ≠ 0 := by rwa [mul_comm]
  apply Vector.ext_of_apply
  intro j
  match j with
  | Sum.inl 0 =>
    rw [Vector.boost_time_eq, Vector.boost_time_eq, Vector.boost_inr_self_eq,
      Vector.boost_time_eq, γ_addVel h₁ h₂, addVel]
    field_simp
    ring
  | Sum.inr j =>
    by_cases hj : j = i
    · subst hj
      rw [Vector.boost_inr_self_eq, Vector.boost_inr_self_eq, Vector.boost_time_eq,
        Vector.boost_inr_self_eq, γ_addVel h₁ h₂, addVel]
      field_simp
      ring
    · rw [Vector.boost_inr_other_eq _ _ hj, Vector.boost_inr_other_eq _ _ hj,
        Vector.boost_inr_other_eq _ _ hj]

/-- Lorentz-group elements are determined by their action on Lorentz vectors. -/
lemma eq_of_smul_eq {d : ℕ} {Λ Λ' : LorentzGroup d} (h : ∀ p : Vector d, Λ • p = Λ' • p) :
    Λ = Λ' := by
  apply Subtype.ext
  ext μ ν
  have h' := congrArg (fun q : Vector d => q μ) (h (Vector.basis ν))
  simpa [Vector.smul_eq_sum, Vector.basis_apply] using h'

/-- **Velocity addition** as an identity in the Lorentz group. -/
theorem boost_mul_boost {d : ℕ} (i : Fin d) {β₁ β₂ : ℝ} (h₁ : |β₁| < 1) (h₂ : |β₂| < 1) :
    boost i β₁ h₁ * boost i β₂ h₂ = boost i (addVel β₁ β₂) (abs_addVel_lt_one h₁ h₂) := by
  apply eq_of_smul_eq
  intro p
  rw [mul_smul, boost_smul_boost_smul]

lemma abs_tanh_lt_one (r : ℝ) : |tanh r| < 1 := abs_lt.mpr ⟨neg_one_lt_tanh r, tanh_lt_one r⟩

/-- The hyperbolic tangent addition formula. -/
lemma tanh_add' (r s : ℝ) : tanh (r + s) = addVel (tanh r) (tanh s) := by
  have hr := cosh_pos r
  have hs := cosh_pos s
  rw [addVel, tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh, sinh_add,
    cosh_add]
  field_simp

/-- **Rapidities add** under composition of collinear boosts. -/
theorem boost_tanh_mul_boost_tanh {d : ℕ} (i : Fin d) (r s : ℝ) :
    boost i (tanh r) (abs_tanh_lt_one r) * boost i (tanh s) (abs_tanh_lt_one s) =
      boost i (tanh (r + s)) (abs_tanh_lt_one (r + s)) := by
  rw [boost_mul_boost]
  congr 1
  exact (tanh_add' r s).symm

lemma γ_mul_one_sub_sq {β : ℝ} (h : |β| < 1) : γ β * (1 - β ^ 2) = 1 / γ β := by
  have a := one_sub_sq_pos h
  have s : 0 < √(1 - β ^ 2) := sqrt_pos.mpr a
  simp only [γ]
  have hs : √(1 - β ^ 2) * √(1 - β ^ 2) = 1 - β ^ 2 := mul_self_sqrt a.le
  field_simp
  linarith

/-- **Time dilation.** An event on the worldline `xⁱ = β t` (other coordinates arbitrary) of a
clock moving at speed `β` along axis `i` has rest-frame time `t/γ` and rest-frame position `0`
along `i`. -/
theorem time_dilation {d : ℕ} (i : Fin d) {β : ℝ} (hβ : |β| < 1) (p : Vector d)
    (hp : p (Sum.inr i) = β * p (Sum.inl 0)) :
    (boost i β hβ • p) (Sum.inl 0) = p (Sum.inl 0) / γ β ∧
      (boost i β hβ • p) (Sum.inr i) = 0 := by
  constructor
  · rw [Vector.boost_time_eq, hp, div_eq_mul_one_div, ← γ_mul_one_sub_sq hβ]
    ring
  · rw [Vector.boost_inr_self_eq, hp]
    ring

lemma γ_pos {β : ℝ} (h : |β| < 1) : 0 < γ β := by
  have := sqrt_pos.mpr (one_sub_sq_pos h)
  simp only [γ]; positivity

/-- **Length contraction.** For two events simultaneous in the lab frame, the separation along
the boost axis in the moving (rest) frame is `γ` times the lab separation. A rod at rest in the
moving frame with length `L` therefore measures `L/γ` in the lab. -/
theorem length_contraction {d : ℕ} (i : Fin d) {β : ℝ} (hβ : |β| < 1) (p q : Vector d)
    (hsim : p (Sum.inl 0) = q (Sum.inl 0)) :
    (boost i β hβ • p) (Sum.inr i) - (boost i β hβ • q) (Sum.inr i) =
      γ β * (p (Sum.inr i) - q (Sum.inr i)) := by
  rw [Vector.boost_inr_self_eq, Vector.boost_inr_self_eq, hsim]
  ring

lemma length_contraction_lab {d : ℕ} (i : Fin d) {β : ℝ} (hβ : |β| < 1) (p q : Vector d)
    (hsim : p (Sum.inl 0) = q (Sum.inl 0)) :
    p (Sum.inr i) - q (Sum.inr i) =
      ((boost i β hβ • p) (Sum.inr i) - (boost i β hβ • q) (Sum.inr i)) / γ β := by
  rw [length_contraction i hβ p q hsim]
  field_simp [(γ_pos hβ).ne']

/-- **Relativity of simultaneity.** Lab-simultaneous events separated by `Δx` along the boost
axis have rest-frame time difference `−γβΔx`, nonzero whenever `β ≠ 0` and `Δx ≠ 0`. -/
theorem relativity_of_simultaneity {d : ℕ} (i : Fin d) {β : ℝ} (hβ : |β| < 1) (p q : Vector d)
    (hsim : p (Sum.inl 0) = q (Sum.inl 0)) :
    (boost i β hβ • p) (Sum.inl 0) - (boost i β hβ • q) (Sum.inl 0) =
      -(γ β * β) * (p (Sum.inr i) - q (Sum.inr i)) := by
  rw [Vector.boost_time_eq, Vector.boost_time_eq, hsim]
  ring

lemma relativity_of_simultaneity_ne {d : ℕ} (i : Fin d) {β : ℝ} (hβ : |β| < 1) (hβ0 : β ≠ 0)
    (p q : Vector d) (hsim : p (Sum.inl 0) = q (Sum.inl 0))
    (hx : p (Sum.inr i) ≠ q (Sum.inr i)) :
    (boost i β hβ • p) (Sum.inl 0) ≠ (boost i β hβ • q) (Sum.inl 0) := by
  intro h
  have := relativity_of_simultaneity i hβ p q hsim
  rw [h, sub_self] at this
  have hγ := (γ_pos hβ).ne'
  have hx' : p (Sum.inr i) - q (Sum.inr i) ≠ 0 := sub_ne_zero.mpr hx
  have : -(γ β * β) * (p (Sum.inr i) - q (Sum.inr i)) ≠ 0 := by
    apply mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero hγ hβ0)) hx'
  exact this (by linarith)

/-- The Doppler factor: `γ(1 − β) = √((1 − β)/(1 + β))`. -/
lemma γ_mul_one_sub {β : ℝ} (h : |β| < 1) : γ β * (1 - β) = √((1 - β) / (1 + β)) := by
  obtain ⟨hl, hr⟩ := abs_lt.mp h
  have a : 0 < 1 - β := by linarith
  have b : 0 < 1 + β := by linarith
  have sa : 0 < √(1 - β) := sqrt_pos.mpr a
  have sb : 0 < √(1 + β) := sqrt_pos.mpr b
  have hsq : 1 - β ^ 2 = (1 - β) * (1 + β) := by ring
  have hs : √(1 - β) * √(1 - β) = 1 - β := mul_self_sqrt a.le
  simp only [γ]
  rw [hsq, sqrt_mul a.le, sqrt_div' _ b.le]
  field_simp
  linear_combination -hs

lemma γ_mul_one_add {β : ℝ} (h : |β| < 1) : γ β * (1 + β) = √((1 + β) / (1 - β)) := by
  have h' : |-β| < 1 := by rwa [abs_neg]
  have := γ_mul_one_sub h'
  rw [γ_neg, sub_neg_eq_add, ← sub_eq_add_neg] at this
  exact this

/-- **Relativistic Doppler shift (forward).** A null wave vector along `+i`
(`kⁱ = k⁰ = ω`) has frequency `√((1 − β)/(1 + β)) ω` in a frame moving at `β` along `+i`
(redshift for a receding observer). -/
theorem doppler_forward {d : ℕ} (i : Fin d) {β : ℝ} (hβ : |β| < 1) (k : Vector d)
    (hk : k (Sum.inr i) = k (Sum.inl 0)) :
    (boost i β hβ • k) (Sum.inl 0) = √((1 - β) / (1 + β)) * k (Sum.inl 0) := by
  rw [Vector.boost_time_eq, hk, ← γ_mul_one_sub hβ]
  ring

/-- **Relativistic Doppler shift (backward).** A null wave vector along `−i`
(`kⁱ = −k⁰`) has frequency `√((1 + β)/(1 − β)) ω` in a frame moving at `β` along `+i`
(blueshift for an approaching observer). -/
theorem doppler_backward {d : ℕ} (i : Fin d) {β : ℝ} (hβ : |β| < 1) (k : Vector d)
    (hk : k (Sum.inr i) = -k (Sum.inl 0)) :
    (boost i β hβ • k) (Sum.inl 0) = √((1 + β) / (1 - β)) * k (Sum.inl 0) := by
  rw [Vector.boost_time_eq, hk, ← γ_mul_one_add hβ]
  ring

end PhysLibRelativity.SR
