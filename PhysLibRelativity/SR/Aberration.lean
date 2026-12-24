/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhysLibRelativity.SR.Kinematics

/-!
# Aberration of light and the Doppler shift in any direction

Conventions as in `PhysLibRelativity.SR.Kinematics` (Physlib's `boost i β`, `c = 1`). A light ray
(null wave vector `k`) travels at angle `θ` to the boost axis `i` when `kⁱ = cos θ · k⁰`; the
other spatial components carry `sin θ`. The hypotheses below use only the component `kⁱ`, so they
need neither the null condition nor a choice of transverse direction.

## Results

* `doppler_general` : `ω' = γ(1 − β cos θ) ω`, the Doppler shift in any direction
  (`doppler_forward`/`doppler_backward` are `cos θ = ±1`; `cos θ = 0` gives the transverse shift
  `ω' = γ ω`).
* `aberration` : `cos θ' = (cos θ − β)/(1 − β cos θ)`, as `k'ⁱ = cos θ' · k'⁰`.
* `transverse_unchanged` : components perpendicular to the boost axis are unchanged, so
  `sin θ' = sin θ / (γ(1 − β cos θ))` (`sin_aberration`).
* `abs_aberration_le` : the new direction cosine lies in `[−1, 1]`.
* `aberration_halfAngle` : `tan²(θ'/2) = ((1 + β)/(1 − β)) tan²(θ/2)`, written with
  `tan²(θ/2) = (1 − cos θ)/(1 + cos θ)`.
* `headlight` : light emitted at right angles in the source frame (`cos θ = 0`) arrives at
  `cos θ' = −β`, i.e. is swept towards the direction of the source's motion `−i` in the
  boosted frame.
-/

namespace PhysLibRelativity.SR

open Lorentz LorentzGroup Real

lemma one_sub_mul_pos {β c : ℝ} (hβ : |β| < 1) (hc : |c| ≤ 1) : 0 < 1 - β * c := by
  have h : |β * c| < 1 := by
    rw [abs_mul]
    nlinarith [abs_nonneg β, abs_nonneg c]
  linarith [le_abs_self (β * c)]

/-- **Doppler shift in any direction.** -/
theorem doppler_general {d : ℕ} (i : Fin d) {β : ℝ} (hβ : |β| < 1) (k : Vector d) (c : ℝ)
    (hk : k (Sum.inr i) = c * k (Sum.inl 0)) :
    (boost i β hβ • k) (Sum.inl 0) = γ β * (1 - β * c) * k (Sum.inl 0) := by
  rw [Vector.boost_time_eq, hk]
  ring

/-- **Aberration of light.** If the ray makes direction cosine `c = cos θ` with the boost axis,
then in the boosted frame its direction cosine is `(c − β)/(1 − βc)`. -/
theorem aberration {d : ℕ} (i : Fin d) {β c : ℝ} (hβ : |β| < 1) (hc : |c| ≤ 1) (k : Vector d)
    (hk : k (Sum.inr i) = c * k (Sum.inl 0)) :
    (boost i β hβ • k) (Sum.inr i) = (c - β) / (1 - β * c) * (boost i β hβ • k) (Sum.inl 0) := by
  have h := (one_sub_mul_pos hβ hc).ne'
  have h' : 1 - c * β ≠ 0 := by rwa [mul_comm]
  rw [Vector.boost_inr_self_eq, Vector.boost_time_eq, hk]
  field_simp

/-- Spatial components perpendicular to the boost axis are unchanged. -/
lemma transverse_unchanged {d : ℕ} (i j : Fin d) (hji : j ≠ i) {β : ℝ} (hβ : |β| < 1)
    (k : Vector d) : (boost i β hβ • k) (Sum.inr j) = k (Sum.inr j) :=
  Vector.boost_inr_other_eq i j hji β hβ k

/-- The transverse direction component (`sin θ` times the transverse unit direction) scales
by `1/(γ(1 − β cos θ))`, the reciprocal of the Doppler factor. -/
theorem sin_aberration {d : ℕ} (i j : Fin d) (hji : j ≠ i) {β c s : ℝ} (hβ : |β| < 1)
    (hc : |c| ≤ 1) (k : Vector d) (hk : k (Sum.inr i) = c * k (Sum.inl 0))
    (hs : k (Sum.inr j) = s * k (Sum.inl 0)) :
    (boost i β hβ • k) (Sum.inr j) = s / (γ β * (1 - β * c)) * (boost i β hβ • k) (Sum.inl 0) := by
  have h := (one_sub_mul_pos hβ hc).ne'
  have h' : 1 - c * β ≠ 0 := by rwa [mul_comm]
  have hγ := (γ_pos hβ).ne'
  rw [transverse_unchanged i j hji hβ, doppler_general i hβ k c hk, hs]
  field_simp

/-- The aberrated direction cosine is a cosine. -/
lemma abs_aberration_le {β c : ℝ} (hβ : |β| < 1) (hc : |c| ≤ 1) :
    |(c - β) / (1 - β * c)| ≤ 1 := by
  have hp := one_sub_mul_pos hβ hc
  obtain ⟨hβl, hβr⟩ := abs_lt.mp hβ
  obtain ⟨hcl, hcr⟩ := abs_le.mp hc
  rw [abs_div, abs_of_pos hp, div_le_one hp, abs_le]
  constructor
  · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + c) (by linarith : (0 : ℝ) ≤ 1 - β)]
  · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - c) (by linarith : (0 : ℝ) ≤ 1 + β)]

/-- **Half-angle form of aberration:** `tan²(θ'/2) = ((1 + β)/(1 − β)) tan²(θ/2)`, with
`tan²(θ/2) = (1 − cos θ)/(1 + cos θ)`. -/
theorem aberration_halfAngle {β c : ℝ} (hβ : |β| < 1) (hc : |c| < 1) :
    (1 - (c - β) / (1 - β * c)) / (1 + (c - β) / (1 - β * c)) =
      (1 + β) / (1 - β) * ((1 - c) / (1 + c)) := by
  have hp := (one_sub_mul_pos hβ hc.le).ne'
  have hp' : 1 - c * β ≠ 0 := by rwa [mul_comm]
  obtain ⟨hβl, hβr⟩ := abs_lt.mp hβ
  obtain ⟨hcl, hcr⟩ := abs_lt.mp hc
  have h1 : (1 - β) ≠ 0 := by linarith
  have h2 : (1 + c) ≠ 0 := by linarith
  have e1 : 1 - (c - β) / (1 - β * c) = (1 + β) * (1 - c) / (1 - β * c) := by
    field_simp; ring
  have e2 : 1 + (c - β) / (1 - β * c) = (1 - β) * (1 + c) / (1 - β * c) := by
    field_simp; ring
  rw [e1, e2]
  field_simp

/-- **Headlight effect.** A ray at right angles to the boost axis in the original frame
(`kⁱ = 0`) has direction cosine `−β` in the boosted frame: it is tilted towards `−i`, the
direction in which the original frame moves as seen from the boosted one. -/
theorem headlight {d : ℕ} (i : Fin d) {β : ℝ} (hβ : |β| < 1) (k : Vector d)
    (hk : k (Sum.inr i) = 0) :
    (boost i β hβ • k) (Sum.inr i) = -β * (boost i β hβ • k) (Sum.inl 0) := by
  have h := aberration i hβ (c := 0) (by simp) k (by rw [hk]; ring)
  rw [h]
  ring

end PhysLibRelativity.SR
