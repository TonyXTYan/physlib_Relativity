/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhysLibRelativity.SR.Aberration
import Physlib.Relativity.Causality.LightLike
import Physlib.Electromagnetism.Vacuum.HarmonicWave

/-!
# A plane wave observed from a moving frame

We keep the speed of light c of Physlib's free space explicit. For angular
frequency ω and unit propagation direction s the contravariant wave vector is
K = (ω/c, (ω/c)s). Its Minkowski product with X = (ct,x) is the phase
ωt − (ω/c) x·s. Physlib's general plane-wave profile uses x·s − ct as
its argument. The profile need not itself be sinusoidal.

For a boost of signed speed βc along axis i, use the existing Doppler and
aberration results. These statements determine phase, frequency and the axial
direction cosine. No transformation of polarisation is assumed or inferred.
-/

namespace PhysLibRelativity.SR

open Lorentz LorentzGroup Real Electromagnetism ElectromagneticPotential
open scoped Lorentz.Vector InnerProductSpace

namespace PlaneWave

variable {d : ℕ} (F : FreeSpace) (ω : ℝ) (s : Space.Direction d)

/-- Contravariant vacuum wave vector in coordinates with x⁰ = ct. -/
noncomputable def waveVector : Lorentz.Vector d :=
  ⟨Sum.elim (fun _ => ω / (F.c : ℝ)) (fun j => s.unit j * (ω / (F.c : ℝ)))⟩

/-- The wave vector is null by the unit length of the propagation direction. -/
theorem lightLike :
    Vector.causalCharacter (waveVector F ω s) = .lightLike := by
  rw [Vector.lightLike_iff_norm_sq_zero, Vector.minkowskiProduct_toCoord]
  set k := ω / (F.c : ℝ)
  change k * k - ∑ j, s.unit j * k * (s.unit j * k) = 0
  simp_rw [← sq, mul_pow]
  rw [← Finset.sum_mul, Space.direction_unit_sq_sum, one_mul, sub_self]

/-- The phase is invariant when both the wave vector and the event transform.
Its sign is the one used by Physlib's harmonic electric field. -/
theorem phase (Λ : LorentzGroup d) (t : Time) (x : Space d) :
    ⟪Λ • waveVector F ω s, Λ • (SpaceTime.toTimeAndSpace F.c).symm (t, x)⟫ₘ =
      ω * t.val - (ω / (F.c : ℝ)) * ⟪x, s.unit⟫_ℝ := by
  rw [Vector.minkowskiProduct_invariant, Vector.minkowskiProduct_toCoord,
    SpaceTime.toTimeAndSpace_symm_apply_inl, Space.inner_eq_sum, Finset.mul_sum]
  simp_rw [SpaceTime.toTimeAndSpace_symm_apply_inr]
  change ω / (F.c : ℝ) * ((F.c : ℝ) * t.val) -
    ∑ j, s.unit j * (ω / (F.c : ℝ)) * x j = _
  congr 1
  · field_simp [F.c.val_ne_zero]
  · exact Finset.sum_congr rfl fun j _ => by ring

/-- Recover Physlib's electric profile from the phase in any Lorentz frame.
A nonzero frequency sets the phase scale. The profile is arbitrary. -/
theorem electricField_eq_profile {A : ElectromagneticPotential d}
    (P : IsPlaneWave F A s) (hω : ω ≠ 0) (Λ : LorentzGroup d) (t : Time) (x : Space d) :
    A.electricField F.c t x =
      P.electricFunction (-(F.c : ℝ) / ω *
        ⟪Λ • waveVector F ω s, Λ • (SpaceTime.toTimeAndSpace F.c).symm (t, x)⟫ₘ) := by
  rw [P.electricField_eq_electricFunction, phase]
  congr 1
  field_simp [F.c.val_ne_zero]
  ring

/-- A positive-frequency wave stays future-directed and null after a subluminal boost.
The two measured quantities are cK'⁰ and K'ⁱ/K'⁰. -/
theorem boost_observables (i : Fin d) {β : ℝ} (hβ : |β| < 1) (hω : 0 < ω) :
    let K' := boost i β hβ • waveVector F ω s
    Vector.causalCharacter K' = .lightLike ∧ 0 < K' (Sum.inl 0) ∧
    (F.c : ℝ) * K' (Sum.inl 0) = γ β * (1 - β * s.unit i) * ω ∧
    K' (Sum.inr i) / K' (Sum.inl 0) = (s.unit i - β) / (1 - β * s.unit i) := by
  have hs : |s.unit i| ≤ 1 := s.norm ▸ Space.abs_eval_le_norm s.unit i
  have ht := doppler_general i hβ (waveVector F ω s) (s.unit i) rfl
  have hpos : 0 < (boost i β hβ • waveVector F ω s) (Sum.inl 0) := by
    rw [ht]
    exact mul_pos (mul_pos (γ_pos hβ) (one_sub_mul_pos hβ hs)) (div_pos hω F.c.val_pos)
  refine ⟨(Vector.causalCharacter_invariant _ _).trans (lightLike F ω s), hpos, ?_, ?_⟩
  · rw [ht]
    change (F.c : ℝ) * (γ β * (1 - β * s.unit i) * (ω / (F.c : ℝ))) = _
    field_simp [F.c.val_ne_zero]
  · exact (div_eq_iff hpos.ne').mpr (aberration i hβ hs (waveVector F ω s) rfl)

/-- Physlib's harmonic solution along +x has precisely this invariant phase
when its wave number k is positive. -/
theorem harmonic_electricField (k : ℝ) (hk : 0 < k) (E₀ φ : Fin d → ℝ)
    (Λ : LorentzGroup (d + 1)) (t : Time) (x : Space (d + 1)) (i : Fin d) :
    (harmonicWaveX F k E₀ φ).electricField F.c t x i.succ =
      E₀ i * cos (⟪Λ • waveVector F (k * F.c) ⟨Space.basis 0, by simp⟩,
        Λ • (SpaceTime.toTimeAndSpace F.c).symm (t, x)⟫ₘ + φ i) := by
  rw [harmonicWaveX_electricField_succ F k hk.ne', phase, mul_div_cancel_right₀ _ F.c.val_ne_zero]
  simp

/- Check the sign convention on actual unit directions. No boost gives the original
cosine. The two axial Doppler factors have opposite signs in front of β. -/
example (i : Fin d) (hω : 0 < ω) :
    let K' := boost i 0 (by simp) • waveVector F ω s
    K' (Sum.inr i) / K' (Sum.inl 0) = s.unit i := by
  simpa using (boost_observables F ω s i (β := 0) (by simp) hω).2.2.2

example (i : Fin d) {β : ℝ} (hβ : |β| < 1) (hω : 0 < ω) :
    let K := waveVector F ω ⟨Space.basis i, by simp⟩
    (F.c : ℝ) * (boost i β hβ • K) (Sum.inl 0) = √((1 - β) / (1 + β)) * ω := by
  simpa [γ_mul_one_sub hβ] using
    (boost_observables F ω ⟨Space.basis i, by simp⟩ i hβ hω).2.2.1

example (i : Fin d) {β : ℝ} (hβ : |β| < 1) (hω : 0 < ω) :
    let K := waveVector F ω ⟨-Space.basis i, by simp⟩
    (F.c : ℝ) * (boost i β hβ • K) (Sum.inl 0) = √((1 + β) / (1 - β)) * ω := by
  simpa [sub_neg_eq_add, γ_mul_one_add hβ] using
    (boost_observables F ω ⟨-Space.basis i, by simp⟩ i hβ hω).2.2.1

end PlaneWave
end PhysLibRelativity.SR
