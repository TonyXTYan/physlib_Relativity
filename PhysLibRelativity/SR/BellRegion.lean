/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Physlib.Relativity.Causality.Basic

/-!
# Bell stations with uncertain positions and times

At each station the earliest setting choice and latest possible output
come from the nominal start time, clock error, switching duration and
readout duration. Each event is localised along one spatial axis.
Transverse displacements may be arbitrary. All coordinates use c = 1.

The largest possible absolute time difference across two stations must
be strictly smaller than their least axial separation. `Station.margin_iff`
proves this criterion necessary and sufficient for spacelike separation
of *all* pairs of points in the enclosing regions. At equality even a
light signal can no longer be excluded by this test.

`unrelated_in_frame` transports the separation of actual events to any
Lorentz frame with any translated origin. The uncertainty data are given
in the laboratory frame.
-/

namespace PhysLibRelativity.SR.Bell

open Lorentz LorentzGroup
open scoped Lorentz.Vector

noncomputable section

/-- An event in Minkowski spacetime with three spatial dimensions. -/
abbrev Event := Lorentz.Vector 3

/-- Laboratory time in units with c = 1. -/
def time (e : Event) : ℝ := e (Sum.inl 0)

/-- Projection of the spatial position onto the station axis. -/
def axial (e : Event) : ℝ := e (Sum.inr 0)

/-- An event on the station axis, at time t and position x. -/
def onAxis (t x : ℝ) : Event :=
  ⟨Sum.elim (fun _ => t) (fun j => if j = 0 then x else 0)⟩

/-- Time coordinate of a collinear event. -/
@[simp] theorem time_onAxis (t x : ℝ) : time (onAxis t x) = t := rfl

/-- Position coordinate of a collinear event. -/
@[simp] theorem axial_onAxis (t x : ℝ) : axial (onAxis t x) = x := rfl

/-- The projected distance already suffices for spacelike separation. -/
theorem unrelated_of_axial {p q : Event} (h : |time p - time q| < |axial p - axial q|) :
    Vector.causallyUnrelated p q := by
  rw [Vector.causallyUnrelated, Vector.spaceLike_iff_norm_sq_neg, Vector.minkowskiProduct_toCoord]
  simp only [Vector.apply_sub, ← sq]
  have H := sq_lt_sq.mpr h
  exact sub_neg.mpr (H.trans_le
    (Finset.single_le_sum (f := fun i : Fin 3 => (p (Sum.inr i) - q (Sum.inr i)) ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ 0)))

private theorem axis_square (t x u y : ℝ) :
    ⟪onAxis t x - onAxis u y, onAxis t x - onAxis u y⟫ₘ =
      (t - u) ^ 2 - (x - y) ^ 2 := by
  rw [Vector.minkowskiProduct_toCoord]
  simp [Vector.apply_sub, Fin.sum_univ_three, onAxis, sq]

/-- For collinear events the projected test is exact. -/
theorem unrelated_onAxis_iff (t x u y : ℝ) :
    Vector.causallyUnrelated (onAxis t x) (onAxis u y) ↔ |t - u| < |x - y| := by
  rw [Vector.causallyUnrelated, Vector.spaceLike_iff_norm_sq_neg, axis_square, sub_neg, sq_lt_sq]

/-- A laboratory time ordering with a causal path from p to q. -/
def Before (p q : Event) : Prop := time p < time q ∧ Vector.causallyFollows p q

/-- A signal travelling between the indicated positions at speed at most
one can connect these events in the stipulated order. -/
theorem before_onAxis {t x u y : ℝ} (ht : t < u) (hd : |y - x| ≤ u - t) :
    Before (onAxis t x) (onAxis u y) := by
  have hs : 0 ≤ (u - t) ^ 2 - (y - x) ^ 2 := by
    rw [sub_nonneg, sq_le_sq, abs_of_pos (sub_pos.mpr ht)]
    exact hd
  have hp : 0 < (onAxis u y - onAxis t x) (Sum.inl 0) := by
    rw [Vector.apply_sub]
    exact sub_pos.mpr ht
  refine ⟨ht, ?_⟩
  rcases hs.eq_or_lt with he | he
  · right
    refine ⟨?_, hp.le⟩
    simp only [Vector.causalCharacter, axis_square, ite_eq_left he.symm]
  · left
    refine ⟨?_, hp⟩
    simp only [Vector.causalCharacter, axis_square, ite_eq_right he.ne', ite_eq_left he]

/-- Express an event in a Lorentz frame with a translated origin. -/
def frame (Λ : LorentzGroup 3) (o p : Event) : Event := Λ • p + o

/-- The spacelike condition survives every change of inertial frame,
including arbitrary translations. -/
theorem unrelated_in_frame (Λ : LorentzGroup 3) (o p q : Event) :
    Vector.causallyUnrelated (frame Λ o p) (frame Λ o q) ↔ Vector.causallyUnrelated p q := by
  rw [Vector.causallyUnrelated, Vector.causallyUnrelated, frame, frame, add_sub_add_right_eq_sub,
    ← Vector.smul_sub, Vector.causalCharacter_invariant]

/-- No future-directed lightlike or timelike path joins spacelike events. -/
theorem no_causal_path {p q : Event} (h : Vector.causallyUnrelated p q) :
    ¬Vector.causallyFollows p q := by
  have hc : Vector.causalCharacter (q - p) = .spaceLike := by
    rw [← neg_sub, Vector.neg_causalCharacter_eq_self]
    exact h
  rintro (⟨he, _⟩ | ⟨he, _⟩) <;> rw [hc] at he <;> contradiction

/-- Laboratory budget from setting generation through irreversible readout.
Station positions and both clocks may vary independently within the bounds. -/
structure Station where
  /-- Nominal position along the station axis. -/
  centre : ℝ
  /-- Maximum position error along this axis. -/
  radius : ℝ
  /-- Nominal time of the earliest event revealing the setting. -/
  start : ℝ
  /-- Maximum absolute error in the choice time. -/
  clock : ℝ
  /-- Upper bound on the time for switching to the selected measurement. -/
  switching : ℝ
  /-- Upper bound on the subsequent time until a definitive output. -/
  readout : ℝ
  /-- Radius, clock budget and duration bounds must be nonnegative. -/
  nonneg : 0 ≤ radius ∧ 0 ≤ clock ∧ 0 ≤ switching ∧ 0 ≤ readout

namespace Station

/-- Earliest possible choice. -/
def earliest (a : Station) : ℝ := a.start - a.clock

/-- Latest possible output. -/
def latest (a : Station) : ℝ := a.start + a.clock + a.switching + a.readout

/-- The envelope is a nonempty time interval. -/
theorem ordered (a : Station) : a.earliest ≤ a.latest := by
  unfold earliest latest
  linarith [a.nonneg]

/-- Space and time constraints on any event during this measurement. -/
def Contains (a : Station) (e : Event) : Prop :=
  |axial e - a.centre| ≤ a.radius ∧ a.earliest ≤ time e ∧ time e ≤ a.latest

/-- The setting choice and output obey the clock, position and duration
bounds. The two durations are elapsed times in laboratory coordinates. -/
def Covers (a : Station) (choice output : Event) : Prop :=
  |axial choice - a.centre| ≤ a.radius ∧ |axial output - a.centre| ≤ a.radius ∧
  |time choice - a.start| ≤ a.clock ∧
  ∃ s r : ℝ, s ∈ Set.Icc 0 a.switching ∧ r ∈ Set.Icc 0 a.readout ∧
    time output = time choice + s + r

/-- Both endpoints lie in the lab envelope. -/
theorem Covers.endpoints {a : Station} {p q : Event} (h : a.Covers p q) :
    a.Contains p ∧ a.Contains q := by
  obtain ⟨hp, hq, hc, s, r, ⟨hs₀, hs⟩, ⟨hr₀, hr⟩, he⟩ := h
  obtain ⟨hl, hu⟩ := abs_le.mp hc
  refine ⟨⟨hp, ?_, ?_⟩, ⟨hq, ?_, ?_⟩⟩ <;> simp only [earliest, latest] <;> linarith [a.nonneg]

/-- Largest possible absolute time difference between the two regions. -/
def lag (a b : Station) : ℝ := max (a.latest - b.earliest) (b.latest - a.earliest)

/-- Axial clearance of the two station regions, negative if they overlap. -/
def gap (a b : Station) : ℝ := |a.centre - b.centre| - a.radius - b.radius

/-- Positive slack after allowing for both clocks, both positional errors
and the worst switching and readout time on the remote side. -/
def Margin (a b : Station) : Prop := a.lag b < a.gap b

/-- Any two events in the respective regions are spacelike separated. -/
theorem Margin.unrelated {a b : Station} (h : a.Margin b) {p q : Event}
    (hp : a.Contains p) (hq : b.Contains q) : Vector.causallyUnrelated p q := by
  have ht : |time p - time q| ≤ a.lag b := by
    rw [abs_sub_le_iff]
    exact ⟨(sub_le_sub hp.2.2 hq.2.1).trans (le_max_left _ _),
      (sub_le_sub hq.2.2 hp.2.1).trans (le_max_right _ _)⟩
  have hd : a.gap b ≤ |axial p - axial q| := by
    have ha := hp.1
    rw [abs_sub_comm] at ha
    unfold gap
    linarith [abs_sub_le a.centre (axial p) b.centre, abs_sub_le (axial p) (axial q) b.centre, hq.1]
  exact unrelated_of_axial (ht.trans_lt (lt_of_lt_of_le h hd))

private theorem nearest (a b : Station) :
    ∃ x y : ℝ, |x - a.centre| ≤ a.radius ∧ |y - b.centre| ≤ b.radius ∧
      |x - y| = max 0 (a.gap b) := by
  have ha := a.nonneg.1
  have hb := b.nonneg.1
  unfold gap
  by_cases hl : a.centre + a.radius < b.centre - b.radius
  · refine ⟨a.centre + a.radius, b.centre - b.radius, ?_, ?_, ?_⟩
    · simp [abs_of_nonneg ha]
    · simp [abs_of_nonneg hb]
    · rw [abs_of_neg (sub_neg.mpr hl), abs_of_neg (by linarith : a.centre - b.centre < 0),
        max_eq_right (by linarith)]
      ring
  by_cases hr : b.centre + b.radius < a.centre - a.radius
  · refine ⟨a.centre - a.radius, b.centre + b.radius, ?_, ?_, ?_⟩
    · simp [abs_of_nonneg ha]
    · simp [abs_of_nonneg hb]
    · rw [abs_of_pos (sub_pos.mpr hr), abs_of_pos (by linarith : 0 < a.centre - b.centre),
        max_eq_right (by linarith)]
      ring
  let z := max (a.centre - a.radius) (b.centre - b.radius)
  have hx : z ≤ a.centre + a.radius := max_le (by linarith) (by linarith)
  have hy : z ≤ b.centre + b.radius := max_le (by linarith) (by linarith)
  have hd : |a.centre - b.centre| ≤ a.radius + b.radius :=
    abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  refine ⟨z, z, ?_, ?_, ?_⟩
  · rw [abs_le]
    constructor <;> linarith [show a.centre - a.radius ≤ z from le_max_left _ _]
  · rw [abs_le]
    constructor <;> linarith [show b.centre - b.radius ≤ z from le_max_right _ _]
  · rw [sub_self, abs_zero, max_eq_left (by linarith)]

/-- **Exact worst-case test.** Spacelike separation holds throughout both
envelopes exactly when the lag is strictly smaller than the clearance. -/
theorem margin_iff (a b : Station) : a.Margin b ↔
    ∀ p q, a.Contains p → b.Contains q → Vector.causallyUnrelated p q := by
  refine ⟨fun h _ _ => h.unrelated, fun h => ?_⟩
  obtain ⟨x, y, hx, hy, hd⟩ := nearest a b
  have lt (s t : ℝ) (hs : a.earliest ≤ s ∧ s ≤ a.latest)
      (ht : b.earliest ≤ t ∧ t ≤ b.latest) : |s - t| < |x - y| :=
    (unrelated_onAxis_iff s x t y).mp (h _ _ ⟨hx, hs⟩ ⟨hy, ht⟩)
  have h₁ := lt a.latest b.earliest ⟨a.ordered, le_rfl⟩ ⟨le_rfl, b.ordered⟩
  have h₂ := lt a.earliest b.latest ⟨le_rfl, a.ordered⟩ ⟨b.ordered, le_rfl⟩
  rw [abs_sub_comm] at h₂
  have hd' : |x - y| = a.gap b := by
    have hpos : 0 < max 0 (a.gap b) := hd ▸ (abs_nonneg _).trans_lt h₁
    rw [hd, max_eq_right (lt_max_iff.mp hpos |>.resolve_left (lt_irrefl _) |>.le)]
  exact max_lt ((le_abs_self _).trans_lt (h₁.trans_eq hd'))
    ((le_abs_self _).trans_lt (h₂.trans_eq hd'))

end Station

end
end PhysLibRelativity.SR.Bell
