/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhysLibRelativity.SR.BellRegion

/-!
# Event-ready trials at two stations

A herald is sent before either choice. A measurement ends at each
station when the outcome is fixed, including the deadline for no click.
The two cross-station pairs of events must be spacelike separated.

The spacetime result by itself excludes causal paths. To conclude that
an output table is independent of the remote setting at fixed hidden
state, `Trial.Separated.local_tables` requires an explicit assumption that
any such dependence needs a causal path. The existence of the response
tables and the source of the random settings are separate assumptions.

A schedule indexes heralded trials and requires each trial to finish
before the next herald in the laboratory. This permits dependence on
earlier trials.
-/

namespace PhysLibRelativity.SR.Bell

open Lorentz LorentzGroup

noncomputable section

/-- The seven events of one trial in the laboratory frame. -/
structure Trial where
  /-- The source emits a herald. -/
  herald : Event
  /-- Alice receives notification. -/
  notifyA : Event
  /-- Bob receives notification. -/
  notifyB : Event
  /-- Earliest disclosure of Alice's setting. -/
  chooseA : Event
  /-- Earliest disclosure of Bob's setting. -/
  chooseB : Event
  /-- Definitive outcome at Alice's station. -/
  outA : Event
  /-- Definitive outcome at Bob's station. -/
  outB : Event

namespace Trial

/-- Herald, receipt, choice and outcome are causally ordered on both arms. -/
def Ready (t : Trial) : Prop :=
  (Before t.herald t.notifyA ∧ Before t.notifyA t.chooseA ∧ Before t.chooseA t.outA) ∧
  (Before t.herald t.notifyB ∧ Before t.notifyB t.chooseB ∧ Before t.chooseB t.outB)

/-- Both station choices are spacelike separated from the opposite output. -/
def Separated (t : Trial) : Prop :=
  Vector.causallyUnrelated t.chooseA t.outB ∧ Vector.causallyUnrelated t.chooseB t.outA

variable {t : Trial}

/-- The herald precedes Alice's setting generation. -/
theorem Ready.herald_lt_chooseA (h : t.Ready) : time t.herald < time t.chooseA :=
  h.1.1.1.trans h.1.2.1.1

/-- The herald precedes Bob's setting generation. -/
theorem Ready.herald_lt_chooseB (h : t.Ready) : time t.herald < time t.chooseB :=
  h.2.1.1.trans h.2.2.1.1

/-- The herald precedes Alice's final record. -/
theorem Ready.herald_lt_outA (h : t.Ready) : time t.herald < time t.outA :=
  h.herald_lt_chooseA.trans h.1.2.2.1

/-- The herald precedes Bob's final record. -/
theorem Ready.herald_lt_outB (h : t.Ready) : time t.herald < time t.outB :=
  h.herald_lt_chooseB.trans h.2.2.2.1

/-- Turn worst-case timing and positioning data into the two spacelike
separations required for a trial. -/
theorem separated_of_margin {a b : Station} (h : a.Margin b)
    (ha : a.Covers t.chooseA t.outA) (hb : b.Covers t.chooseB t.outB) : t.Separated := by
  refine ⟨h.unrelated ha.endpoints.1 hb.endpoints.2, ?_⟩
  rw [Vector.causallyUnrelated, ← neg_sub, Vector.neg_causalCharacter_eq_self]
  exact h.unrelated ha.endpoints.2 hb.endpoints.1

/-- Apply the same Lorentz transformation and translation to all seven events. -/
def reframe (t : Trial) (Λ : LorentzGroup 3) (o : Event) : Trial :=
  ⟨frame Λ o t.herald, frame Λ o t.notifyA, frame Λ o t.notifyB,
    frame Λ o t.chooseA, frame Λ o t.chooseB, frame Λ o t.outA, frame Λ o t.outB⟩

/-- Separation is a frame-independent conclusion. This result requires no
assumption that the frame change preserves the orientation of time. -/
theorem reframe_separated_iff (t : Trial) (Λ : LorentzGroup 3) (o : Event) :
    (t.reframe Λ o).Separated ↔ t.Separated := by
  simp only [Separated, reframe, unrelated_in_frame]

/-- An influence following a lightlike or timelike future path cannot
connect a setting choice to the opposite outcome. -/
theorem Separated.no_influence (h : t.Separated) {influences : Event → Event → Prop}
    (causal : ∀ p q, influences p q → Vector.causallyFollows p q) :
    ¬influences t.chooseA t.outB ∧ ¬influences t.chooseB t.outA :=
  ⟨fun h' => no_causal_path h.1 (causal _ _ h'), fun h' => no_causal_path h.2 (causal _ _ h')⟩

/-- Given potential outputs at a fixed hidden state, assume that varying
a remote setting can change an output only along a causal path. Then the
output is unchanged if that remote setting is fixed to false. -/
theorem Separated.remote_independent {α β : Type*} (h : t.Separated)
    (A : Bool → Bool → α) (B : Bool → Bool → β)
    (ha : ∀ x y y', A x y ≠ A x y' → Vector.causallyFollows t.chooseB t.outA)
    (hb : ∀ x x' y, B x y ≠ B x' y → Vector.causallyFollows t.chooseA t.outB)
    (x y : Bool) : A x y = A x false ∧ B x y = B false y :=
  ⟨by_contra fun hn => no_causal_path h.2 (ha _ _ _ hn),
    by_contra fun hn => no_causal_path h.1 (hb _ _ _ hn)⟩

/-- The two response tables reduce to one local setting each under the
same causal assumption. Consistency across different possible settings
is assumed through the existence of A and B at a fixed hidden state. -/
theorem Separated.local_tables {α β : Type*} (h : t.Separated)
    (A : Bool → Bool → α) (B : Bool → Bool → β)
    (ha : ∀ x y y', A x y ≠ A x y' → Vector.causallyFollows t.chooseB t.outA)
    (hb : ∀ x x' y, B x y ≠ B x' y → Vector.causallyFollows t.chooseA t.outB) :
    ∃ (a : Bool → α) (b : Bool → β), ∀ x y, A x y = a x ∧ B x y = b y :=
  ⟨fun x => A x false, B false, h.remote_independent A B ha hb⟩

end Trial

/-- A sequence of separated event-ready trials without overlapping
laboratory windows. No independence of trials is imposed. -/
structure Schedule where
  /-- Events indexed by trial number. -/
  trial : ℕ → Trial
  /-- The herald reaches each station before its setting is chosen. -/
  ready : ∀ n, (trial n).Ready
  /-- Each remote choice and readout pair is spacelike separated. -/
  separated : ∀ n, (trial n).Separated
  /-- Both readouts finish before any subsequent herald. -/
  ordered : ∀ n m, n < m →
    time (trial n).outA < time (trial m).herald ∧ time (trial n).outB < time (trial m).herald

namespace Schedule

/-- Herald times strictly increase with the trial number. -/
theorem herald_strictMono (s : Schedule) : StrictMono fun n => time (s.trial n).herald :=
  fun i j h => (s.ready i).herald_lt_outA.trans (s.ordered i j h).1

/-- Each herald time identifies a unique trial index. -/
theorem herald_injective (s : Schedule) : Function.Injective fun n => time (s.trial n).herald :=
  s.herald_strictMono.injective

/-- The closed laboratory interval from emission to the last readout. -/
def window (s : Schedule) (n : ℕ) : Set ℝ :=
  Set.Icc (time (s.trial n).herald) (max (time (s.trial n).outA) (time (s.trial n).outB))

/-- A laboratory time inside a trial cannot lie in another trial. -/
theorem window_unique (s : Schedule) {i j : ℕ} {r : ℝ} (hi : r ∈ s.window i)
    (hj : r ∈ s.window j) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · have lt := max_lt (s.ordered i j h).1 (s.ordered i j h).2
    exact ((hi.2.trans_lt lt).not_ge hj.1).elim
  · exact h
  · have lt := max_lt (s.ordered j i h).1 (s.ordered j i h).2
    exact ((hj.2.trans_lt lt).not_ge hi.1).elim

end Schedule

end
end PhysLibRelativity.SR.Bell
