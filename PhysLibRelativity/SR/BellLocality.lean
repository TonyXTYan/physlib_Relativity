/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhysLibRelativity.SR.BellTrial

/-!
# A repeating two-station Bell schedule

Place the herald source at the origin. Every 1000 time units a herald
is sent to the stations at nominal positions −200 and 200. Each waits
until time 250 on its own trial clock to choose its setting.

* `station_budget` proves that a maximum cross-station time difference
  of 70 is strictly below the minimum separation of 394.
* `schedule` tolerates independent parameter changes on every trial
  and station. The position can drift by 3, notification takes the
  light travel time plus up to 10, the clock error is at most 5,
  switching takes up to 20 and readout takes up to 40.
* `demo` instantiates this schedule with lightlike notification,
  zero clock and position errors and readout complete at 300.

Times and distances use the same units with c = 1. This is an example
of compatible spacetime constraints. No source rate, detection efficiency,
randomness quality or causal response model is inferred from it.
-/

namespace PhysLibRelativity.SR.Bell

noncomputable section

/-- The station budget in the nth trial, for nominal axial coordinate x. -/
def station (n : ℕ) (x : ℝ) : Station :=
  ⟨x, 3, 250 + (n : ℝ) * 1000, 5, 20, 40, by norm_num⟩

/-- The lab time budget and minimum station separation with both errors
included. All measurements satisfy the strict separation criterion. -/
theorem station_budget (n : ℕ) :
    (station n (-200)).lag (station n 200) = 70 ∧
    (station n (-200)).gap (station n 200) = 394 ∧
    (station n (-200)).Margin (station n 200) := by
  have h : (station n (-200)).lag (station n 200) = 70 := by
    simp [Station.lag, Station.latest, Station.earliest, station]
    ring
  have g : (station n (-200)).gap (station n 200) = 394 := by
    norm_num [Station.gap, station]
  exact ⟨h, g, by rw [Station.Margin, h, g]; norm_num⟩

/-- Actual deviations and durations on one arm of one trial. -/
structure Timing where
  /-- Axial displacement of this station from its design position. -/
  shift : ℝ
  /-- Extra notification delay after the light travel time. -/
  delay : ℝ
  /-- Difference between actual and nominal choice times. -/
  offset : ℝ
  /-- Time taken by the switch. -/
  switching : ℝ
  /-- Additional time for the measurement result. -/
  readout : ℝ
  /-- Calibration bounds on all five quantities. -/
  bounds : |shift| ≤ 3 ∧ delay ∈ Set.Icc (0 : ℝ) 10 ∧ |offset| ≤ 5 ∧
    switching ∈ Set.Icc (0 : ℝ) 20 ∧ readout ∈ Set.Icc (0 : ℝ) 40
  /-- The output is fixed strictly after the choice. -/
  positive : 0 < switching + readout

namespace Timing

variable (a : Timing) (n : ℕ) (x : ℝ)

/-- Notification after propagation along the station axis. -/
def notify : Event := onAxis ((n : ℝ) * 1000 + |x + a.shift| + a.delay) (x + a.shift)

/-- Earliest disclosure of the setting on this arm. -/
def choice : Event := onAxis (250 + (n : ℝ) * 1000 + a.offset) (x + a.shift)

/-- Finalised local outcome, including a deadline for a missed detection. -/
def outcome : Event :=
  onAxis (250 + (n : ℝ) * 1000 + a.offset + a.switching + a.readout) (x + a.shift)

/-- This arm stays inside the prescribed station region. -/
theorem covered : (station n x).Covers (a.choice n x) (a.outcome n x) := by
  obtain ⟨hs, _, ho, hw, hr⟩ := a.bounds
  refine ⟨?_, ?_, ?_, a.switching, a.readout, hw, hr, rfl⟩ <;>
    simp [station, choice, outcome, hs, ho]

/-- At both stations the notification arrives by 213, at least 32
time units before the earliest possible disclosure of the setting. -/
theorem early (hx : |x| = 200) :
    time (a.notify n x) ≤ 213 + (n : ℝ) * 1000 ∧
    time (a.notify n x) + 32 ≤ time (a.choice n x) := by
  obtain ⟨hs, ⟨_, hd⟩, ho, _, _⟩ := a.bounds
  have hu := abs_add_le x a.shift
  simp only [notify, choice, time_onAxis]
  constructor <;> linarith [abs_le.mp ho]

/-- Both the notification path and the two subsequent local steps
respect the future light cone. -/
theorem causal (hx : |x| = 200) :
    Before (onAxis ((n : ℝ) * 1000) 0) (a.notify n x) ∧
    Before (a.notify n x) (a.choice n x) ∧ Before (a.choice n x) (a.outcome n x) := by
  have hs := a.bounds.1
  have hd := a.bounds.2.1.1
  have hdist := abs_sub_le x (x + a.shift) 0
  rw [sub_zero, sub_zero, sub_add_cancel_left, abs_neg] at hdist
  have he := (a.early n x hx).2
  simp only [notify, choice, time_onAxis] at he
  unfold notify choice outcome
  refine ⟨before_onAxis ?_ ?_, before_onAxis ?_ ?_, before_onAxis ?_ ?_⟩
  · linarith
  · rw [sub_zero]
    linarith
  · linarith
  · rw [sub_self, abs_zero]
    linarith
  · linarith [a.positive]
  · rw [sub_self, abs_zero]
    linarith [a.positive]

/-- All results are final before the next herald, even on later
trials whose settings and calibration differ from the current ones. -/
theorem finishes {m : ℕ} (h : n < m) : time (a.outcome n x) < (m : ℝ) * 1000 := by
  have hm : (n : ℝ) + 1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt h
  have hu := (a.covered n x).endpoints.2.2.2
  simp only [Station.latest, station] at hu
  linarith

end Timing

/-- The two clocks and both station calibrations may vary independently. -/
def scheduledTrial (n : ℕ) (a b : Timing) : Trial :=
  ⟨onAxis ((n : ℝ) * 1000) 0, a.notify n (-200), b.notify n 200, a.choice n (-200),
    b.choice n 200, a.outcome n (-200), b.outcome n 200⟩

/-- An event-ready schedule for any two sequences of allowed errors.
Separation is obtained from the worst-case envelope on each trial. -/
def schedule (a b : ℕ → Timing) : Schedule where
  trial n := scheduledTrial n (a n) (b n)
  ready n := ⟨(a n).causal n (-200) (by norm_num), (b n).causal n 200 (by norm_num)⟩
  separated n := Trial.separated_of_margin (station_budget n).2.2
    ((a n).covered n (-200)) ((b n).covered n 200)
  ordered n _ h := ⟨(a n).finishes n (-200) h, (b n).finishes n 200 h⟩

/-- A timing instance with a 20-unit switch followed by 30 units of readout. -/
def nominal : Timing := ⟨0, 0, 0, 20, 30, by norm_num, by norm_num⟩

/-- Two identical stations, with the same nominal timing on each trial. -/
def demo : Schedule := schedule (fun _ => nominal) (fun _ => nominal)

/-- The herald starts each 1000-unit period. -/
@[simp] theorem demo_herald (n : ℕ) : time (demo.trial n).herald = (n : ℝ) * 1000 := rfl

/-- The light pulse reaches Alice 200 time units after the herald. -/
@[simp] theorem demo_notifyA (n : ℕ) : time (demo.trial n).notifyA = 200 + (n : ℝ) * 1000 := by
  norm_num [demo, schedule, scheduledTrial, Timing.notify, nominal, add_comm]

/-- The light pulse reaches Bob 200 time units after the herald. -/
@[simp] theorem demo_notifyB (n : ℕ) : time (demo.trial n).notifyB = 200 + (n : ℝ) * 1000 := by
  norm_num [demo, schedule, scheduledTrial, Timing.notify, nominal, add_comm]

/-- Alice's nominal choice time. -/
@[simp] theorem demo_chooseA (n : ℕ) : time (demo.trial n).chooseA = 250 + (n : ℝ) * 1000 := by
  simp [demo, schedule, scheduledTrial, Timing.choice, nominal]

/-- Bob's nominal choice time. -/
@[simp] theorem demo_chooseB (n : ℕ) : time (demo.trial n).chooseB = 250 + (n : ℝ) * 1000 := by
  simp [demo, schedule, scheduledTrial, Timing.choice, nominal]

/-- Alice's nominal output time. -/
@[simp] theorem demo_outA (n : ℕ) : time (demo.trial n).outA = 300 + (n : ℝ) * 1000 := by
  simp [demo, schedule, scheduledTrial, Timing.outcome, nominal]
  ring

/-- Bob's nominal output time. -/
@[simp] theorem demo_outB (n : ℕ) : time (demo.trial n).outB = 300 + (n : ℝ) * 1000 := by
  simp [demo, schedule, scheduledTrial, Timing.outcome, nominal]
  ring

end
end PhysLibRelativity.SR.Bell
