# A repeating two-station Bell schedule

Module `PhysLibRelativity.SR.BellLocality`, source [`PhysLibRelativity/SR/BellLocality.lean`](../../../PhysLibRelativity/SR/BellLocality.lean).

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

### `PhysLibRelativity.SR.Bell.station`

The station budget in the nth trial, for nominal axial coordinate x.

```lean
def PhysLibRelativity.SR.Bell.station (n : ℕ) (x : ℝ) : PhysLibRelativity.SR.Bell.Station
```

Definition:

```lean
def station (n : ℕ) (x : ℝ) : Station :=
  ⟨x, 3, 250 + (n : ℝ) * 1000, 5, 20, 40, by norm_num⟩
```

### `PhysLibRelativity.SR.Bell.station_budget`

The lab time budget and minimum station separation with both errors
included. All measurements satisfy the strict separation criterion.

```lean
theorem PhysLibRelativity.SR.Bell.station_budget (n : ℕ) :
  (PhysLibRelativity.SR.Bell.station n (-200)).lag (PhysLibRelativity.SR.Bell.station n 200) = 70 ∧
    (PhysLibRelativity.SR.Bell.station n (-200)).gap (PhysLibRelativity.SR.Bell.station n 200) =
        394 ∧
      (PhysLibRelativity.SR.Bell.station n (-200)).Margin (PhysLibRelativity.SR.Bell.station n 200)
```

### `PhysLibRelativity.SR.Bell.Timing`

Actual deviations and durations on one arm of one trial.

```lean
structure PhysLibRelativity.SR.Bell.Timing : Type
```

Definition:

```lean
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
```

### `PhysLibRelativity.SR.Bell.Timing.notify`

Notification after propagation along the station axis.

```lean
def PhysLibRelativity.SR.Bell.Timing.notify (a : PhysLibRelativity.SR.Bell.Timing) (n : ℕ) (x : ℝ) :
  PhysLibRelativity.SR.Bell.Event
```

Definition:

```lean
def notify : Event := onAxis ((n : ℝ) * 1000 + |x + a.shift| + a.delay) (x + a.shift)
```

### `PhysLibRelativity.SR.Bell.Timing.choice`

Earliest disclosure of the setting on this arm.

```lean
def PhysLibRelativity.SR.Bell.Timing.choice (a : PhysLibRelativity.SR.Bell.Timing) (n : ℕ) (x : ℝ) :
  PhysLibRelativity.SR.Bell.Event
```

Definition:

```lean
def choice : Event := onAxis (250 + (n : ℝ) * 1000 + a.offset) (x + a.shift)
```

### `PhysLibRelativity.SR.Bell.Timing.outcome`

Finalised local outcome, including a deadline for a missed detection.

```lean
def PhysLibRelativity.SR.Bell.Timing.outcome (a : PhysLibRelativity.SR.Bell.Timing) (n : ℕ) (x : ℝ) :
  PhysLibRelativity.SR.Bell.Event
```

Definition:

```lean
def outcome : Event :=
  onAxis (250 + (n : ℝ) * 1000 + a.offset + a.switching + a.readout) (x + a.shift)
```

### `PhysLibRelativity.SR.Bell.Timing.covered`

This arm stays inside the prescribed station region.

```lean
theorem PhysLibRelativity.SR.Bell.Timing.covered (a : PhysLibRelativity.SR.Bell.Timing) (n : ℕ) (x : ℝ) :
  (PhysLibRelativity.SR.Bell.station n x).Covers (a.choice n x) (a.outcome n x)
```

### `PhysLibRelativity.SR.Bell.Timing.early`

At both stations the notification arrives by 213, at least 32
time units before the earliest possible disclosure of the setting.

```lean
theorem PhysLibRelativity.SR.Bell.Timing.early (a : PhysLibRelativity.SR.Bell.Timing) (n : ℕ) (x : ℝ)
  (hx : |x| = 200) :
  PhysLibRelativity.SR.Bell.time (a.notify n x) ≤ 213 + ↑n * 1000 ∧
    PhysLibRelativity.SR.Bell.time (a.notify n x) + 32 ≤
      PhysLibRelativity.SR.Bell.time (a.choice n x)
```

Hypotheses:

- `hx : |x| = 200`

### `PhysLibRelativity.SR.Bell.Timing.causal`

Both the notification path and the two subsequent local steps
respect the future light cone.

```lean
theorem PhysLibRelativity.SR.Bell.Timing.causal (a : PhysLibRelativity.SR.Bell.Timing) (n : ℕ) (x : ℝ)
  (hx : |x| = 200) :
  PhysLibRelativity.SR.Bell.Before (PhysLibRelativity.SR.Bell.onAxis (↑n * 1000) 0) (a.notify n x) ∧
    PhysLibRelativity.SR.Bell.Before (a.notify n x) (a.choice n x) ∧
      PhysLibRelativity.SR.Bell.Before (a.choice n x) (a.outcome n x)
```

Hypotheses:

- `hx : |x| = 200`

### `PhysLibRelativity.SR.Bell.Timing.finishes`

All results are final before the next herald, even on later
trials whose settings and calibration differ from the current ones.

```lean
theorem PhysLibRelativity.SR.Bell.Timing.finishes (a : PhysLibRelativity.SR.Bell.Timing) (n : ℕ) (x : ℝ)
  {m : ℕ} (h : n < m) : PhysLibRelativity.SR.Bell.time (a.outcome n x) < ↑m * 1000
```

Hypotheses:

- `h : n < m`

### `PhysLibRelativity.SR.Bell.scheduledTrial`

The two clocks and both station calibrations may vary independently.

```lean
def PhysLibRelativity.SR.Bell.scheduledTrial (n : ℕ) (a b : PhysLibRelativity.SR.Bell.Timing) :
  PhysLibRelativity.SR.Bell.Trial
```

Definition:

```lean
def scheduledTrial (n : ℕ) (a b : Timing) : Trial :=
  ⟨onAxis ((n : ℝ) * 1000) 0, a.notify n (-200), b.notify n 200, a.choice n (-200),
    b.choice n 200, a.outcome n (-200), b.outcome n 200⟩
```

### `PhysLibRelativity.SR.Bell.schedule`

An event-ready schedule for any two sequences of allowed errors.
Separation is obtained from the worst-case envelope on each trial.

```lean
def PhysLibRelativity.SR.Bell.schedule (a b : ℕ → PhysLibRelativity.SR.Bell.Timing) :
  PhysLibRelativity.SR.Bell.Schedule
```

Definition:

```lean
def schedule (a b : ℕ → Timing) : Schedule where
  trial n := scheduledTrial n (a n) (b n)
  ready n := ⟨(a n).causal n (-200) (by norm_num), (b n).causal n 200 (by norm_num)⟩
  separated n := Trial.separated_of_margin (station_budget n).2.2
    ((a n).covered n (-200)) ((b n).covered n 200)
  ordered n _ h := ⟨(a n).finishes n (-200) h, (b n).finishes n 200 h⟩
```

### `PhysLibRelativity.SR.Bell.nominal`

A timing instance with a 20-unit switch followed by 30 units of readout.

```lean
def PhysLibRelativity.SR.Bell.nominal : PhysLibRelativity.SR.Bell.Timing
```

Definition:

```lean
def nominal : Timing := ⟨0, 0, 0, 20, 30, by norm_num, by norm_num⟩
```

### `PhysLibRelativity.SR.Bell.demo`

Two identical stations, with the same nominal timing on each trial.

```lean
def PhysLibRelativity.SR.Bell.demo : PhysLibRelativity.SR.Bell.Schedule
```

Definition:

```lean
def demo : Schedule := schedule (fun _ => nominal) (fun _ => nominal)
```

### `PhysLibRelativity.SR.Bell.demo_herald`

The herald starts each 1000-unit period.

```lean
theorem PhysLibRelativity.SR.Bell.demo_herald (n : ℕ) :
  PhysLibRelativity.SR.Bell.time (PhysLibRelativity.SR.Bell.demo.trial n).herald = ↑n * 1000
```

### `PhysLibRelativity.SR.Bell.demo_notifyA`

The light pulse reaches Alice 200 time units after the herald.

```lean
theorem PhysLibRelativity.SR.Bell.demo_notifyA (n : ℕ) :
  PhysLibRelativity.SR.Bell.time (PhysLibRelativity.SR.Bell.demo.trial n).notifyA = 200 + ↑n * 1000
```

### `PhysLibRelativity.SR.Bell.demo_notifyB`

The light pulse reaches Bob 200 time units after the herald.

```lean
theorem PhysLibRelativity.SR.Bell.demo_notifyB (n : ℕ) :
  PhysLibRelativity.SR.Bell.time (PhysLibRelativity.SR.Bell.demo.trial n).notifyB = 200 + ↑n * 1000
```

### `PhysLibRelativity.SR.Bell.demo_chooseA`

Alice's nominal choice time.

```lean
theorem PhysLibRelativity.SR.Bell.demo_chooseA (n : ℕ) :
  PhysLibRelativity.SR.Bell.time (PhysLibRelativity.SR.Bell.demo.trial n).chooseA = 250 + ↑n * 1000
```

### `PhysLibRelativity.SR.Bell.demo_chooseB`

Bob's nominal choice time.

```lean
theorem PhysLibRelativity.SR.Bell.demo_chooseB (n : ℕ) :
  PhysLibRelativity.SR.Bell.time (PhysLibRelativity.SR.Bell.demo.trial n).chooseB = 250 + ↑n * 1000
```

### `PhysLibRelativity.SR.Bell.demo_outA`

Alice's nominal output time.

```lean
theorem PhysLibRelativity.SR.Bell.demo_outA (n : ℕ) :
  PhysLibRelativity.SR.Bell.time (PhysLibRelativity.SR.Bell.demo.trial n).outA = 300 + ↑n * 1000
```

### `PhysLibRelativity.SR.Bell.demo_outB`

Bob's nominal output time.

```lean
theorem PhysLibRelativity.SR.Bell.demo_outB (n : ℕ) :
  PhysLibRelativity.SR.Bell.time (PhysLibRelativity.SR.Bell.demo.trial n).outB = 300 + ↑n * 1000
```
