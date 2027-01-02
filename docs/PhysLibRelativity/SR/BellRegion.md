# Bell stations with uncertain positions and times

Module `PhysLibRelativity.SR.BellRegion`, source [`PhysLibRelativity/SR/BellRegion.lean`](../../../PhysLibRelativity/SR/BellRegion.lean).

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

### `PhysLibRelativity.SR.Bell.Event`

An event in Minkowski spacetime with three spatial dimensions.

```lean
abbrev PhysLibRelativity.SR.Bell.Event : Type
```

Definition:

```lean
abbrev Event := Lorentz.Vector 3
```

### `PhysLibRelativity.SR.Bell.time`

Laboratory time in units with c = 1.

```lean
def PhysLibRelativity.SR.Bell.time (e : PhysLibRelativity.SR.Bell.Event) : ℝ
```

Definition:

```lean
def time (e : Event) : ℝ := e (Sum.inl 0)
```

### `PhysLibRelativity.SR.Bell.axial`

Projection of the spatial position onto the station axis.

```lean
def PhysLibRelativity.SR.Bell.axial (e : PhysLibRelativity.SR.Bell.Event) : ℝ
```

Definition:

```lean
def axial (e : Event) : ℝ := e (Sum.inr 0)
```

### `PhysLibRelativity.SR.Bell.onAxis`

An event on the station axis, at time t and position x.

```lean
def PhysLibRelativity.SR.Bell.onAxis (t x : ℝ) : PhysLibRelativity.SR.Bell.Event
```

Definition:

```lean
def onAxis (t x : ℝ) : Event :=
  ⟨Sum.elim (fun _ => t) (fun j => if j = 0 then x else 0)⟩
```

### `PhysLibRelativity.SR.Bell.time_onAxis`

Time coordinate of a collinear event.

```lean
theorem PhysLibRelativity.SR.Bell.time_onAxis (t x : ℝ) :
  PhysLibRelativity.SR.Bell.time (PhysLibRelativity.SR.Bell.onAxis t x) = t
```

### `PhysLibRelativity.SR.Bell.axial_onAxis`

Position coordinate of a collinear event.

```lean
theorem PhysLibRelativity.SR.Bell.axial_onAxis (t x : ℝ) :
  PhysLibRelativity.SR.Bell.axial (PhysLibRelativity.SR.Bell.onAxis t x) = x
```

### `PhysLibRelativity.SR.Bell.unrelated_of_axial`

The projected distance already suffices for spacelike separation.

```lean
theorem PhysLibRelativity.SR.Bell.unrelated_of_axial {p q : PhysLibRelativity.SR.Bell.Event}
  (h :
    |PhysLibRelativity.SR.Bell.time p - PhysLibRelativity.SR.Bell.time q| <
      |PhysLibRelativity.SR.Bell.axial p - PhysLibRelativity.SR.Bell.axial q|) :
  Lorentz.Vector.causallyUnrelated p q
```

Hypotheses:

- `h : |PhysLibRelativity.SR.Bell.time p - PhysLibRelativity.SR.Bell.time q| < |PhysLibRelativity.SR.Bell.axial p - PhysLibRelativity.SR.Bell.axial q|`

### `PhysLibRelativity.SR.Bell.unrelated_onAxis_iff`

For collinear events the projected test is exact.

```lean
theorem PhysLibRelativity.SR.Bell.unrelated_onAxis_iff (t x u y : ℝ) :
  Lorentz.Vector.causallyUnrelated (PhysLibRelativity.SR.Bell.onAxis t x)
      (PhysLibRelativity.SR.Bell.onAxis u y) ↔
    |t - u| < |x - y|
```

### `PhysLibRelativity.SR.Bell.Before`

A laboratory time ordering with a causal path from p to q.

```lean
def PhysLibRelativity.SR.Bell.Before (p q : PhysLibRelativity.SR.Bell.Event) : Prop
```

Definition:

```lean
def Before (p q : Event) : Prop := time p < time q ∧ Vector.causallyFollows p q
```

### `PhysLibRelativity.SR.Bell.before_onAxis`

A signal travelling between the indicated positions at speed at most
one can connect these events in the stipulated order.

```lean
theorem PhysLibRelativity.SR.Bell.before_onAxis {t x u y : ℝ} (ht : t < u) (hd : |y - x| ≤ u - t) :
  PhysLibRelativity.SR.Bell.Before (PhysLibRelativity.SR.Bell.onAxis t x)
    (PhysLibRelativity.SR.Bell.onAxis u y)
```

Hypotheses:

- `ht : t < u`
- `hd : |y - x| ≤ u - t`

### `PhysLibRelativity.SR.Bell.frame`

Express an event in a Lorentz frame with a translated origin.

```lean
def PhysLibRelativity.SR.Bell.frame (Λ : ↑(LorentzGroup 3)) (o p : PhysLibRelativity.SR.Bell.Event) :
  PhysLibRelativity.SR.Bell.Event
```

Definition:

```lean
def frame (Λ : LorentzGroup 3) (o p : Event) : Event := Λ • p + o
```

### `PhysLibRelativity.SR.Bell.unrelated_in_frame`

The spacelike condition survives every change of inertial frame,
including arbitrary translations.

```lean
theorem PhysLibRelativity.SR.Bell.unrelated_in_frame (Λ : ↑(LorentzGroup 3))
  (o p q : PhysLibRelativity.SR.Bell.Event) :
  Lorentz.Vector.causallyUnrelated (PhysLibRelativity.SR.Bell.frame Λ o p)
      (PhysLibRelativity.SR.Bell.frame Λ o q) ↔
    Lorentz.Vector.causallyUnrelated p q
```

### `PhysLibRelativity.SR.Bell.no_causal_path`

No future-directed lightlike or timelike path joins spacelike events.

```lean
theorem PhysLibRelativity.SR.Bell.no_causal_path {p q : PhysLibRelativity.SR.Bell.Event}
  (h : Lorentz.Vector.causallyUnrelated p q) : ¬Lorentz.Vector.causallyFollows p q
```

Hypotheses:

- `h : Lorentz.Vector.causallyUnrelated p q`

### `PhysLibRelativity.SR.Bell.Station`

Laboratory budget from setting generation through irreversible readout.
Station positions and both clocks may vary independently within the bounds.

```lean
structure PhysLibRelativity.SR.Bell.Station : Type
```

Definition:

```lean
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
```

### `PhysLibRelativity.SR.Bell.Station.earliest`

Earliest possible choice.

```lean
def PhysLibRelativity.SR.Bell.Station.earliest (a : PhysLibRelativity.SR.Bell.Station) : ℝ
```

Definition:

```lean
def earliest (a : Station) : ℝ := a.start - a.clock
```

### `PhysLibRelativity.SR.Bell.Station.latest`

Latest possible output.

```lean
def PhysLibRelativity.SR.Bell.Station.latest (a : PhysLibRelativity.SR.Bell.Station) : ℝ
```

Definition:

```lean
def latest (a : Station) : ℝ := a.start + a.clock + a.switching + a.readout
```

### `PhysLibRelativity.SR.Bell.Station.ordered`

The envelope is a nonempty time interval.

```lean
theorem PhysLibRelativity.SR.Bell.Station.ordered (a : PhysLibRelativity.SR.Bell.Station) :
  a.earliest ≤ a.latest
```

### `PhysLibRelativity.SR.Bell.Station.Contains`

Space and time constraints on any event during this measurement.

```lean
def PhysLibRelativity.SR.Bell.Station.Contains (a : PhysLibRelativity.SR.Bell.Station)
  (e : PhysLibRelativity.SR.Bell.Event) : Prop
```

Definition:

```lean
def Contains (a : Station) (e : Event) : Prop :=
  |axial e - a.centre| ≤ a.radius ∧ a.earliest ≤ time e ∧ time e ≤ a.latest
```

### `PhysLibRelativity.SR.Bell.Station.Covers`

The setting choice and output obey the clock, position and duration
bounds. The two durations are elapsed times in laboratory coordinates.

```lean
def PhysLibRelativity.SR.Bell.Station.Covers (a : PhysLibRelativity.SR.Bell.Station)
  (choice output : PhysLibRelativity.SR.Bell.Event) : Prop
```

Definition:

```lean
def Covers (a : Station) (choice output : Event) : Prop :=
  |axial choice - a.centre| ≤ a.radius ∧ |axial output - a.centre| ≤ a.radius ∧
  |time choice - a.start| ≤ a.clock ∧
  ∃ s r : ℝ, s ∈ Set.Icc 0 a.switching ∧ r ∈ Set.Icc 0 a.readout ∧
    time output = time choice + s + r
```

### `PhysLibRelativity.SR.Bell.Station.Covers.endpoints`

Both endpoints lie in the lab envelope.

```lean
theorem PhysLibRelativity.SR.Bell.Station.Covers.endpoints {a : PhysLibRelativity.SR.Bell.Station}
  {p q : PhysLibRelativity.SR.Bell.Event} (h : a.Covers p q) : a.Contains p ∧ a.Contains q
```

Hypotheses:

- `h : a.Covers p q`

### `PhysLibRelativity.SR.Bell.Station.lag`

Largest possible absolute time difference between the two regions.

```lean
def PhysLibRelativity.SR.Bell.Station.lag (a b : PhysLibRelativity.SR.Bell.Station) : ℝ
```

Definition:

```lean
def lag (a b : Station) : ℝ := max (a.latest - b.earliest) (b.latest - a.earliest)
```

### `PhysLibRelativity.SR.Bell.Station.gap`

Axial clearance of the two station regions, negative if they overlap.

```lean
def PhysLibRelativity.SR.Bell.Station.gap (a b : PhysLibRelativity.SR.Bell.Station) : ℝ
```

Definition:

```lean
def gap (a b : Station) : ℝ := |a.centre - b.centre| - a.radius - b.radius
```

### `PhysLibRelativity.SR.Bell.Station.Margin`

Positive slack after allowing for both clocks, both positional errors
and the worst switching and readout time on the remote side.

```lean
def PhysLibRelativity.SR.Bell.Station.Margin (a b : PhysLibRelativity.SR.Bell.Station) : Prop
```

Definition:

```lean
def Margin (a b : Station) : Prop := a.lag b < a.gap b
```

### `PhysLibRelativity.SR.Bell.Station.Margin.unrelated`

Any two events in the respective regions are spacelike separated.

```lean
theorem PhysLibRelativity.SR.Bell.Station.Margin.unrelated {a b : PhysLibRelativity.SR.Bell.Station}
  (h : a.Margin b) {p q : PhysLibRelativity.SR.Bell.Event} (hp : a.Contains p) (hq : b.Contains q) :
  Lorentz.Vector.causallyUnrelated p q
```

Hypotheses:

- `h : a.Margin b`
- `hp : a.Contains p`
- `hq : b.Contains q`

### `PhysLibRelativity.SR.Bell.Station.margin_iff`

**Exact worst-case test.** Spacelike separation holds throughout both
envelopes exactly when the lag is strictly smaller than the clearance.

```lean
theorem PhysLibRelativity.SR.Bell.Station.margin_iff (a b : PhysLibRelativity.SR.Bell.Station) :
  a.Margin b ↔
    ∀ (p q : PhysLibRelativity.SR.Bell.Event),
      a.Contains p → b.Contains q → Lorentz.Vector.causallyUnrelated p q
```
