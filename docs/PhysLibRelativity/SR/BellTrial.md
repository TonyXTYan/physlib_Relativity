# Event-ready trials at two stations

Module `PhysLibRelativity.SR.BellTrial`, source [`PhysLibRelativity/SR/BellTrial.lean`](../../../PhysLibRelativity/SR/BellTrial.lean).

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

### `PhysLibRelativity.SR.Bell.Trial`

The seven events of one trial in the laboratory frame.

```lean
structure PhysLibRelativity.SR.Bell.Trial : Type
```

Definition:

```lean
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
```

### `PhysLibRelativity.SR.Bell.Trial.Ready`

Herald, receipt, choice and outcome are causally ordered on both arms.

```lean
def PhysLibRelativity.SR.Bell.Trial.Ready (t : PhysLibRelativity.SR.Bell.Trial) : Prop
```

Definition:

```lean
def Ready (t : Trial) : Prop :=
  (Before t.herald t.notifyA ∧ Before t.notifyA t.chooseA ∧ Before t.chooseA t.outA) ∧
  (Before t.herald t.notifyB ∧ Before t.notifyB t.chooseB ∧ Before t.chooseB t.outB)
```

### `PhysLibRelativity.SR.Bell.Trial.Separated`

Both station choices are spacelike separated from the opposite output.

```lean
def PhysLibRelativity.SR.Bell.Trial.Separated (t : PhysLibRelativity.SR.Bell.Trial) : Prop
```

Definition:

```lean
def Separated (t : Trial) : Prop :=
  Vector.causallyUnrelated t.chooseA t.outB ∧ Vector.causallyUnrelated t.chooseB t.outA
```

### `PhysLibRelativity.SR.Bell.Trial.Ready.herald_lt_chooseA`

The herald precedes Alice's setting generation.

```lean
theorem PhysLibRelativity.SR.Bell.Trial.Ready.herald_lt_chooseA {t : PhysLibRelativity.SR.Bell.Trial}
  (h : t.Ready) : PhysLibRelativity.SR.Bell.time t.herald < PhysLibRelativity.SR.Bell.time t.chooseA
```

Hypotheses:

- `h : t.Ready`

### `PhysLibRelativity.SR.Bell.Trial.Ready.herald_lt_chooseB`

The herald precedes Bob's setting generation.

```lean
theorem PhysLibRelativity.SR.Bell.Trial.Ready.herald_lt_chooseB {t : PhysLibRelativity.SR.Bell.Trial}
  (h : t.Ready) : PhysLibRelativity.SR.Bell.time t.herald < PhysLibRelativity.SR.Bell.time t.chooseB
```

Hypotheses:

- `h : t.Ready`

### `PhysLibRelativity.SR.Bell.Trial.Ready.herald_lt_outA`

The herald precedes Alice's final record.

```lean
theorem PhysLibRelativity.SR.Bell.Trial.Ready.herald_lt_outA {t : PhysLibRelativity.SR.Bell.Trial}
  (h : t.Ready) : PhysLibRelativity.SR.Bell.time t.herald < PhysLibRelativity.SR.Bell.time t.outA
```

Hypotheses:

- `h : t.Ready`

### `PhysLibRelativity.SR.Bell.Trial.Ready.herald_lt_outB`

The herald precedes Bob's final record.

```lean
theorem PhysLibRelativity.SR.Bell.Trial.Ready.herald_lt_outB {t : PhysLibRelativity.SR.Bell.Trial}
  (h : t.Ready) : PhysLibRelativity.SR.Bell.time t.herald < PhysLibRelativity.SR.Bell.time t.outB
```

Hypotheses:

- `h : t.Ready`

### `PhysLibRelativity.SR.Bell.Trial.separated_of_margin`

Turn worst-case timing and positioning data into the two spacelike
separations required for a trial.

```lean
theorem PhysLibRelativity.SR.Bell.Trial.separated_of_margin {t : PhysLibRelativity.SR.Bell.Trial}
  {a b : PhysLibRelativity.SR.Bell.Station} (h : a.Margin b) (ha : a.Covers t.chooseA t.outA)
  (hb : b.Covers t.chooseB t.outB) : t.Separated
```

Hypotheses:

- `h : a.Margin b`
- `ha : a.Covers t.chooseA t.outA`
- `hb : b.Covers t.chooseB t.outB`

### `PhysLibRelativity.SR.Bell.Trial.reframe`

Apply the same Lorentz transformation and translation to all seven events.

```lean
def PhysLibRelativity.SR.Bell.Trial.reframe (t : PhysLibRelativity.SR.Bell.Trial)
  (Λ : ↑(LorentzGroup 3)) (o : PhysLibRelativity.SR.Bell.Event) : PhysLibRelativity.SR.Bell.Trial
```

Definition:

```lean
def reframe (t : Trial) (Λ : LorentzGroup 3) (o : Event) : Trial :=
  ⟨frame Λ o t.herald, frame Λ o t.notifyA, frame Λ o t.notifyB,
    frame Λ o t.chooseA, frame Λ o t.chooseB, frame Λ o t.outA, frame Λ o t.outB⟩
```

### `PhysLibRelativity.SR.Bell.Trial.reframe_separated_iff`

Separation is a frame-independent conclusion. This result requires no
assumption that the frame change preserves the orientation of time.

```lean
theorem PhysLibRelativity.SR.Bell.Trial.reframe_separated_iff (t : PhysLibRelativity.SR.Bell.Trial)
  (Λ : ↑(LorentzGroup 3)) (o : PhysLibRelativity.SR.Bell.Event) :
  (t.reframe Λ o).Separated ↔ t.Separated
```

### `PhysLibRelativity.SR.Bell.Trial.Separated.no_influence`

An influence following a lightlike or timelike future path cannot
connect a setting choice to the opposite outcome.

```lean
theorem PhysLibRelativity.SR.Bell.Trial.Separated.no_influence {t : PhysLibRelativity.SR.Bell.Trial}
  (h : t.Separated)
  {influences : PhysLibRelativity.SR.Bell.Event → PhysLibRelativity.SR.Bell.Event → Prop}
  (causal :
    ∀ (p q : PhysLibRelativity.SR.Bell.Event),
      influences p q → Lorentz.Vector.causallyFollows p q) :
  ¬influences t.chooseA t.outB ∧ ¬influences t.chooseB t.outA
```

Hypotheses:

- `h : t.Separated`
- `causal : ∀ (p q : PhysLibRelativity.SR.Bell.Event), influences p q → Lorentz.Vector.causallyFollows p q`

### `PhysLibRelativity.SR.Bell.Trial.Separated.remote_independent`

Given potential outputs at a fixed hidden state, assume that varying
a remote setting can change an output only along a causal path. Then the
output is unchanged if that remote setting is fixed to false.

```lean
theorem PhysLibRelativity.SR.Bell.Trial.Separated.remote_independent.{u_1, u_2}
  {t : PhysLibRelativity.SR.Bell.Trial} {α : Type u_1} {β : Type u_2} (h : t.Separated)
  (A : Bool → Bool → α) (B : Bool → Bool → β)
  (ha : ∀ (x y y' : Bool), A x y ≠ A x y' → Lorentz.Vector.causallyFollows t.chooseB t.outA)
  (hb : ∀ (x x' y : Bool), B x y ≠ B x' y → Lorentz.Vector.causallyFollows t.chooseA t.outB)
  (x y : Bool) : A x y = A x false ∧ B x y = B false y
```

Hypotheses:

- `h : t.Separated`
- `ha : ∀ (x y y' : Bool), A x y ≠ A x y' → Lorentz.Vector.causallyFollows t.chooseB t.outA`
- `hb : ∀ (x x' y : Bool), B x y ≠ B x' y → Lorentz.Vector.causallyFollows t.chooseA t.outB`

### `PhysLibRelativity.SR.Bell.Trial.Separated.local_tables`

The two response tables reduce to one local setting each under the
same causal assumption. Consistency across different possible settings
is assumed through the existence of A and B at a fixed hidden state.

```lean
theorem PhysLibRelativity.SR.Bell.Trial.Separated.local_tables.{u_1, u_2}
  {t : PhysLibRelativity.SR.Bell.Trial} {α : Type u_1} {β : Type u_2} (h : t.Separated)
  (A : Bool → Bool → α) (B : Bool → Bool → β)
  (ha : ∀ (x y y' : Bool), A x y ≠ A x y' → Lorentz.Vector.causallyFollows t.chooseB t.outA)
  (hb : ∀ (x x' y : Bool), B x y ≠ B x' y → Lorentz.Vector.causallyFollows t.chooseA t.outB) :
  ∃ a b, ∀ (x y : Bool), A x y = a x ∧ B x y = b y
```

Hypotheses:

- `h : t.Separated`
- `ha : ∀ (x y y' : Bool), A x y ≠ A x y' → Lorentz.Vector.causallyFollows t.chooseB t.outA`
- `hb : ∀ (x x' y : Bool), B x y ≠ B x' y → Lorentz.Vector.causallyFollows t.chooseA t.outB`

### `PhysLibRelativity.SR.Bell.Schedule`

A sequence of separated event-ready trials without overlapping
laboratory windows. No independence of trials is imposed.

```lean
structure PhysLibRelativity.SR.Bell.Schedule : Type
```

Definition:

```lean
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
```

### `PhysLibRelativity.SR.Bell.Schedule.herald_strictMono`

Herald times strictly increase with the trial number.

```lean
theorem PhysLibRelativity.SR.Bell.Schedule.herald_strictMono (s : PhysLibRelativity.SR.Bell.Schedule) :
  StrictMono fun n => PhysLibRelativity.SR.Bell.time (s.trial n).herald
```

### `PhysLibRelativity.SR.Bell.Schedule.herald_injective`

Each herald time identifies a unique trial index.

```lean
theorem PhysLibRelativity.SR.Bell.Schedule.herald_injective (s : PhysLibRelativity.SR.Bell.Schedule) :
  Function.Injective fun n => PhysLibRelativity.SR.Bell.time (s.trial n).herald
```

### `PhysLibRelativity.SR.Bell.Schedule.window`

The closed laboratory interval from emission to the last readout.

```lean
def PhysLibRelativity.SR.Bell.Schedule.window (s : PhysLibRelativity.SR.Bell.Schedule) (n : ℕ) : Set ℝ
```

Definition:

```lean
def window (s : Schedule) (n : ℕ) : Set ℝ :=
  Set.Icc (time (s.trial n).herald) (max (time (s.trial n).outA) (time (s.trial n).outB))
```

### `PhysLibRelativity.SR.Bell.Schedule.window_unique`

A laboratory time inside a trial cannot lie in another trial.

```lean
theorem PhysLibRelativity.SR.Bell.Schedule.window_unique (s : PhysLibRelativity.SR.Bell.Schedule) {i j : ℕ}
  {r : ℝ} (hi : r ∈ s.window i) (hj : r ∈ s.window j) : i = j
```

Hypotheses:

- `hi : r ∈ s.window i`
- `hj : r ∈ s.window j`
