# Retarded time for a bounded source

Module `PhysLibRelativity.SR.RetardedTime`, source [`PhysLibRelativity/SR/RetardedTime.lean`](../../../PhysLibRelativity/SR/RetardedTime.lean).

In units with `c = 1`, a signal emitted at time `t` arrives at the fixed receiver `p` at
`t + dist (x t) p`. In a real normed space the distance is `‖x t - p‖`. Only the metric
is needed. Strictly timelike separation of every pair of source events implies continuity
and uniqueness. Confinement to a ball ensures existence for every reception time.

### `PhysLibRelativity.SR.RetardedTime.Subluminal`

Every displacement takes strictly longer than light would take to cover it.

```lean
def PhysLibRelativity.SR.RetardedTime.Subluminal.{u_1} {E : Type u_1} [MetricSpace E] (x : ℝ → E) : Prop
```

Definition:

```lean
def Subluminal (x : ℝ → E) : Prop :=
  ∀ s t : ℝ, s < t → dist (x s) (x t) < t - s
```

### `PhysLibRelativity.SR.RetardedTime.Subluminal.continuous`

No differentiability or uniform speed bound strictly below one is required.

```lean
theorem PhysLibRelativity.SR.RetardedTime.Subluminal.continuous.{u_1} {E : Type u_1} [MetricSpace E]
  {x : ℝ → E} (hx : PhysLibRelativity.SR.RetardedTime.Subluminal x) : Continuous x
```

Hypotheses:

- `hx : PhysLibRelativity.SR.RetardedTime.Subluminal x`

### `PhysLibRelativity.SR.RetardedTime.arrival_strictMono`

A fixed receiver sees emissions in their original order.

```lean
theorem PhysLibRelativity.SR.RetardedTime.arrival_strictMono.{u_1} {E : Type u_1} [MetricSpace E]
  {x : ℝ → E} (hx : PhysLibRelativity.SR.RetardedTime.Subluminal x) (p : E) :
  StrictMono fun t => t + dist (x t) p
```

Hypotheses:

- `hx : PhysLibRelativity.SR.RetardedTime.Subluminal x`

### `PhysLibRelativity.SR.RetardedTime.existsUnique`

Every reception time has a unique emission time for a bounded subluminal source.

```lean
theorem PhysLibRelativity.SR.RetardedTime.existsUnique.{u_1} {E : Type u_1} [MetricSpace E] {x : ℝ → E}
  {c : E} {R : ℝ} (hx : PhysLibRelativity.SR.RetardedTime.Subluminal x)
  (hb : ∀ (t : ℝ), dist (x t) c ≤ R) (p : E) (T : ℝ) : ∃! t, t + dist (x t) p = T
```

Hypotheses:

- `hx : PhysLibRelativity.SR.RetardedTime.Subluminal x`
- `hb : ∀ (t : ℝ), dist (x t) c ≤ R`

### `PhysLibRelativity.SR.RetardedTime.emission`

The retarded time at receiver `p` for reception time `T`.

```lean
def PhysLibRelativity.SR.RetardedTime.emission.{u_1} {E : Type u_1} [MetricSpace E] {x : ℝ → E} {c : E}
  {R : ℝ} (hx : PhysLibRelativity.SR.RetardedTime.Subluminal x) (hb : ∀ (t : ℝ), dist (x t) c ≤ R)
  (p : E) (T : ℝ) : ℝ
```

Definition:

```lean
noncomputable def emission (p : E) (T : ℝ) : ℝ :=
  (existsUnique hx hb p T).exists.choose
```

### `PhysLibRelativity.SR.RetardedTime.emission_spec`

Emission time plus the light travel time equals the reception time.

```lean
theorem PhysLibRelativity.SR.RetardedTime.emission_spec.{u_1} {E : Type u_1} [MetricSpace E] {x : ℝ → E}
  {c : E} {R : ℝ} (hx : PhysLibRelativity.SR.RetardedTime.Subluminal x)
  (hb : ∀ (t : ℝ), dist (x t) c ≤ R) (p : E) (T : ℝ) :
  PhysLibRelativity.SR.RetardedTime.emission hx hb p T +
      dist (x (PhysLibRelativity.SR.RetardedTime.emission hx hb p T)) p =
    T
```

Hypotheses:

- `hx : PhysLibRelativity.SR.RetardedTime.Subluminal x`
- `hb : ∀ (t : ℝ), dist (x t) c ≤ R`

### `PhysLibRelativity.SR.RetardedTime.emission_bound`

Replacing the source by the centre of its enclosing ball changes the retarded time
by at most the radius. A stationary source on the boundary can attain equality.

```lean
theorem PhysLibRelativity.SR.RetardedTime.emission_bound.{u_1} {E : Type u_1} [MetricSpace E] {x : ℝ → E}
  {c : E} {R : ℝ} (hx : PhysLibRelativity.SR.RetardedTime.Subluminal x)
  (hb : ∀ (t : ℝ), dist (x t) c ≤ R) (p : E) (T : ℝ) :
  |PhysLibRelativity.SR.RetardedTime.emission hx hb p T - (T - dist c p)| ≤ R
```

Hypotheses:

- `hx : PhysLibRelativity.SR.RetardedTime.Subluminal x`
- `hb : ∀ (t : ℝ), dist (x t) c ≤ R`

### `PhysLibRelativity.SR.RetardedTime.emission_add_period`

Shifting reception by one source period shifts emission by the same amount.

```lean
theorem PhysLibRelativity.SR.RetardedTime.emission_add_period.{u_1} {E : Type u_1} [MetricSpace E]
  {x : ℝ → E} {c : E} {R : ℝ} (hx : PhysLibRelativity.SR.RetardedTime.Subluminal x)
  (hb : ∀ (t : ℝ), dist (x t) c ≤ R) {P : ℝ} (hP : Function.Periodic x P) (p : E) (T : ℝ) :
  PhysLibRelativity.SR.RetardedTime.emission hx hb p (T + P) =
    PhysLibRelativity.SR.RetardedTime.emission hx hb p T + P
```

Hypotheses:

- `hx : PhysLibRelativity.SR.RetardedTime.Subluminal x`
- `hb : ∀ (t : ℝ), dist (x t) c ≤ R`
- `hP : Function.Periodic x P`

### `PhysLibRelativity.SR.RetardedTime.delay_periodic`

The light travel time inherits every period of the source.

```lean
theorem PhysLibRelativity.SR.RetardedTime.delay_periodic.{u_1} {E : Type u_1} [MetricSpace E] {x : ℝ → E}
  {c : E} {R : ℝ} (hx : PhysLibRelativity.SR.RetardedTime.Subluminal x)
  (hb : ∀ (t : ℝ), dist (x t) c ≤ R) {P : ℝ} (hP : Function.Periodic x P) (p : E) :
  Function.Periodic (fun T => T - PhysLibRelativity.SR.RetardedTime.emission hx hb p T) P
```

Hypotheses:

- `hx : PhysLibRelativity.SR.RetardedTime.Subluminal x`
- `hb : ∀ (t : ℝ), dist (x t) c ≤ R`
- `hP : Function.Periodic x P`

### `PhysLibRelativity.SR.RetardedTime.emission_bound_sharp`

Sharpness on the real line with both centre and receiver at the origin.

```lean
theorem PhysLibRelativity.SR.RetardedTime.emission_bound_sharp (r T : ℝ) (hr : 0 ≤ r) :
  ∃ y,
    ∃ (hy : PhysLibRelativity.SR.RetardedTime.Subluminal y) (hb' : ∀ (t : ℝ), dist (y t) 0 ≤ r),
      |PhysLibRelativity.SR.RetardedTime.emission hy hb' 0 T - (T - dist 0 0)| = r
```

Hypotheses:

- `hr : 0 ≤ r`
