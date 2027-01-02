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

### `PhysLibRelativity.SR.RetardedTime.arrival_dist_bounds`

In light-travel units a bound on displacement gives both bounds on the
change in arrival time. Only this pair of events needs to satisfy the bound.

```lean
theorem PhysLibRelativity.SR.RetardedTime.arrival_dist_bounds.{u_1} {E : Type u_1} [MetricSpace E]
  {x : ℝ → E} {s t β : ℝ} (h : dist (x s) (x t) ≤ β * |s - t|) (p : E) :
  (1 - β) * |s - t| ≤ |s + dist (x s) p - (t + dist (x t) p)| ∧
    |s + dist (x s) p - (t + dist (x t) p)| ≤ (1 + β) * |s - t|
```

Hypotheses:

- `h : dist (x s) (x t) ≤ β * |s - t|`

### `PhysLibRelativity.SR.RetardedTime.emission_error`

If the reported arrival residual `r` is accurate to `δ`, an emission time
estimate `s` differs from a solution `t` by at most `(|r| + δ) / (1 - β)`.
This requires a quantitative speed bound below one. No estimate of `δ`
for a particular measurement or computation is assumed implicitly.

```lean
theorem PhysLibRelativity.SR.RetardedTime.emission_error.{u_1} {E : Type u_1} [MetricSpace E] {x : ℝ → E}
  {s t β T r «δ» : ℝ} {p : E} (hβ : β < 1) (h : dist (x s) (x t) ≤ β * |s - t|)
  (ht : t + dist (x t) p = T) (hr : |s + dist (x s) p - T - r| ≤ «δ») :
  |s - t| ≤ (|r| + «δ») / (1 - β)
```

Hypotheses:

- `hβ : β < 1`
- `h : dist (x s) (x t) ≤ β * |s - t|`
- `ht : t + dist (x t) p = T`
- `hr : |s + dist (x s) p - T - r| ≤ «δ»`

### `PhysLibRelativity.SR.RetardedTime.emission_error_of_estimates`

The error budget may be split between estimated positions of the source and
receiver, the reception time and the residual computed from those estimates.
The candidate emission time `s` is fixed throughout. The four allowances must
be supplied in light-travel units.

```lean
theorem PhysLibRelativity.SR.RetardedTime.emission_error_of_estimates.{u_1} {E : Type u_1} [MetricSpace E]
  {x : ℝ → E} {s t β T U r «δ» εₓ εₚ εₜ : ℝ} {p z q : E} (hβ : β < 1)
  (h : dist (x s) (x t) ≤ β * |s - t|) (ht : t + dist (x t) p = T) (hz : dist (x s) z ≤ εₓ)
  (hq : dist p q ≤ εₚ) (hu : |T - U| ≤ εₜ) (hr : |s + dist z q - U - r| ≤ «δ») :
  |s - t| ≤ (|r| + (εₓ + εₚ + εₜ + «δ»)) / (1 - β)
```

Hypotheses:

- `hβ : β < 1`
- `h : dist (x s) (x t) ≤ β * |s - t|`
- `ht : t + dist (x t) p = T`
- `hz : dist (x s) z ≤ εₓ`
- `hq : dist p q ≤ εₚ`
- `hu : |T - U| ≤ εₜ`
- `hr : |s + dist z q - U - r| ≤ «δ»`

### `PhysLibRelativity.SR.RetardedTime.arrival_lower_sharp`

The lower factor is attained by moving directly towards the receiver.
The source is at `β` at time zero and reaches the origin at time one.

```lean
theorem PhysLibRelativity.SR.RetardedTime.arrival_lower_sharp {β : ℝ} (h₀ : 0 ≤ β) (h₁ : β < 1) :
  ∃ y,
    (∀ (s t : ℝ), dist (y s) (y t) ≤ β * |s - t|) ∧ |1 + dist (y 1) 0 - (0 + dist (y 0) 0)| = 1 - β
```

Hypotheses:

- `h₀ : 0 ≤ β`
- `h₁ : β < 1`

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

### `PhysLibRelativity.SR.RetardedTime.emission_dist_le`

A uniform speed bound controls how much the emission time can change
when the reception time is perturbed, even at a turn of the source.

```lean
theorem PhysLibRelativity.SR.RetardedTime.emission_dist_le.{u_1} {E : Type u_1} [MetricSpace E] {x : ℝ → E}
  {c : E} {R : ℝ} (hx : PhysLibRelativity.SR.RetardedTime.Subluminal x)
  (hb : ∀ (t : ℝ), dist (x t) c ≤ R) {β : ℝ} (hβ : β < 1)
  (hv : ∀ (s t : ℝ), dist (x s) (x t) ≤ β * |s - t|) (p : E) (S T : ℝ) :
  |PhysLibRelativity.SR.RetardedTime.emission hx hb p S -
        PhysLibRelativity.SR.RetardedTime.emission hx hb p T| ≤
    |S - T| / (1 - β)
```

Hypotheses:

- `hx : PhysLibRelativity.SR.RetardedTime.Subluminal x`
- `hb : ∀ (t : ℝ), dist (x t) c ≤ R`
- `hβ : β < 1`
- `hv : ∀ (s t : ℝ), dist (x s) (x t) ≤ β * |s - t|`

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
