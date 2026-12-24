# SR

Module `PhysLibRelativity.SR`, source [`PhysLibRelativity/SR.lean`](../../PhysLibRelativity/SR.lean).

### `PhysLibRelativity.SR.coordinateGapBound`

In exact common length units, a receiver and a light front can close at
most twice the light-travel distance over an interval. The motion hypothesis
comes from the triangle inequality plus a receiver speed cap of c. The reach
hypothesis says the light front has reached the receiver by the end. No
constant-velocity assumption is used.

```lean
theorem PhysLibRelativity.SR.coordinateGapBound
  (initialDistance finalDistance initialLightReach lightAdvance : ℕ)
  (motion : initialDistance ≤ finalDistance + lightAdvance)
  (reached : finalDistance ≤ initialLightReach + lightAdvance) :
  initialDistance - initialLightReach ≤ 2 * lightAdvance
```

Hypotheses:

- `motion : initialDistance ≤ finalDistance + lightAdvance`
- `reached : finalDistance ≤ initialLightReach + lightAdvance`

### `PhysLibRelativity.SR.notReachedOfTooLittleAdvance`

The corresponding discrete early-rejection rule. Equality is deliberately
not rejected. This is a mathematical specification, not a proof of Rust
overflow behaviour or of a worker's wall-clock budget.

```lean
theorem PhysLibRelativity.SR.notReachedOfTooLittleAdvance
  (initialDistance finalDistance initialLightReach lightAdvance : ℕ)
  (motion : initialDistance ≤ finalDistance + lightAdvance)
  (early : 2 * lightAdvance < initialDistance - initialLightReach) :
  ¬finalDistance ≤ initialLightReach + lightAdvance
```

Hypotheses:

- `motion : initialDistance ≤ finalDistance + lightAdvance`
- `early : 2 * lightAdvance < initialDistance - initialLightReach`
