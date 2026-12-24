/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lean

namespace PhysLibRelativity.SR

/-- In exact common length units, a receiver and a light front can close at
most twice the light-travel distance over an interval. The motion hypothesis
comes from the triangle inequality plus a receiver speed cap of c. The reach
hypothesis says the light front has reached the receiver by the end. No
constant-velocity assumption is used. -/
theorem coordinateGapBound
    (initialDistance finalDistance initialLightReach lightAdvance : Nat)
    (motion : initialDistance ≤ finalDistance + lightAdvance)
    (reached : finalDistance ≤ initialLightReach + lightAdvance) :
    initialDistance - initialLightReach ≤ 2 * lightAdvance := by
  omega

/-- The corresponding discrete early-rejection rule. Equality is deliberately
not rejected. This is a mathematical specification, not a proof of Rust
overflow behaviour or of a worker's wall-clock budget. -/
theorem notReachedOfTooLittleAdvance
    (initialDistance finalDistance initialLightReach lightAdvance : Nat)
    (motion : initialDistance ≤ finalDistance + lightAdvance)
    (early : 2 * lightAdvance < initialDistance - initialLightReach) :
    ¬ finalDistance ≤ initialLightReach + lightAdvance := by
  intro reached
  exact (Nat.not_lt_of_ge
    (coordinateGapBound _ _ _ _ motion reached)) early

example : ¬ 751 ≤ 750 :=
  notReachedOfTooLittleAdvance 1501 751 0 750 (by decide) (by decide)

end PhysLibRelativity.SR
