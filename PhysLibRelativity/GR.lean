/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-!
GR reference modules.

* `PhysLibRelativity.GR.LocalLight` gives the extreme radial rates on the local
  light cone, their Kerr specialisation and the speed of a coordinate observer.

* `PhysLibRelativity.GR.ShapiroDelay` differentiates the first-order one-way delay
  for moving endpoints.

* `PhysLibRelativity.GR.SchwarzschildRadialNull` : coordinate travel time of outgoing radial
  light rays in the Schwarzschild exterior, its flat limit, its divergence at the horizon, and
  the static-observer redshift ratio.

* `PhysLibRelativity.GR.SchwarzschildOrbits` : photon sphere, critical impact parameter,
  circular orbits, exact Kepler law, the ISCO and the marginally bound orbit.

* `PhysLibRelativity.GR.RadialRay` : light rays on a finite stretch of affine parameter: existence from every
  start, uniqueness, and the continuation to a maximal ray, which can only end at `r = 0`.

* `PhysLibRelativity.GR.RayFate` : whether a light ray escapes or falls in, followed in time.

* `PhysLibRelativity.GR.PhyslibSchwarzschild` : the radial equations above derived from Physlib's
  `schwarzschild M` metric components (PhyslibAlpha, proved Ricci-flat there).
-/
