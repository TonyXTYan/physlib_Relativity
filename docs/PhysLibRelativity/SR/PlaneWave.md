# A plane wave observed from a moving frame

Module `PhysLibRelativity.SR.PlaneWave`, source [`PhysLibRelativity/SR/PlaneWave.lean`](../../../PhysLibRelativity/SR/PlaneWave.lean).

We keep the speed of light c of Physlib's free space explicit. For angular
frequency ω and unit propagation direction s the contravariant wave vector is
K = (ω/c, (ω/c)s). Its Minkowski product with X = (ct,x) is the phase
ωt − (ω/c) x·s. Physlib's general plane-wave profile uses x·s − ct as
its argument. The profile need not itself be sinusoidal.

For a boost of signed speed βc along axis i, use the existing Doppler and
aberration results. These statements determine phase, frequency and the axial
direction cosine. No transformation of polarisation is assumed or inferred.

### `PhysLibRelativity.SR.PlaneWave.waveVector`

Contravariant vacuum wave vector in coordinates with x⁰ = ct.

```lean
def PhysLibRelativity.SR.PlaneWave.waveVector {d : ℕ} (F : Electromagnetism.FreeSpace) (ω : ℝ)
  (s : Space.Direction d) : Lorentz.Vector d
```

Definition:

```lean
noncomputable def waveVector : Lorentz.Vector d :=
  ⟨Sum.elim (fun _ => ω / (F.c : ℝ)) (fun j => s.unit j * (ω / (F.c : ℝ)))⟩
```

### `PhysLibRelativity.SR.PlaneWave.lightLike`

The wave vector is null by the unit length of the propagation direction.

```lean
theorem PhysLibRelativity.SR.PlaneWave.lightLike {d : ℕ} (F : Electromagnetism.FreeSpace) (ω : ℝ)
  (s : Space.Direction d) :
  (PhysLibRelativity.SR.PlaneWave.waveVector F ω s).causalCharacter =
    Lorentz.Vector.CausalCharacter.lightLike
```

### `PhysLibRelativity.SR.PlaneWave.phase`

The phase is invariant when both the wave vector and the event transform.
Its sign is the one used by Physlib's harmonic electric field.

```lean
theorem PhysLibRelativity.SR.PlaneWave.phase {d : ℕ} (F : Electromagnetism.FreeSpace) (ω : ℝ)
  (s : Space.Direction d) (Λ : ↑(LorentzGroup d)) (t : Time) (x : Space d) :
  (Lorentz.Vector.minkowskiProduct (Λ • PhysLibRelativity.SR.PlaneWave.waveVector F ω s))
      (Λ • (SpaceTime.toTimeAndSpace F.c).symm (t, x)) =
    ω * t.val - ω / F.c.val * inner ℝ x s.unit
```

### `PhysLibRelativity.SR.PlaneWave.electricField_eq_profile`

Recover Physlib's electric profile from the phase in any Lorentz frame.
A nonzero frequency sets the phase scale. The profile is arbitrary.

```lean
theorem PhysLibRelativity.SR.PlaneWave.electricField_eq_profile {d : ℕ} (F : Electromagnetism.FreeSpace)
  (ω : ℝ) (s : Space.Direction d) {A : Electromagnetism.ElectromagneticPotential d}
  (P : Electromagnetism.ElectromagneticPotential.IsPlaneWave F A s) (hω : ω ≠ 0)
  (Λ : ↑(LorentzGroup d)) (t : Time) (x : Space d) :
  Electromagnetism.ElectromagneticPotential.electricField F.c A t x =
    P.electricFunction
      (-F.c.val / ω *
        (Lorentz.Vector.minkowskiProduct (Λ • PhysLibRelativity.SR.PlaneWave.waveVector F ω s))
          (Λ • (SpaceTime.toTimeAndSpace F.c).symm (t, x)))
```

Hypotheses:

- `P : Electromagnetism.ElectromagneticPotential.IsPlaneWave F A s`
- `hω : ω ≠ 0`

### `PhysLibRelativity.SR.PlaneWave.boost_observables`

A positive-frequency wave stays future-directed and null after a subluminal boost.
The two measured quantities are cK'⁰ and K'ⁱ/K'⁰.

```lean
theorem PhysLibRelativity.SR.PlaneWave.boost_observables {d : ℕ} (F : Electromagnetism.FreeSpace) (ω : ℝ)
  (s : Space.Direction d) (i : Fin d) {β : ℝ} (hβ : |β| < 1) (hω : 0 < ω) :
  have K' := LorentzGroup.boost i β hβ • PhysLibRelativity.SR.PlaneWave.waveVector F ω s;
  K'.causalCharacter = Lorentz.Vector.CausalCharacter.lightLike ∧
    0 < K'.val (Sum.inl 0) ∧
      F.c.val * K'.val (Sum.inl 0) = LorentzGroup.γ β * (1 - β * s.unit.val i) * ω ∧
        K'.val (Sum.inr i) / K'.val (Sum.inl 0) = (s.unit.val i - β) / (1 - β * s.unit.val i)
```

Hypotheses:

- `hβ : |β| < 1`
- `hω : 0 < ω`

### `PhysLibRelativity.SR.PlaneWave.harmonic_electricField`

Physlib's harmonic solution along +x has precisely this invariant phase
when its wave number k is positive.

```lean
theorem PhysLibRelativity.SR.PlaneWave.harmonic_electricField {d : ℕ} (F : Electromagnetism.FreeSpace)
  (k : ℝ) (hk : 0 < k) (E₀ φ : Fin d → ℝ) (Λ : ↑(LorentzGroup (d + 1))) (t : Time)
  (x : Space (d + 1)) (i : Fin d) :
  (Electromagnetism.ElectromagneticPotential.electricField F.c
          (Electromagnetism.ElectromagneticPotential.harmonicWaveX F k E₀ φ) t x).ofLp
      i.succ =
    E₀ i *
      Real.cos
        ((Lorentz.Vector.minkowskiProduct
              (Λ •
                PhysLibRelativity.SR.PlaneWave.waveVector F (k * F.c.val)
                  { unit := Space.basis 0, norm := ⋯ }))
            (Λ • (SpaceTime.toTimeAndSpace F.c).symm (t, x)) +
          φ i)
```

Hypotheses:

- `hk : 0 < k`
