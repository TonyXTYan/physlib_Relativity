# PhysLib_Relativity

Lean reference proofs for special and general relativity, separate from the
SRKit and GRKit Rust implementations. This is an independent companion,
not the upstream PhysLib project.

`lake build` with the pinned Lean toolchain checks the modules.
There are no external Lean dependencies in this starter.

- **SR:** exact discrete coordinate-gap bound for light reception, with the
  receiver-motion and light-front assumptions explicit. This does not
  substitute current rapidity for a bound on future motion.
- **GR:** planned first reference is outgoing radial null travel time in the
  Schwarzschild exterior; no GR theorem is claimed yet.

The [SRKit regression cases](https://github.com/TonyXTYan/SRKit/blob/00a704982cdaf3304dabd6390a28bd120387a10e/crates/srkit-core/tests/accelerated_reception.rs)
exercise the implementation, including an accelerating receiver. This Lean
starter proves a mathematical bound, not floating-point correctness or game
scheduling behavior.
