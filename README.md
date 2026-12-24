# Carleman Unique Continuation, Hidden-Face-Free Tiny-Patch & Unit-Collar Plane+Cap 3D Calderón (Lean 4.36.0)

Standalone, axiom-clean Lean 4.36.0 + Mathlib formalization removing hidden-face derivative and Robin assumptions from 3D partial-data Calderón uniqueness:

1. **`schrodinger_unique_continuation_3D`** — Radial polynomial-weight Carleman unique continuation for `Δw = q w` (`w ∈ C²`, `q` continuous) on any open preconnected `Ω ⊆ ℝ³`.
2. **`tiny_patch_hidden_face_free_calderon_3D_H1`** — Tiny-patch 3D Calderón uniqueness on `Q_L` from two arbitrarily small, possibly disjoint open patches `ΓD, ΓN` meeting the open front face, with `γ = 1` near the four remaining faces and NO value or normal-derivative assumptions on the two adjacent hidden faces `{x 1 = -L/2}` and `{x 2 = -L/2}`.
3. **`plane_cap_unit_collar_tiny_patch_calderon_3D_H1`** — Hidden-plane plus hidden-spherical-cap 3D Calderón uniqueness on `capDomain ρ r L b₀` from two arbitrarily small, possibly disjoint open patches on the measured face, with the standard physical collar `γ = 1` on `capMap ρ r L b₀ '' openCollar L δ` and NO Neumann or Robin condition on the hidden plane or spherical cap.
4. **`plane_cap_unit_collar_nonrobin_witness_3D`** — Explicit non-constant `C²` positive witness inside `closedBall 0 1` (`γ = 1` on the collar, `γ(M 0) = 2`) that violates the hidden-cap Robin condition `x · ∇γ = -γ`, together with disjoint open patches meeting `capFrontFace`.

## Verification

```bash
python3 check.py
lake build Palomar.Challenge
```
