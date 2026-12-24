/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import Mathlib

/-!
# Challenge: Carleman Unique Continuation, Hidden-Face-Free Tiny-Patch & Unit-Collar Plane+Cap 3D Calderón
-/

set_option autoImplicit false
@[expose] public section

noncomputable section
namespace HiddenFaceFreePlaneCapCalderon3DChallenge
open MeasureTheory Metric Set Matrix
open scoped BigOperators RealInnerProductSpace

abbrev Rd (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev R3 := EuclideanSpace ℝ (Fin 3)
abbrev b3 : OrthonormalBasis (Fin 3) ℝ R3 := EuclideanSpace.basisFun (Fin 3) ℝ
abbrev AnisoMatR (d : ℕ) := Rd d → Matrix (Fin d) (Fin d) ℝ

def boxCoordEquiv {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d)) : (Fin d → ℝ) ≃ᵐ Rd d :=
  (MeasurableEquiv.toLp 2 (Fin d → ℝ)).trans b.repr.symm.toHomeomorph.toMeasurableEquiv
def boxCube (d : ℕ) (L : ℝ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun _ : Fin d => Set.Ioc (-L / 2) (L / 2)
def boxPoint {m : ℕ} (b : OrthonormalBasis (Fin (m + 1)) ℝ (Rd (m + 1))) (j : Fin (m + 1))
    (t : ℝ) (y : Fin m → ℝ) : Rd (m + 1) :=
  boxCoordEquiv b (j.insertNth t y)
def boxSetND {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d)) (L : ℝ) : Set (Rd d) :=
  {x : Rd d | ∀ j : Fin d, ⟪b j, x⟫ ∈ Set.Ioc (-L / 2) (L / 2)}
noncomputable def gradVec {d : ℕ} (u : Rd d → ℝ) (x : Rd d) : Fin d → ℝ :=
  fun i => fderiv ℝ u x (EuclideanSpace.single i 1)
def VanishesBoxBdryR (L : ℝ) (e : R3 → ℝ) : Prop :=
  ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
    e (boxPoint b3 j (L / 2) y) = 0 ∧ e (boxPoint b3 j (-L / 2) y) = 0

noncomputable abbrev μBox3 (L : ℝ) : Measure R3 := volume.restrict (boxSetND b3 L)
noncomputable abbrev H1Ambient (L : ℝ) := Lp (EuclideanSpace ℝ (Fin 4)) 2 (μBox3 L)

noncomputable def jet4 (u : R3 → ℝ) (x : R3) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 (fun k : Fin 4 => Fin.cases (u x) (fun j : Fin 3 => gradVec u x j) k)

def IsH1Jet (L : ℝ) (u : R3 → ℝ) (U : H1Ambient L) : Prop :=
  (U : R3 → EuclideanSpace ℝ (Fin 4)) =ᵐ[μBox3 L] jet4 u

def H1Box3 (L : ℝ) : Set (H1Ambient L) :=
  { U : H1Ambient L |
    ∀ (φ : R3 → ℝ), ContDiff ℝ 2 φ → VanishesBoxBdryR L φ → ∀ j : Fin 3,
      ∫ x, ((U x : EuclideanSpace ℝ (Fin 4)) 0 * gradVec φ x j +
            (U x : EuclideanSpace ℝ (Fin 4)) j.succ * φ x) ∂(μBox3 L) = 0 }

def H10Box3 (L : ℝ) : Set (H1Ambient L) :=
  closure { U : H1Ambient L |
    ∃ (e : R3 → ℝ), ContDiff ℝ 2 e ∧ VanishesBoxBdryR L e ∧ IsH1Jet L e U }

noncomputable def h1AnisoBilin (L : ℝ) (A : AnisoMatR 3) (U V : H1Ambient L) : ℝ :=
  ∫ x, dotProduct (fun i : Fin 3 => (U x : EuclideanSpace ℝ (Fin 4)) i.succ)
    ((A x).mulVec (fun j : Fin 3 => (V x : EuclideanSpace ℝ (Fin 4)) j.succ)) ∂(μBox3 L)

def IsWeakH1AnisoHarmonic (L : ℝ) (A : AnisoMatR 3) (U : H1Ambient L) : Prop :=
  U ∈ H1Box3 L ∧ ∀ E ∈ H10Box3 L, h1AnisoBilin L A U E = 0

noncomputable def isoMat3 (γ : R3 → ℝ) : AnisoMatR 3 :=
  fun x => γ x • (1 : Matrix (Fin 3) (Fin 3) ℝ)

def mkR3 (x y z : ℝ) : R3 := WithLp.toLp 2 ![x, y, z]
noncomputable def closedBox3 (L : ℝ) : Set R3 :=
  boxCoordEquiv b3 '' (Set.univ.pi fun _ : Fin 3 => Set.Icc (-L / 2) (L / 2))

def VanishesOnBdryOutside3D (L : ℝ) (U : Set R3) (φ : R3 → ℝ) : Prop :=
  ∀ (i : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
    (boxPoint b3 i (-L / 2) y ∉ U → φ (boxPoint b3 i (-L / 2) y) = 0) ∧
    (boxPoint b3 i (L / 2) y ∉ U → φ (boxPoint b3 i (L / 2) y) = 0)

def OpenFrontFace3D (L : ℝ) : Set R3 :=
  {x : R3 | x 0 = L / 2 ∧ |x 1| < L / 2 ∧ |x 2| < L / 2}

def HasWedgeCollar (L δ : ℝ) (γ : R3 → ℝ) : Prop :=
  ∀ x : R3, -L / 2 ≤ x 1 → -L / 2 ≤ x 2 →
    (L / 2 - δ ≤ |x 0| ∨ L / 2 - δ ≤ x 1 ∨ L / 2 - δ ≤ x 2) → γ x = 1

def HasEqualWeakH1PatchAnisoDtN (L : ℝ) (ΓD ΓN : Set R3) (A₁ A₂ : AnisoMatR 3) : Prop :=
  ∀ (g h : R3 → ℝ), ContDiff ℝ 2 g → ContDiff ℝ 2 h →
    VanishesOnBdryOutside3D L ΓD g → VanishesOnBdryOutside3D L ΓN h →
    ∀ (G H U₁ U₂ : H1Ambient L), IsH1Jet L g G → IsH1Jet L h H →
      IsWeakH1AnisoHarmonic L A₁ U₁ → U₁ - G ∈ H10Box3 L →
      IsWeakH1AnisoHarmonic L A₂ U₂ → U₂ - G ∈ H10Box3 L →
      h1AnisoBilin L A₁ U₁ H = h1AnisoBilin L A₂ U₂ H

def openCollar (L δ : ℝ) : Set R3 :=
  {z | z ∈ ball (0 : R3) L ∧ (L / 2 - δ < |z 0| ∨ L / 2 - δ < z 1 ∨ L / 2 - δ < z 2)}

noncomputable def capPole (ρ : ℝ) : R3 := EuclideanSpace.single 2 ρ
noncomputable def capPlaneLevel (ρ r : ℝ) : ℝ := ρ - r ^ 2 / (2 * ρ)
noncomputable def capShift (ρ r L b₀ : ℝ) : R3 := mkR3 b₀ (L / 2) (capPlaneLevel ρ r + L / 2)
noncomputable def capMap (ρ r L b₀ : ℝ) (z : R3) : R3 :=
  EuclideanGeometry.inversion (capPole ρ) r (z + capShift ρ r L b₀)
def cubeFaces (L : ℝ) : Set R3 :=
  {x | ∃ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L ∧
    (x = boxPoint b3 j (L / 2) y ∨ x = boxPoint b3 j (-L / 2) y)}
def capDomain (ρ r L b₀ : ℝ) : Set R3 := capMap ρ r L b₀ '' boxSetND b3 L
def capBoundary (ρ r L b₀ : ℝ) : Set R3 := capMap ρ r L b₀ '' cubeFaces L
def capFrontFace (ρ r L b₀ : ℝ) : Set R3 := capMap ρ r L b₀ '' OpenFrontFace3D L
noncomputable def capVarQuad (S Bd : Set R3) (γ g : R3 → ℝ) : ℝ :=
  sInf {E : ℝ | ∃ e : R3 → ℝ, ContDiff ℝ 2 e ∧ (∀ x ∈ Bd, e x = 0) ∧
    E = ∫ x in S, γ x * ⟪gradient (g + e) x, gradient (g + e) x⟫}
noncomputable def capVarPair (S Bd : Set R3) (γ g φ : R3 → ℝ) : ℝ :=
  (capVarQuad S Bd γ (g + φ) - capVarQuad S Bd γ (g - φ)) / 4

/-- **Carleman Unique Continuation for `Δw = q w` on `ℝ³`:**
for any open preconnected `Ω ⊆ ℝ³`, continuous `q` on `Ω`, and `w ∈ C²(ℝ³)` satisfying `Δw = q w`
on `Ω`, if `w` vanishes on an open ball `ball x₀ r ⊆ Ω` (`r > 0`), then `w = 0` everywhere on `Ω`. -/
theorem schrodinger_unique_continuation_3D {Ω : Set R3} (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    {w q : R3 → ℂ} (hw : ContDiff ℝ 2 w) (hq : ContinuousOn q Ω)
    (heq : ∀ x ∈ Ω, Laplacian.laplacian w x = q x * w x) {x₀ : R3} {r : ℝ} (hr : 0 < r)
    (hball : ball x₀ r ⊆ Ω) (hz : ∀ x ∈ ball x₀ r, w x = 0) :
    ∀ x ∈ Ω, w x = 0 := by
  sorry

/-- **Hidden-Face-Free Tiny-Patch 3D Calderón Uniqueness (No Hidden-Face Value or Derivative Conditions):**
for `C²` conductivities `γ₁, γ₂` bounded between `0 < c_min` and `C_max`, equal to `1` near the four
faces `{x 0 = ±L/2}`, `{x 1 = L/2}`, `{x 2 = L/2}` (`HasWedgeCollar L δ`), with NOTHING assumed
near or on the two hidden faces `{x 1 = -L/2}` and `{x 2 = -L/2}` (neither values nor normal
derivatives), equal weak `H¹(Q_L)` Dirichlet-to-Neumann pairings on two arbitrarily small, possibly
disjoint open patches `ΓD, ΓN` meeting `OpenFrontFace3D L` imply `γ₁ = γ₂` everywhere on `closedBox3 L`. -/
theorem tiny_patch_hidden_face_free_calderon_3D_H1
    {L δ c_min C_max : ℝ} (hL : 0 < L) (hδ : 0 < δ) (hδL : δ < L / 2) (hc_min : 0 < c_min)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁ : ContDiff ℝ 2 γ₁) (hγ₂ : ContDiff ℝ 2 γ₂)
    (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hcol₁ : HasWedgeCollar L δ γ₁) (hcol₂ : HasWedgeCollar L δ γ₂)
    {ΓD ΓN : Set R3} (hDo : IsOpen ΓD) (hNo : IsOpen ΓN)
    {pD pN : R3} (hpD : pD ∈ ΓD) (hpN : pN ∈ ΓN)
    (hpD' : pD ∈ OpenFrontFace3D L) (hpN' : pN ∈ OpenFrontFace3D L)
    (hdata : HasEqualWeakH1PatchAnisoDtN L ΓD ΓN (isoMat3 γ₁) (isoMat3 γ₂)) :
    ∀ x ∈ closedBox3 L, γ₁ x = γ₂ x := by
  sorry

/-- **Hidden Plane + Hidden Spherical Cap 3D Calderón Uniqueness With Standard `γ = 1` Collar
From Two Arbitrarily Small, Possibly Disjoint Open Patches (No Robin or Neumann Hidden Conditions):**
on the inverted curvilinear box `Ω = capDomain ρ r L b₀` (`r ≠ 0`, `L > 0`, `0 < δ < L/2`,
`2 L < |b₀|`) with hidden flat plane piece in `{x 1 = 0}` and hidden spherical cap in `{‖x‖ = |ρ|}`,
for positive `C²` conductivities `γ₁, γ₂` equal to `1` on `capMap ρ r L b₀ '' openCollar L δ` (with
NO value, Neumann, or Robin conditions on the hidden plane or cap), equal variational DtN pairings
`capVarPair` on two open patches `ΓD, ΓN` meeting `capFrontFace ρ r L b₀` imply `γ₁ = γ₂` on
`capMap ρ r L b₀ '' closedBox3 L` (covering both exterior `ρ > 0` and interior `ρ < 0` cases). -/
theorem plane_cap_unit_collar_tiny_patch_calderon_3D_H1 {ρ r L δ b₀ : ℝ} (hr : r ≠ 0) (hL : 0 < L)
    (hδ : 0 < δ) (hδL : δ < L / 2) (hb : 2 * L < |b₀|)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁ : ContDiff ℝ 2 γ₁) (hγ₂ : ContDiff ℝ 2 γ₂)
    (hpos₁ : ∀ x, 0 < γ₁ x) (hpos₂ : ∀ x, 0 < γ₂ x)
    (hcol₁ : ∀ z ∈ openCollar L δ, γ₁ (capMap ρ r L b₀ z) = 1)
    (hcol₂ : ∀ z ∈ openCollar L δ, γ₂ (capMap ρ r L b₀ z) = 1)
    {ΓD ΓN : Set R3} (hDo : IsOpen ΓD) (hNo : IsOpen ΓN) {xD xN : R3}
    (hxD : xD ∈ ΓD) (hxN : xN ∈ ΓN)
    (hxD' : xD ∈ capFrontFace ρ r L b₀) (hxN' : xN ∈ capFrontFace ρ r L b₀)
    (hdata : ∀ g φ : R3 → ℝ, ContDiff ℝ 2 g → ContDiff ℝ 2 φ →
      (∀ x ∈ capBoundary ρ r L b₀, x ∉ ΓD → g x = 0) →
      (∀ x ∈ capBoundary ρ r L b₀, x ∉ ΓN → φ x = 0) →
      capVarPair (capDomain ρ r L b₀) (capBoundary ρ r L b₀) γ₁ g φ =
        capVarPair (capDomain ρ r L b₀) (capBoundary ρ r L b₀) γ₂ g φ) :
    ∀ x ∈ capMap ρ r L b₀ '' closedBox3 L, γ₁ x = γ₂ x := by
  sorry

/-- **Interior Plane + Spherical Cap Containment & Non-Robin Unit-Collar Witness:**
for `ρ = -1`, `r = L = 1`, `δ = 1/4`, `b₀ = 3`, `capMap (-1) 1 1 3 '' closedBox3 1 ⊆ closedBall 0 1`,
and there exist a non-constant `C²` positive conductivity `γ` (`γ = 1` on the collar, `γ(M 0) = 2`)
violating the hidden-cap Robin condition `x · ∇γ = -γ` at a sphere point, together with disjoint
open patches `ΓD, ΓN` meeting `capFrontFace (-1) 1 1 3`. -/
theorem plane_cap_unit_collar_nonrobin_witness_3D :
    (capMap (-1) 1 1 3 '' closedBox3 1 ⊆ closedBall (0 : R3) 1) ∧
    ∃ (γ : R3 → ℝ) (ΓD ΓN : Set R3), ContDiff ℝ 2 γ ∧ (∀ x, 0 < γ x) ∧
      (∀ z ∈ openCollar 1 (1 / 4), γ (capMap (-1) 1 1 3 z) = 1) ∧
      γ (capMap (-1) 1 1 3 0) = 2 ∧
      (∃ x ∈ capMap (-1) 1 1 3 '' ball (0 : R3) 1, ‖x‖ = 1 ∧ fderiv ℝ γ x x ≠ -γ x) ∧
      IsOpen ΓD ∧ IsOpen ΓN ∧ Disjoint ΓD ΓN ∧
      (∃ xD ∈ ΓD, xD ∈ capFrontFace (-1) 1 1 3) ∧
      (∃ xN ∈ ΓN, xN ∈ capFrontFace (-1) 1 1 3) := by
  sorry

end HiddenFaceFreePlaneCapCalderon3DChallenge
end
