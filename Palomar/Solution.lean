/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import Mathlib
public import HiddenFaceFreePlaneCapCalderon3D

/-!
# Solution: Carleman Unique Continuation, Hidden-Face-Free Tiny-Patch & Unit-Collar Plane+Cap 3D Calderón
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

section H1Bridge

private lemma inner_vec_ibpTestVec (v : EuclideanSpace ℝ (Fin 4))
    (φ : MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering.R3 → ℝ) (j : Fin 3)
    (x : MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering.R3) :
    ⟪v, MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.ibpTestVec φ j x⟫ =
      v 0 * MathlibExt.Analysis.Scattering.AnisotropicCalderon3D.gradVec φ x j +
      v j.succ * φ x := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  have h1 : (1 : Fin 4) = Fin.succ 0 := rfl
  have h2 : (2 : Fin 4) = Fin.succ 1 := rfl
  have h3 : (3 : Fin 4) = Fin.succ 2 := rfl
  simp only [star_trivial, dotProduct, Fin.sum_univ_four,
    MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.ibpTestVec, WithLp.ofLp_toLp, h1, h2, h3]
  fin_cases j <;> simp [Fin.succ] <;> ring

private lemma inner_ibpTestLp_eq (L : ℝ)
    (U : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L)
    (φ : MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering.R3 → ℝ)
    (hφ : ContDiff ℝ 2 φ) (j : Fin 3) :
    ⟪U, MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.ibpTestLp L φ
          (hφ.of_le (by norm_num)) j⟫ =
      ∫ x, ((U x : EuclideanSpace ℝ (Fin 4)) 0 *
            MathlibExt.Analysis.Scattering.AnisotropicCalderon3D.gradVec φ x j +
            (U x : EuclideanSpace ℝ (Fin 4)) j.succ * φ x)
        ∂(MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.μBox3 L) := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.memLp_two_μBox3_of_continuous L
    (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.continuous_ibpTestVec
      (hφ.of_le (by norm_num)) j)).coeFn_toLp] with x hx
  dsimp only [MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.ibpTestLp]
  rw [hx, inner_vec_ibpTestVec]

private lemma mem_H1Box3_iff (L : ℝ) (U : H1Ambient L) :
    U ∈ H1Box3 L ↔ U ∈ MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L := by
  let U' : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L := U
  constructor
  · intro hU φ hφ hb j
    exact (inner_ibpTestLp_eq L U' φ hφ j).trans (hU φ hφ hb j)
  · intro hU φ hφ hb j
    exact (inner_ibpTestLp_eq L U' φ hφ j).symm.trans (hU φ hφ hb j)

private lemma isH1Jet_embH1 {L : ℝ} (hL : 0 < L) {u : R3 → ℝ} (hu : ContDiff ℝ 1 u) :
    IsH1Jet L u (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL u hu).1 :=
  (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.memLp_two_μBox3_of_continuous L
    (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.continuous_jet4 hu)).coeFn_toLp

private lemma eq_embH1_of_isH1Jet {L : ℝ} (hL : 0 < L) {u : R3 → ℝ} (hu : ContDiff ℝ 1 u)
    {U : H1Ambient L} (hU : IsH1Jet L u U) :
    U = (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL u hu).1 :=
  Lp.ext (hU.trans (isH1Jet_embH1 hL hu).symm)

private lemma mem_closure_ext_h10Pre_iff {L : ℝ} (hL : 0 < L)
    (U : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L) :
    U ∈ closure (Subtype.val '' (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
        Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L))) ↔
      ∃ hU : U ∈ MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L,
        (⟨U, hU⟩ : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L) ∈
          MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H10Box3 L hL := by
  have hcl : closure (Subtype.val '' (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
        Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L))) =
      Subtype.val '' closure (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
        Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L)) := by
    apply Set.Subset.antisymm
    · have hclosed_img : IsClosed (Subtype.val '' closure
          (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
            Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L))) := by
        obtain ⟨t, ht_closed, ht_eq⟩ := isClosed_induced_iff.mp
          (isClosed_closure (s := (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
            Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L))))
        have himg_eq : Subtype.val '' closure
            (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
              Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L)) =
            t ∩ (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L :
              Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L)) := by
          rw [← ht_eq]
          ext x
          constructor
          · rintro ⟨⟨y, hy⟩, hyt, rfl⟩; exact ⟨hyt, hy⟩
          · rintro ⟨hxt, hx⟩; exact ⟨⟨x, hx⟩, hxt, rfl⟩
        rw [himg_eq]
        exact ht_closed.inter (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.isClosed_H1Box3 L)
      exact hclosed_img.closure_subset_iff.mpr (Set.image_mono subset_closure)
    · exact image_closure_subset_closure_image continuous_subtype_val
  rw [hcl]
  constructor
  · rintro ⟨⟨V, hV⟩, hmem, rfl⟩; exact ⟨hV, hmem⟩
  · rintro ⟨hU, hmem⟩; exact ⟨⟨U, hU⟩, hmem, rfl⟩

private lemma mem_H10Box3_iff {L : ℝ} (hL : 0 < L) (U : H1Ambient L) :
    U ∈ H10Box3 L ↔
      ∃ hU : U ∈ MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L,
        (⟨U, hU⟩ : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L) ∈
          MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H10Box3 L hL := by
  let U' : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L := U
  have hset : ({ V : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L |
        ∃ (e : R3 → ℝ), ContDiff ℝ 2 e ∧ VanishesBoxBdryR L e ∧ IsH1Jet L e V }) =
      Subtype.val '' (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
        Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L)) := by
    ext V
    constructor
    · rintro ⟨e, he, hb, hjet⟩
      refine ⟨MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL e (he.of_le (by norm_num)),
        ⟨e, he, hb, rfl⟩, (eq_embH1_of_isH1Jet hL (he.of_le (by norm_num)) hjet).symm⟩
    · rintro ⟨W, ⟨e, he, hb, rfl⟩, rfl⟩
      exact ⟨e, he, hb, isH1Jet_embH1 hL (he.of_le (by norm_num))⟩
  have hcl_eq := congrArg closure hset
  have hmem : U ∈ H10Box3 L ↔
      U' ∈ closure (Subtype.val '' (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
        Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L))) :=
    Iff.of_eq (congrArg (U' ∈ ·) hcl_eq)
  exact hmem.trans (mem_closure_ext_h10Pre_iff hL U')

private lemma isWeakH1AnisoHarmonic_iff {L : ℝ} (hL : 0 < L) (A : AnisoMatR 3) (U : H1Ambient L) :
    IsWeakH1AnisoHarmonic L A U ↔
      ∃ hU : U ∈ MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L,
        ∀ e ∈ MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H10Box3 L hL,
          MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h1AnisoBilin L A ⟨U, hU⟩ e = 0 := by
  constructor
  · rintro ⟨hU, hharm⟩
    refine ⟨(mem_H1Box3_iff L U).mp hU, fun e he => hharm e.1 ((mem_H10Box3_iff hL e.1).mpr ⟨e.2, he⟩)⟩
  · rintro ⟨hU, hharm⟩
    refine ⟨(mem_H1Box3_iff L U).mpr hU, fun E hE => ?_⟩
    obtain ⟨hE1, hE0⟩ := (mem_H10Box3_iff hL E).mp hE
    exact hharm ⟨E, hE1⟩ hE0

end H1Bridge

theorem schrodinger_unique_continuation_3D {Ω : Set R3} (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    {w q : R3 → ℂ} (hw : ContDiff ℝ 2 w) (hq : ContinuousOn q Ω)
    (heq : ∀ x ∈ Ω, Laplacian.laplacian w x = q x * w x) {x₀ : R3} {r : ℝ} (hr : 0 < r)
    (hball : ball x₀ r ⊆ Ω) (hz : ∀ x ∈ ball x₀ r, w x = 0) :
    ∀ x ∈ Ω, w x = 0 :=
  MathlibExt.Analysis.PDE.SchrodingerUniqueContinuation3D.unique_continuation
    hΩ hconn hw hq heq hr hball hz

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
  refine MathlibExt.Analysis.Scattering.TinyPatchHiddenFaceFreeCalderon3D.tiny_patch_hidden_face_free_calderon_3D
    hL hδ hδL hc_min hγ₁ hγ₂ hbnd₁ hbnd₂ hcol₁ hcol₂ hDo hNo hpD hpN hpD' hpN' ?_
  intro g h hg hh hvg hvh
  let G := MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL g (hg.of_le (by norm_num))
  let H := MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL h (hh.of_le (by norm_num))
  let hc₁ := MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.continuous_isoMat3 hγ₁.continuous
  let hc₂ := MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.continuous_isoMat3 hγ₂.continuous
  let hE₁ := MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.isAnisoElliptic_isoMat3 hbnd₁
  let hE₂ := MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.isAnisoElliptic_isoMat3 hbnd₂
  let U₁ := MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift hL hc_min hc₁ hE₁ G
  let U₂ := MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift hL hc_min hc₂ hE₂ G
  exact hdata g h hg hh hvg hvh G.1 H.1 U₁.1 U₂.1
    (isH1Jet_embH1 hL (hg.of_le (by norm_num)))
    (isH1Jet_embH1 hL (hh.of_le (by norm_num)))
    ((isWeakH1AnisoHarmonic_iff hL _ U₁.1).mpr ⟨U₁.2,
      MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift_harmonic hL hc_min hc₁ hE₁ G⟩)
    ((mem_H10Box3_iff hL (U₁.1 - G.1)).mpr ⟨(U₁ - G).2,
      MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift_sub_mem hL hc_min hc₁ hE₁ G⟩)
    ((isWeakH1AnisoHarmonic_iff hL _ U₂.1).mpr ⟨U₂.2,
      MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift_harmonic hL hc_min hc₂ hE₂ G⟩)
    ((mem_H10Box3_iff hL (U₂.1 - G.1)).mpr ⟨(U₂ - G).2,
      MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift_sub_mem hL hc_min hc₂ hE₂ G⟩)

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
    ∀ x ∈ capMap ρ r L b₀ '' closedBox3 L, γ₁ x = γ₂ x :=
  MathlibExt.Analysis.Scattering.PlaneCapTinyPatchUnitCollar3D.plane_cap_unit_collar_tiny_patch_calderon_3D
    hr hL hδ hδL hb hγ₁ hγ₂ hpos₁ hpos₂ hcol₁ hcol₂ hDo hNo hxD hxN hxD' hxN' hdata

theorem plane_cap_unit_collar_nonrobin_witness_3D :
    (capMap (-1) 1 1 3 '' closedBox3 1 ⊆ closedBall (0 : R3) 1) ∧
    ∃ (γ : R3 → ℝ) (ΓD ΓN : Set R3), ContDiff ℝ 2 γ ∧ (∀ x, 0 < γ x) ∧
      (∀ z ∈ openCollar 1 (1 / 4), γ (capMap (-1) 1 1 3 z) = 1) ∧
      γ (capMap (-1) 1 1 3 0) = 2 ∧
      (∃ x ∈ capMap (-1) 1 1 3 '' ball (0 : R3) 1, ‖x‖ = 1 ∧ fderiv ℝ γ x x ≠ -γ x) ∧
      IsOpen ΓD ∧ IsOpen ΓN ∧ Disjoint ΓD ΓN ∧
      (∃ xD ∈ ΓD, xD ∈ capFrontFace (-1) 1 1 3) ∧
      (∃ xN ∈ ΓN, xN ∈ capFrontFace (-1) 1 1 3) := by
  have hsub := MathlibExt.Analysis.Scattering.PlaneCapCalderonInterior3D.capMap_closedBox3_subset_closedBall
    (s := 1) (r := 1) (L := 1) (b₀ := 3) one_pos one_ne_zero one_pos (by norm_num)
  obtain ⟨hcd, hpos, hcol, hval, _, hrob, hDo, hNo, hdisj, hxD, hxDf, hxN, hxNf, _, _⟩ :=
    MathlibExt.Analysis.Scattering.PlaneCapTinyPatchUnitCollar3D.plane_cap_unit_collar_tiny_patch_witness
  exact ⟨hsub, _, _, _, hcd, hpos, hcol, hval, hrob, hDo, hNo, hdisj, ⟨_, hxD, hxDf⟩, ⟨_, hxN, hxNf⟩⟩

end HiddenFaceFreePlaneCapCalderon3DChallenge
end
