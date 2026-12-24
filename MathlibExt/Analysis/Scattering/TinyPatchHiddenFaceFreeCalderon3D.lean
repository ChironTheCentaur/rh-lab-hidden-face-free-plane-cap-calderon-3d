/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.TinyPatchTwoFaceNoCollarCalderon3D
public import MathlibExt.Analysis.Scattering.KenigSaloHybridHiddenFaceFree3D
public import MathlibExt.Analysis.PDE.SchrodingerUniqueContinuation3D

/-!
# Tiny-Patch 3D Calderón With No Collar and No Derivative Condition on Two Faces (`AH95b`)

`AH95` (`TinyPatchTwoFaceNoCollarCalderon3D`, PR #1164) recovers `γ₁ = γ₂` on the closed cube from
tiny, possibly disjoint, source and receiver patches on the front face `{x 0 = L/2}`, for `C²`
conductivities equal to `1` near the four faces `{x 0 = ±L/2}`, `{x 1 = L/2}`, `{x 2 = L/2}`, but
it assumes `∂₁ γ = 0` on `{x 1 = -L/2}` and `∂₂ γ = 0` on `{x 2 = -L/2}`. This file drops those
two assumptions.

* `tiny_patch_hidden_face_free_potential_3D`: equal patch data ⇒ `Δ√γ₁/√γ₁ = Δ√γ₂/√γ₂` on the
  closed cube. Unconditional.
* `tiny_patch_hidden_face_free_calderon_3D_of_UCP`: equal patch data ⇒ `γ₁ = γ₂` on the closed
  cube, from `CubeSchrodingerUCP3D L` (unique continuation for `Δ w = q w` from a ball).
* `cubeSchrodingerUCP3D_holds`: that hypothesis holds for every `L`, by
  `SchrodingerUniqueContinuation3D.cube_unique_continuation` (Carleman estimate, separate thread).
* `tiny_patch_hidden_face_free_calderon_3D` and `hidden_face_free_calderon_3D`: `γ₁ = γ₂` on the
  closed cube with no named hypothesis (tiny patches, resp. single-face wedge data).
* `tiny_patch_hidden_face_free_witness`: `hfTiltedCond 3 1` with two disjoint patches of half-width
  `1/10` meets every hypothesis, and its normal derivative across `{x 1 = -3/2}` is `9/8 ≠ 0`
  at `(0, -3/2, -3/2)`, so `AH95` does not apply to it.

Route: `AH95`'s `hasEqualWeakH1SingleFaceWedgeDtN_of_patches` (patches ⇒ wedge-class single-face
data; that predicate is copied verbatim into `KenigSaloHybridHiddenFaceFree3D`, the two are equal
by definition), then the theorems of `KenigSaloHybridHiddenFaceFree3D`.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.TinyPatchHiddenFaceFreeCalderon3D

open MeasureTheory Filter Topology Real

open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D
open MathlibExt.Analysis.Scattering.KSUSingleFaceCalderon3D
open MathlibExt.Analysis.Scattering.MultiFaceCornerReflectionCalderon3D
open MathlibExt.Analysis.Scattering.TinyPatchSingleFaceCalderon3D
open MathlibExt.Analysis.Scattering.NonVacuousPartialDataCalderon3D
open MathlibExt.Analysis.Scattering.WedgeSchrodingerLiftData3D

/-- **The cube unique-continuation hypothesis holds** (`cube_unique_continuation`). -/
theorem cubeSchrodingerUCP3D_holds (L : ℝ) : CubeSchrodingerUCP3D L :=
  fun q w hq hw heq x₀ r hr hb hz =>
    MathlibExt.Analysis.PDE.SchrodingerUniqueContinuation3D.cube_unique_continuation L q w hq hw
      heq x₀ r hr hb hz

/-- **`AH95b`, potential level (unconditional).** Tiny, possibly disjoint, open source and
receiver patches meeting the open front face; `γ = 1` only near the four faces
`{x 0 = ±L/2}`, `{x 1 = L/2}`, `{x 2 = L/2}`; nothing assumed near or on `{x 1 = -L/2}`,
`{x 2 = -L/2}` (no values, no derivatives). Equal patch data ⇒ equal Liouville potentials on the
closed cube. -/
theorem tiny_patch_hidden_face_free_potential_3D
    {L δ c_min C_max : ℝ} (hL : 0 < L) (hδ : 0 < δ) (hδL : δ < L / 2) (hc_min : 0 < c_min)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁ : ContDiff ℝ 2 γ₁) (hγ₂ : ContDiff ℝ 2 γ₂)
    (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hcol₁ : HasWedgeCollar L δ γ₁) (hcol₂ : HasWedgeCollar L δ γ₂)
    {ΓD ΓN : Set R3} (hDo : IsOpen ΓD) (hNo : IsOpen ΓN)
    {pD pN : R3} (hpD : pD ∈ ΓD) (hpN : pN ∈ ΓN)
    (hpD' : pD ∈ OpenFrontFace3D L) (hpN' : pN ∈ OpenFrontFace3D L)
    (hdata : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h),
      VanishesOnBdryOutside3D L ΓD g → VanishesOnBdryOutside3D L ΓN h →
      weakAnisoDtNPairing hL hc_min (continuous_isoMat3 hγ₁.continuous)
          (isAnisoElliptic_isoMat3 hbnd₁)
          (embH1 L hL g (hg.of_le (by norm_num))) (embH1 L hL h (hh.of_le (by norm_num))) =
        weakAnisoDtNPairing hL hc_min (continuous_isoMat3 hγ₂.continuous)
          (isAnisoElliptic_isoMat3 hbnd₂)
          (embH1 L hL g (hg.of_le (by norm_num))) (embH1 L hL h (hh.of_le (by norm_num)))) :
    ∀ x ∈ closedBox3 L, liouvillePotentialR γ₁ x = liouvillePotentialR γ₂ x :=
  KenigSaloHybridHiddenFaceFree3D.hidden_face_free_calderon_potential_3D hL hδ hδL hc_min
    hγ₁ hγ₂ hbnd₁ hbnd₂ hcol₁ hcol₂
    (TinyPatchTwoFaceNoCollarCalderon3D.hasEqualWeakH1SingleFaceWedgeDtN_of_patches hL hδ hδL
      hc_min hγ₁.continuous hγ₂.continuous hbnd₁ hbnd₂ hcol₁ hcol₂ hDo hNo hpD hpN hpD' hpN'
      hdata)

/-- **`AH95b`, conductivity level, from the named hypothesis `CubeSchrodingerUCP3D L`.** Same
hypotheses as `tiny_patch_hidden_face_free_potential_3D`; conclusion `γ₁ = γ₂` on the closed
cube. -/
theorem tiny_patch_hidden_face_free_calderon_3D_of_UCP
    {L δ c_min C_max : ℝ} (hucp : CubeSchrodingerUCP3D L)
    (hL : 0 < L) (hδ : 0 < δ) (hδL : δ < L / 2) (hc_min : 0 < c_min)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁ : ContDiff ℝ 2 γ₁) (hγ₂ : ContDiff ℝ 2 γ₂)
    (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hcol₁ : HasWedgeCollar L δ γ₁) (hcol₂ : HasWedgeCollar L δ γ₂)
    {ΓD ΓN : Set R3} (hDo : IsOpen ΓD) (hNo : IsOpen ΓN)
    {pD pN : R3} (hpD : pD ∈ ΓD) (hpN : pN ∈ ΓN)
    (hpD' : pD ∈ OpenFrontFace3D L) (hpN' : pN ∈ OpenFrontFace3D L)
    (hdata : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h),
      VanishesOnBdryOutside3D L ΓD g → VanishesOnBdryOutside3D L ΓN h →
      weakAnisoDtNPairing hL hc_min (continuous_isoMat3 hγ₁.continuous)
          (isAnisoElliptic_isoMat3 hbnd₁)
          (embH1 L hL g (hg.of_le (by norm_num))) (embH1 L hL h (hh.of_le (by norm_num))) =
        weakAnisoDtNPairing hL hc_min (continuous_isoMat3 hγ₂.continuous)
          (isAnisoElliptic_isoMat3 hbnd₂)
          (embH1 L hL g (hg.of_le (by norm_num))) (embH1 L hL h (hh.of_le (by norm_num)))) :
    ∀ x ∈ closedBox3 L, γ₁ x = γ₂ x :=
  KenigSaloHybridHiddenFaceFree3D.hidden_face_free_calderon_3D_of_UCP hucp hL hδ hδL hc_min
    hγ₁ hγ₂ hbnd₁ hbnd₂ hcol₁ hcol₂
    (TinyPatchTwoFaceNoCollarCalderon3D.hasEqualWeakH1SingleFaceWedgeDtN_of_patches hL hδ hδL
      hc_min hγ₁.continuous hγ₂.continuous hbnd₁ hbnd₂ hcol₁ hcol₂ hDo hNo hpD hpN hpD' hpN'
      hdata)

/-- **`AH95b`, single-face wedge data, conductivity level, no named hypothesis.** -/
theorem hidden_face_free_calderon_3D {L δ c_min C_max : ℝ}
    (hL : 0 < L) (hδ : 0 < δ) (hδL : δ < L / 2) (hc_min : 0 < c_min)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁ : ContDiff ℝ 2 γ₁) (hγ₂ : ContDiff ℝ 2 γ₂)
    (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hcol₁ : HasWedgeCollar L δ γ₁) (hcol₂ : HasWedgeCollar L δ γ₂)
    (hdtn : KenigSaloHybridHiddenFaceFree3D.HasEqualWeakH1SingleFaceWedgeDtN hL hc_min
      hγ₁.continuous hγ₂.continuous hbnd₁ hbnd₂) :
    ∀ x ∈ closedBox3 L, γ₁ x = γ₂ x :=
  KenigSaloHybridHiddenFaceFree3D.hidden_face_free_calderon_3D_of_UCP (cubeSchrodingerUCP3D_holds L)
    hL hδ hδL hc_min hγ₁ hγ₂ hbnd₁ hbnd₂ hcol₁ hcol₂ hdtn

/-- **`AH95b` main theorem, no named hypothesis.** Tiny, possibly disjoint, open source and
receiver patches meeting the open front face; `γ = 1` only near the four faces
`{x 0 = ±L/2}`, `{x 1 = L/2}`, `{x 2 = L/2}`; nothing assumed near or on `{x 1 = -L/2}`,
`{x 2 = -L/2}` (no values, no derivatives). Equal patch data ⇒ `γ₁ = γ₂` on the closed cube. -/
theorem tiny_patch_hidden_face_free_calderon_3D
    {L δ c_min C_max : ℝ} (hL : 0 < L) (hδ : 0 < δ) (hδL : δ < L / 2) (hc_min : 0 < c_min)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁ : ContDiff ℝ 2 γ₁) (hγ₂ : ContDiff ℝ 2 γ₂)
    (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hcol₁ : HasWedgeCollar L δ γ₁) (hcol₂ : HasWedgeCollar L δ γ₂)
    {ΓD ΓN : Set R3} (hDo : IsOpen ΓD) (hNo : IsOpen ΓN)
    {pD pN : R3} (hpD : pD ∈ ΓD) (hpN : pN ∈ ΓN)
    (hpD' : pD ∈ OpenFrontFace3D L) (hpN' : pN ∈ OpenFrontFace3D L)
    (hdata : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h),
      VanishesOnBdryOutside3D L ΓD g → VanishesOnBdryOutside3D L ΓN h →
      weakAnisoDtNPairing hL hc_min (continuous_isoMat3 hγ₁.continuous)
          (isAnisoElliptic_isoMat3 hbnd₁)
          (embH1 L hL g (hg.of_le (by norm_num))) (embH1 L hL h (hh.of_le (by norm_num))) =
        weakAnisoDtNPairing hL hc_min (continuous_isoMat3 hγ₂.continuous)
          (isAnisoElliptic_isoMat3 hbnd₂)
          (embH1 L hL g (hg.of_le (by norm_num))) (embH1 L hL h (hh.of_le (by norm_num)))) :
    ∀ x ∈ closedBox3 L, γ₁ x = γ₂ x :=
  tiny_patch_hidden_face_free_calderon_3D_of_UCP (cubeSchrodingerUCP3D_holds L) hL hδ hδL hc_min
    hγ₁ hγ₂ hbnd₁ hbnd₂ hcol₁ hcol₂ hDo hNo hpD hpN hpD' hpN' hdata

open MathlibExt.Analysis.Scattering.PartialDataCalderon3DBukhgeimUhlmann in
open MathlibExt.Analysis.Scattering.TinyPatchTwoFaceNoCollarCalderon3D in
/-- **Non-vacuity.** With `L = 3`, `δ = 3/4`: `γ = hfTiltedCond 3 1` meets every hypothesis on the
conductivity, the disjoint open boxes `frontPatch (-1/2)`, `frontPatch (1/2)` (half-width `1/10`)
meet every hypothesis on the patches, the data hypothesis holds for `γ₁ = γ₂ = γ`, and
`∂₁ γ (0, -3/2, -3/2) = 9/8 ≠ 0`, so `γ` violates `AH95`'s hidden-face hypothesis. -/
theorem tiny_patch_hidden_face_free_witness :
    let γ := KenigSaloHybridHiddenFaceFree3D.hfTiltedCond 3 1
    ContDiff ℝ 2 γ ∧ (∀ x, (1 : ℝ) ≤ γ x ∧ γ x ≤ 2) ∧
      HasWedgeCollar 3 ((3 : ℝ) / 4) γ ∧
      fderiv ℝ γ (KenigSaloHybridHiddenFaceFree3D.hfEdgePoint 3) (b3 1) = 9 / 8 ∧
      ¬ (∀ x : R3, x 1 = -(3 : ℝ) / 2 → fderiv ℝ γ x (b3 1) = 0) ∧
      IsOpen (frontPatch (-1 / 2)) ∧ IsOpen (frontPatch (1 / 2)) ∧
      Disjoint (frontPatch (-1 / 2)) (frontPatch (1 / 2)) ∧
      mkR3 (3 / 2) (-1 / 2) 0 ∈ frontPatch (-1 / 2) ∧ mkR3 (3 / 2) (1 / 2) 0 ∈ frontPatch (1 / 2) ∧
      mkR3 (3 / 2) (-1 / 2) 0 ∈ OpenFrontFace3D 3 ∧
      mkR3 (3 / 2) (1 / 2) 0 ∈ OpenFrontFace3D 3 := by
  obtain ⟨hcd, hbnd, hcol, -, -, hder, hnot, -⟩ :=
    KenigSaloHybridHiddenFaceFree3D.hidden_face_free_calderon_3D_witness
  refine ⟨hcd, hbnd, hcol, hder, hnot, isOpen_frontPatch _, isOpen_frontPatch _, ?_,
    ?_, ?_, ?_, ?_⟩
  · refine Set.disjoint_left.mpr fun x hD hN => ?_
    have h1 := (abs_lt.mp hD.2.1); have h2 := (abs_lt.mp hN.2.1)
    linarith [h1.2, h2.1]
  · refine ⟨?_, ?_, ?_⟩ <;> simp
  · refine ⟨?_, ?_, ?_⟩ <;> simp
  · refine ⟨?_, ?_, ?_⟩ <;> norm_num [abs_of_neg]
  · refine ⟨?_, ?_, ?_⟩ <;> norm_num

end MathlibExt.Analysis.Scattering.TinyPatchHiddenFaceFreeCalderon3D

end
