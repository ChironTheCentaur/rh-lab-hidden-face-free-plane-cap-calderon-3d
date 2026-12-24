/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.PlaneCapSchrodingerLift3D
public import MathlibExt.Analysis.Scattering.PlaneCapTinyPatchCalderon3D
public import MathlibExt.Analysis.Scattering.WedgeHarmonicCollarPatchCalderon3D

/-!
# Plane + cap Calderón with the `γ = 1` collar from two tiny patches (`AH96b`)

`plane_cap_unit_collar_calderon_3D_of_data` (#1221) recovers a `C²` conductivity on
`Ω̄ = M(Q̄_L)`, hidden plane piece and hidden spherical cap included, from data on the whole
measured face, for conductivities equal to `1` on the collar of the four accessible faces. Here the
data are cut down to two patches:

* sources `g ∈ C²` with `g = 0` on `∂Ω \ Γ_D`, receivers `φ ∈ C²` with `φ = 0` on `∂Ω \ Γ_N`;
* `Γ_D`, `Γ_N` are any open sets that each meet the open measured patch `capFrontFace`; they may
  be arbitrarily small and disjoint.

No condition is assumed on the hidden plane or the hidden cap, and there is no named hypothesis.
#1191 has the same patches for the other collar normalisation (`γ = r²/‖x − p‖²`, plus a
zero-normal-derivative condition on the plane and a Robin condition on the cap).

## Route

In the cube frame both conductivities equal `λ²` on the collar, `λ` the Kelvin weight, so the
patches ⇒ single-face step for the collar value `1` (`AH88W`, used by AH95) does not apply. But
`λ` is harmonic, and `WedgeHarmonicCollarPatchCalderon3D.harmonic_sq_collar_patch_dtn_3D_H1` does
that step for a collar value `s²` with `s > 0` harmonic.

1. `cube_patch_data` (#1191): physical patch data ⇒ cube patch data for `γ̂_j = capHatCond γ_j`.
2. `hasEqualWeakH1SingleFaceWedgeDtN_of_patches_sq` with `s = capWeight = √(capHatCond 1)`
   (`= λ` on `Q̄_L`): cube patch data ⇒ single-face wedge data.
3. `hasWedgeSchrodingerLift_of_collarEq` and `plane_cap_unit_collar_calderon_3D_of_lift`
   (#1221, #1204).
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.PlaneCapTinyPatchUnitCollar3D

open MeasureTheory EuclideanGeometry Metric Filter Topology
open scoped RealInnerProductSpace
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D
open MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D
open MathlibExt.Analysis.Scattering.NonVacuousPartialDataCalderon3D
open MathlibExt.Analysis.Scattering.PartialDataCalderon3DBukhgeimUhlmann
open MathlibExt.Analysis.Scattering.KSUSingleFaceCalderon3D
open MathlibExt.Analysis.Scattering.MultiFaceCornerReflectionCalderon3D
open MathlibExt.Analysis.Scattering.PlaneCapInversionTransport3D
open MathlibExt.Analysis.Scattering.PlaneCapCalderon3D
open MathlibExt.Analysis.Scattering.PlaneCapCalderonMain3D
open MathlibExt.Analysis.Scattering.PlaneCapCalderonInterior3D
open MathlibExt.Analysis.Scattering.PlaneCapKelvinSchrodinger3D
open MathlibExt.Analysis.Scattering.WedgeSchrodingerLiftData3D
open MathlibExt.Analysis.Scattering.KenigSaloHybridHiddenFaceFree3D
open MathlibExt.Analysis.Scattering.PlaneCapUnitCollarCalderon3D
open MathlibExt.Analysis.Scattering.PlaneCapSchrodingerLift3D
open MathlibExt.Analysis.Scattering.TinyPatchSingleFaceCalderon3D
open MathlibExt.Analysis.Scattering.WedgeFreeCollarPatchCalderon3D
open MathlibExt.Analysis.Scattering.WedgeHarmonicCollarPatchCalderon3D
open MathlibExt.Analysis.Scattering.PlaneCapTinyPatchCalderon3D

/-! ## Section 1: tiny patches ⇒ single-face wedge data for a collar `γ₁ = γ₂ = s²` -/

/-- **Patches ⇒ wedge-class single-face data, collar value `s²`.** AH95's
`hasEqualWeakH1SingleFaceWedgeDtN_of_patches` with `γ_j = 1` on the collar replaced by
`γ_j = s²`, `s > 0` of class `C²` and harmonic there. -/
theorem hasEqualWeakH1SingleFaceWedgeDtN_of_patches_sq
    {L δ c_min C_max : ℝ} (hL : 0 < L) (hδ : 0 < δ) (hδL : δ < L / 2) (hc_min : 0 < c_min)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁ : Continuous γ₁) (hγ₂ : Continuous γ₂)
    (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    {s : R3 → ℝ} (hs : ContDiff ℝ 2 s) (hspos : ∀ x, 0 < s x)
    (hsharm : HarmonicOnWedgeCollar3D L (L / 2 - δ) s)
    (hcol₁ : ∀ x ∈ boxSetND b3 L, (L / 2 - δ < |x 0| ∨ L / 2 - δ < x 1 ∨ L / 2 - δ < x 2) →
      γ₁ x = s x ^ 2)
    (hcol₂ : ∀ x ∈ boxSetND b3 L, (L / 2 - δ < |x 0| ∨ L / 2 - δ < x 1 ∨ L / 2 - δ < x 2) →
      γ₂ x = s x ^ 2)
    {ΓD ΓN : Set R3} (hDo : IsOpen ΓD) (hNo : IsOpen ΓN)
    {pD pN : R3} (hpD : pD ∈ ΓD) (hpN : pN ∈ ΓN)
    (hpD' : pD ∈ OpenFrontFace3D L) (hpN' : pN ∈ OpenFrontFace3D L)
    (hdata : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h),
      VanishesOnBdryOutside3D L ΓD g → VanishesOnBdryOutside3D L ΓN h →
      weakAnisoDtNPairing hL hc_min (continuous_isoMat3 hγ₁) (isAnisoElliptic_isoMat3 hbnd₁)
          (embH1 L hL g (hg.of_le (by norm_num))) (embH1 L hL h (hh.of_le (by norm_num))) =
        weakAnisoDtNPairing hL hc_min (continuous_isoMat3 hγ₂) (isAnisoElliptic_isoMat3 hbnd₂)
          (embH1 L hL g (hg.of_le (by norm_num))) (embH1 L hL h (hh.of_le (by norm_num)))) :
    HasEqualWeakH1SingleFaceWedgeDtN hL hc_min hγ₁ hγ₂ hbnd₁ hbnd₂ := by
  have hE₁ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ₁) :=
    isMeasurableAnisoElliptic_of_continuous (continuous_isoMat3 hγ₁)
      (isAnisoElliptic_isoMat3 hbnd₁)
  have hE₂ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ₂) :=
    isMeasurableAnisoElliptic_of_continuous (continuous_isoMat3 hγ₂)
      (isAnisoElliptic_isoMat3 hbnd₂)
  have hsq : ∀ {γ : R3 → ℝ}, (∀ x ∈ boxSetND b3 L,
      (L / 2 - δ < |x 0| ∨ L / 2 - δ < x 1 ∨ L / 2 - δ < x 2) → γ x = s x ^ 2) →
      WedgeSqCollar3D L (L / 2 - δ) s (isoMat3 γ) := fun {γ} hc => by
    unfold WedgeSqCollar3D
    rw [ae_restrict_iff' (measurableSet_boxSetND b3 L)]
    refine Eventually.of_forall fun x hx hR => ?_
    rw [← hc x hx hR]; rfl
  have hW := harmonic_sq_collar_patch_dtn_3D_H1 hL (R := L / 2 - δ) (by linarith) (by linarith)
    hc_min hDo hNo hpD hpN hpD' hpN' hs hspos hsharm hE₁ hE₂ (hsq hcol₁) (hsq hcol₂)
    (fun g h hg hh hgD hhN => by
      rw [weakAnisoDtNPairingMeas_eq_continuous hL hc_min (continuous_isoMat3 hγ₁)
          (isAnisoElliptic_isoMat3 hbnd₁),
        weakAnisoDtNPairingMeas_eq_continuous hL hc_min (continuous_isoMat3 hγ₂)
          (isAnisoElliptic_isoMat3 hbnd₂)]
      exact hdata g h hg hh hgD hhN)
  intro g φ hg hφ hg1 hg2 hφ5
  have h := hW g φ hg hφ
    (TinyPatchTwoFaceNoCollarCalderon3D.vanishesOnWedgeFaces3D_of_planes hg1 hg2)
    (TinyPatchTwoFaceNoCollarCalderon3D.vanishesOnWedgeFaces3D_of_vanishesFive hφ5)
  rwa [weakAnisoDtNPairingMeas_eq_continuous hL hc_min (continuous_isoMat3 hγ₁)
      (isAnisoElliptic_isoMat3 hbnd₁),
    weakAnisoDtNPairingMeas_eq_continuous hL hc_min (continuous_isoMat3 hγ₂)
      (isAnisoElliptic_isoMat3 hbnd₂)] at h

/-! ## Section 2: the Kelvin weight as a global `C²` function, harmonic on the closed cube -/

/-- `s = √(capHatCond 1)`: a positive `C²` function on `ℝ³`, equal to the Kelvin weight
`λ = r/‖z + b − p‖` (up to sign of `r`) on the closed cube. -/
def capWeight {L : ℝ} (hL : 0 < L) (p : E3) (r : ℝ) (b : E3) (z : E3) : ℝ :=
  Real.sqrt (capHatCond hL p r b (fun _ => 1) z)

theorem contDiff_capWeight {L : ℝ} (hL : 0 < L) {p : E3} {r : ℝ} (hr : r ≠ 0) {b : E3}
    (hpb : 2 * L < ‖p - b‖) : ContDiff ℝ 2 (capWeight hL p r b) :=
  contDiff_sqrt_capHatCond hL hr hpb contDiff_const fun _ => one_pos

theorem capWeight_pos {L : ℝ} (hL : 0 < L) {p : E3} {r : ℝ} (hr : r ≠ 0) {b : E3}
    (hpb : 2 * L < ‖p - b‖) (z : E3) : 0 < capWeight hL p r b z :=
  Real.sqrt_pos.mpr (capHatCond_pos hL hr hpb contDiff_const (fun _ => one_pos) z)

/-- `Δ f = ∑ⱼ ∂ⱼ(∂ⱼ f)` in the `gradVec` form used by the weak `H¹` layer. -/
theorem sum_gradVec_gradVec_eq_laplacian {f : E3 → ℝ} (hf : ContDiff ℝ 2 f) (x : E3) :
    ∑ j : Fin 3, gradVec (fun z => gradVec f z j) x j = Laplacian.laplacian f x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((contDiff_succ_iff_fderiv.mp hf).2.2.differentiable one_ne_zero) x
  rw [congr_fun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f b3) x]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [iteratedFDeriv_two_apply]
  unfold gradVec
  rw [fderiv_clm_apply hd (differentiableAt_const _)]
  simp [b3]

theorem laplacian_capWeight {L : ℝ} (hL : 0 < L) {p : E3} {r : ℝ} (hr : r ≠ 0) {b : E3}
    (hpb : 2 * L < ‖p - b‖) {z : E3} (hz : z ∈ closedBox3 L) :
    Laplacian.laplacian (capWeight hL p r b) z = 0 := by
  have h0 := capHatPot_eq_zero_of_collar (δ := L) (r := r) hL hpb (γ := fun _ => 1)
    (fun _ _ => rfl) hz (Or.inl (by linarith [abs_nonneg (z 0)]))
  have h := laplacian_sqrt_capHatCond hL hr hpb (γ := fun _ => 1) contDiff_const
    (fun _ => one_pos) z
  rw [h0, zero_mul] at h
  exact h

/-- **The physical collar `γ = 1` is the cube collar `γ̂ = s²`.** -/
theorem capHatCond_eq_capWeight_sq {ρ r L b₀ δ : ℝ} (hL : 0 < L) (hr : r ≠ 0)
    (hpb : 2 * L < ‖capPole ρ - capShift ρ r L b₀‖) {γ : E3 → ℝ}
    (hcol : ∀ z ∈ openCollar L δ, γ (capMap ρ r L b₀ z) = 1) {z : E3} (hz : z ∈ closedBox3 L)
    (hc : L / 2 - δ < |z 0| ∨ L / 2 - δ < z 1 ∨ L / 2 - δ < z 2) :
    capHatCond hL (capPole ρ) r (capShift ρ r L b₀) γ z =
      capWeight hL (capPole ρ) r (capShift ρ r L b₀) z ^ 2 := by
  have h1 : γ (inversion (capPole ρ) r (z + capShift ρ r L b₀)) = 1 :=
    hcol z ⟨mem_ball_of_mem_closedBox3 hL hz, hc⟩
  unfold capWeight
  rw [Real.sq_sqrt (capHatCond_pos hL hr hpb contDiff_const (fun _ => one_pos) z).le,
    capHatCond_eq_of_mem_closedBox3 hL hz, capHatCond_eq_of_mem_closedBox3 hL hz]
  simp only [planeCapCond, invCond, h1]

/-! ## Section 3: the main theorem -/

/-- **Hidden plane + hidden spherical cap 3D Calderón with the standard collar `γ = 1`, from two
tiny patches, no named hypothesis (`AH96b`).** Frame: `p = capPole ρ`,
`M = capMap ρ r L b₀ = inversion p r (· + b)`, `2L < |b₀|`; `Ω = M(Q_L)` has the hidden plane piece
`M({z 1 = −L/2}) ⊂ {x 1 = 0}` and the hidden cap `M({z 2 = −L/2}) ⊂ {‖x‖ = |ρ|}` on its boundary.

* `hcol`: `γ_j = 1` on `M(openCollar L δ)`, the open `δ`-collar of the four accessible faces.
* Nothing is assumed on the hidden plane or the hidden cap.
* **Input only on `Γ_D`**: sources `g ∈ C²` with `g = 0` on `∂Ω \ Γ_D`.
* **Output only on `Γ_N`**: receivers `φ ∈ C²` with `φ = 0` on `∂Ω \ Γ_N`.
* `Γ_D`, `Γ_N` are open subsets of `ℝ³` that each meet the open measured patch `capFrontFace`;
  they may be arbitrarily small and disjoint.

Conclusion: `γ₁ = γ₂` on `Ω̄ = M(Q̄_L)`, hidden plane piece and hidden cap included. -/
theorem plane_cap_unit_collar_tiny_patch_calderon_3D {ρ r L δ b₀ : ℝ} (hr : r ≠ 0) (hL : 0 < L)
    (hδ : 0 < δ) (hδL : δ < L / 2) (hb : 2 * L < |b₀|)
    {γ₁ γ₂ : E3 → ℝ} (hγ₁ : ContDiff ℝ 2 γ₁) (hγ₂ : ContDiff ℝ 2 γ₂)
    (hpos₁ : ∀ x, 0 < γ₁ x) (hpos₂ : ∀ x, 0 < γ₂ x)
    (hcol₁ : ∀ z ∈ openCollar L δ, γ₁ (capMap ρ r L b₀ z) = 1)
    (hcol₂ : ∀ z ∈ openCollar L δ, γ₂ (capMap ρ r L b₀ z) = 1)
    {ΓD ΓN : Set E3} (hDo : IsOpen ΓD) (hNo : IsOpen ΓN) {xD xN : E3}
    (hxD : xD ∈ ΓD) (hxN : xN ∈ ΓN)
    (hxD' : xD ∈ capFrontFace ρ r L b₀) (hxN' : xN ∈ capFrontFace ρ r L b₀)
    (hdata : ∀ g φ : E3 → ℝ, ContDiff ℝ 2 g → ContDiff ℝ 2 φ →
      (∀ x ∈ capBoundary (capPole ρ) r (capShift ρ r L b₀) L, x ∉ ΓD → g x = 0) →
      (∀ x ∈ capBoundary (capPole ρ) r (capShift ρ r L b₀) L, x ∉ ΓN → φ x = 0) →
      capVarPair (capDomain (capPole ρ) r (capShift ρ r L b₀) L)
          (capBoundary (capPole ρ) r (capShift ρ r L b₀) L) γ₁ g φ =
        capVarPair (capDomain (capPole ρ) r (capShift ρ r L b₀) L)
          (capBoundary (capPole ρ) r (capShift ρ r L b₀) L) γ₂ g φ) :
    ∀ x ∈ capMap ρ r L b₀ '' closedBox3 L, γ₁ x = γ₂ x := by
  set p := capPole ρ
  set b := capShift ρ r L b₀
  have hpb : 2 * L < ‖p - b‖ := norm_capPole_sub_capShift_gt hb
  obtain ⟨m₁, M₁, hm₁, hB₁⟩ := exists_bounds_planeCapCond hL hr hpb hγ₁ hpos₁
  obtain ⟨m₂, M₂, hm₂, hB₂⟩ := exists_bounds_planeCapCond hL hr hpb hγ₂ hpos₂
  set c_min : ℝ := min (min 1 m₁) (min 1 m₂)
  set C_max : ℝ := max (max 1 M₁) (max 1 M₂)
  have hc_min : 0 < c_min := lt_min (lt_min one_pos hm₁) (lt_min one_pos hm₂)
  have hbnd₁ : ∀ z, c_min ≤ capHatCond hL p r b γ₁ z ∧ capHatCond hL p r b γ₁ z ≤ C_max :=
    fun z => ⟨(min_le_left _ _).trans (capHatCond_bounds hL hB₁ z).1,
      (capHatCond_bounds hL hB₁ z).2.trans (le_max_left _ _)⟩
  have hbnd₂ : ∀ z, c_min ≤ capHatCond hL p r b γ₂ z ∧ capHatCond hL p r b γ₂ z ≤ C_max :=
    fun z => ⟨(min_le_right _ _).trans (capHatCond_bounds hL hB₂ z).1,
      (capHatCond_bounds hL hB₂ z).2.trans (le_max_right _ _)⟩
  obtain ⟨zD, hzD, hzD'⟩ := exists_cube_point hL hxD hxD'
  obtain ⟨zN, hzN, hzN'⟩ := exists_cube_point hL hxN hxN'
  have hdtn := hasEqualWeakH1SingleFaceWedgeDtN_of_patches_sq hL hδ hδL hc_min
    (contDiff_capHatCond hL hpb hγ₁).continuous (contDiff_capHatCond hL hpb hγ₂).continuous
    hbnd₁ hbnd₂ (contDiff_capWeight hL hr hpb) (capWeight_pos hL hr hpb)
    (fun z hz _ => by
      rw [sum_gradVec_gradVec_eq_laplacian (contDiff_capWeight hL hr hpb)]
      exact laplacian_capWeight hL hr hpb (boxSetND_subset_closedBox3 L hz))
    (fun z hz hc => capHatCond_eq_capWeight_sq hL hr hpb hcol₁
      (boxSetND_subset_closedBox3 L hz) hc)
    (fun z hz hc => capHatCond_eq_capWeight_sq hL hr hpb hcol₂
      (boxSetND_subset_closedBox3 L hz) hc)
    (isOpen_cubePre hb hDo) (isOpen_cubePre hb hNo) hzD hzN hzD' hzN'
    (cube_patch_data hr hL hb hc_min hγ₁ hγ₂ hpb hbnd₁ hbnd₂ hdata)
  have hlift := hasWedgeSchrodingerLift_of_collarEq hL (half_pos hδ) (by linarith) hc_min
    (contDiff_capHatCond hL hpb hγ₁) (contDiff_capHatCond hL hpb hγ₂) hbnd₁ hbnd₂
    (hasWedgeCollarEq_capHatCond hL hδ hcol₁ hcol₂) hdtn
  have he : ∀ {γ : E3 → ℝ}, ContDiff ℝ 2 γ → (∀ x, 0 < γ x) →
      ofRealPot (liouvillePotentialR (capHatCond hL p r b γ)) =
        ofRealPot (capHatPot hL p r b γ) := fun hγ hp => funext fun z => by
    simp only [ofRealPot, capHatPot_eq_liouvillePotentialR hL hr hpb hγ hp z]
  rw [he hγ₁ hpos₁, he hγ₂ hpos₂] at hlift
  have hCmax : 0 < C_max := lt_of_lt_of_le one_pos ((le_max_left _ _).trans (le_max_left _ _))
  have hK : 0 < C_max ^ 2 * (L ^ 4 / (144 * c_min ^ 2)) := by positivity
  exact plane_cap_unit_collar_calderon_3D_of_lift hr hL hδ hδL hb hK hγ₁ hγ₂ hpos₁ hpos₂ hcol₁
    hcol₂ hlift

/-- **Interior case** (`ρ = −s < 0`): `Ω̄` lies in the closed ball `‖x‖ ≤ s`, the hidden cap on
the sphere `‖x‖ = s`. The exterior case is `plane_cap_unit_collar_tiny_patch_calderon_3D` with
`ρ > 0`. -/
theorem plane_cap_unit_collar_tiny_patch_calderon_3D_interior {s r L δ b₀ : ℝ} (hs : 0 < s)
    (hr : r ≠ 0) (hL : 0 < L) (hδ : 0 < δ) (hδL : δ < L / 2) (hb : 2 * L < |b₀|)
    {γ₁ γ₂ : E3 → ℝ} (hγ₁ : ContDiff ℝ 2 γ₁) (hγ₂ : ContDiff ℝ 2 γ₂)
    (hpos₁ : ∀ x, 0 < γ₁ x) (hpos₂ : ∀ x, 0 < γ₂ x)
    (hcol₁ : ∀ z ∈ openCollar L δ, γ₁ (capMap (-s) r L b₀ z) = 1)
    (hcol₂ : ∀ z ∈ openCollar L δ, γ₂ (capMap (-s) r L b₀ z) = 1)
    {ΓD ΓN : Set E3} (hDo : IsOpen ΓD) (hNo : IsOpen ΓN) {xD xN : E3}
    (hxD : xD ∈ ΓD) (hxN : xN ∈ ΓN)
    (hxD' : xD ∈ capFrontFace (-s) r L b₀) (hxN' : xN ∈ capFrontFace (-s) r L b₀)
    (hdata : ∀ g φ : E3 → ℝ, ContDiff ℝ 2 g → ContDiff ℝ 2 φ →
      (∀ x ∈ capBoundary (capPole (-s)) r (capShift (-s) r L b₀) L, x ∉ ΓD → g x = 0) →
      (∀ x ∈ capBoundary (capPole (-s)) r (capShift (-s) r L b₀) L, x ∉ ΓN → φ x = 0) →
      capVarPair (capDomain (capPole (-s)) r (capShift (-s) r L b₀) L)
          (capBoundary (capPole (-s)) r (capShift (-s) r L b₀) L) γ₁ g φ =
        capVarPair (capDomain (capPole (-s)) r (capShift (-s) r L b₀) L)
          (capBoundary (capPole (-s)) r (capShift (-s) r L b₀) L) γ₂ g φ) :
    (capMap (-s) r L b₀ '' closedBox3 L ⊆ closedBall (0 : E3) s) ∧
      ∀ x ∈ capMap (-s) r L b₀ '' closedBox3 L, γ₁ x = γ₂ x :=
  ⟨capMap_closedBox3_subset_closedBall hs hr hL hb,
    plane_cap_unit_collar_tiny_patch_calderon_3D hr hL hδ hδL hb hγ₁ hγ₂ hpos₁ hpos₂ hcol₁ hcol₂
      hDo hNo hxD hxN hxD' hxN' hdata⟩

/-- **Non-vacuity.** `ρ = −1`, `r = L = 1`, `δ = 1/4`, `b₀ = 3`, `γ = unitCollarWitness`: every
conductivity hypothesis holds (with `γ₁ = γ₂ = γ` the data hypothesis is `rfl`), `γ` is `1` on the
collar and `2` at the interior point `M 0`, it fails #1191's Robin condition on the hidden cap, and
the two patches are open, disjoint, meet the measured patch, and miss its point `M(1/2, 0, 0)`. -/
theorem plane_cap_unit_collar_tiny_patch_witness :
    let γ := unitCollarWitness (L := 1) (δ := 1 / 4) (by norm_num) (capPole (-1)) 1
      (capShift (-1) 1 1 3)
    let ΓD := capPatch (-1) 1 1 3 (cubePatch 1 (-1 / 4))
    let ΓN := capPatch (-1) 1 1 3 (cubePatch 1 (1 / 4))
    ContDiff ℝ 2 γ ∧ (∀ x, 0 < γ x) ∧
    (∀ z ∈ openCollar 1 (1 / 4), γ (capMap (-1) 1 1 3 z) = 1) ∧
    γ (capMap (-1) 1 1 3 0) = 2 ∧ (0 : E3) ∈ closedBox3 1 ∧
    (∃ x ∈ capNbhd (-1) 1 1 3, ‖x‖ = 1 ∧ fderiv ℝ γ x x ≠ -γ x) ∧
    IsOpen ΓD ∧ IsOpen ΓN ∧ Disjoint ΓD ΓN ∧
    capMap (-1) 1 1 3 (mkR3 (1 / 2) (-1 / 4) 0) ∈ ΓD ∧
    capMap (-1) 1 1 3 (mkR3 (1 / 2) (-1 / 4) 0) ∈ capFrontFace (-1) 1 1 3 ∧
    capMap (-1) 1 1 3 (mkR3 (1 / 2) (1 / 4) 0) ∈ ΓN ∧
    capMap (-1) 1 1 3 (mkR3 (1 / 2) (1 / 4) 0) ∈ capFrontFace (-1) 1 1 3 ∧
    capMap (-1) 1 1 3 (mkR3 (1 / 2) 0 0) ∈ capFrontFace (-1) 1 1 3 ∧
    capMap (-1) 1 1 3 (mkR3 (1 / 2) 0 0) ∉ ΓD ∪ ΓN := by
  intro γ ΓD ΓN
  obtain ⟨h1, h2, h3, h4, h5, x, hx, hxn, hxr⟩ := plane_cap_unit_collar_witness (ρ := -1) (r := 1)
    (L := 1) (δ := 1 / 4) (b₀ := 3) (by norm_num) one_ne_zero one_pos (by norm_num) (by norm_num)
    (by norm_num)
  obtain ⟨-, -, -, -, -, hP⟩ := plane_cap_tiny_patch_calderon_3D_witness
  exact ⟨h1, h2, h3, h4, h5, ⟨x, hx, by rw [hxn]; norm_num, hxr⟩, hP⟩

end MathlibExt.Analysis.Scattering.PlaneCapTinyPatchUnitCollar3D

end
