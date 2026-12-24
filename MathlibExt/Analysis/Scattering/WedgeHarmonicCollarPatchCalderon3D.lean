/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.WedgeFreeCollarPatchCalderon3D
public import MathlibExt.Analysis.Scattering.NonVacuousPartialDataCalderon3D

/-!
# Patches to single-face data with a harmonic-square collar (`AH96b`, tiny patches)

`AH88W` (`WedgeFreeCollarPatchCalderon3D`, PR #1047) upgrades equal Dirichlet-to-Neumann data on
two tiny patches of the front face of `Q_L` to equal data for all `C²` traces vanishing on the two
wedge faces, for tensors equal to `1` on the four-face collar. This file proves the same upgrade
when both tensors equal `s² · 1` on the collar (`WedgeSqCollar3D`), for any positive `C²` function
`s` with `Δ s = 0` there. `s = 1` is `AH88W`. The case needed for the plane-and-cap domain is
`s = λ`, the Kelvin weight: a physical conductivity `1` becomes `λ²` in the cube frame.

## Route

* `h1AnisoBilin_harmonic_sq`: for `w ∈ H¹₀(Q_L)` and `C²` `χ` vanishing (with its gradient) on the
  core, `∫ ∇(s w) · ∇(s χ) = ∫ s² ∇w · ∇χ`. The difference of the integrands is
  `∑ₖ ∂ₖ (w s χ ∂ₖ s) - w s χ Δ s`. So `s w` is harmonic on the collar slabs when `w` solves
  `∇ · (s² ∇w) = 0` there.
* `wedge_collar_vanish_of_patch`: a `w ∈ H¹₀(Q_L)` that is weakly harmonic on the collar slabs,
  with zero Neumann data on a front-face rectangle, vanishes on the whole collar. The proof is the
  slab propagation in `AH88W`'s `weakAnisoDtNPairingMeas_eq_wedge_right_of_patch`, copied with the
  two pairing hypotheses made abstract (there it is not a separate lemma).
* `harmonic_sq_collar_patch_dtn_3D_H1`: the cut-off and the two-pass symmetry argument of `AH88W`,
  applied to `s (u₁ - u₂)`.

## Honest scope

* Conclusion is data equality only, not uniqueness.
* A general common collar value `A₁ = A₂` is NOT covered: `Δ s = 0` on the collar is used.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Analysis.Scattering.WedgeHarmonicCollarPatchCalderon3D

open scoped RealInnerProductSpace
open MeasureTheory Filter Topology Real
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.SineSeriesHarmonicSlab3D
open MathlibExt.Analysis.Scattering.SmallPatchCalderonKnownCollar3D
open MathlibExt.Analysis.Scattering.TinyPatchSingleFaceCalderon3D
open MathlibExt.Analysis.Scattering.WedgeFreeCollarPatchCalderon3D
open MathlibExt.Analysis.Scattering.NonVacuousPartialDataCalderon3D

/-! ## Section 1: the collar `A = s² · 1` with `s` harmonic -/

section Scaling

/-- Four-face collar with value `s²`: `A = s² · 1` a.e. where `R < |x 0|`, `R < x 1` or
`R < x 2`. -/
def WedgeSqCollar3D (L R : ℝ) (s : R3 → ℝ) (A : AnisoMatR 3) : Prop :=
  ∀ᵐ x ∂(μBox3 L), (R < |x 0| ∨ R < x 1 ∨ R < x 2) → A x = (s x ^ 2) • (1 : Matrix _ _ ℝ)

/-- `Δ s = 0` on the four-face collar of `Q_L`. -/
def HarmonicOnWedgeCollar3D (L R : ℝ) (s : R3 → ℝ) : Prop :=
  ∀ x ∈ boxSetND b3 L, (R < |x 0| ∨ R < x 1 ∨ R < x 2) →
    ∑ j : Fin 3, gradVec (fun z => gradVec s z j) x j = 0

private lemma memLp_coord (L : ℝ) (u : H1Box3 L) (k : Fin 4) :
    MemLp (fun x => (u.1 x : EuclideanSpace ℝ (Fin 4)) k) 2 (μBox3 L) :=
  (Lp.memLp ((EuclideanSpace.proj (𝕜 := ℝ) k).compLpL 2 (μBox3 L) u.1)).ae_eq
    ((EuclideanSpace.proj (𝕜 := ℝ) k).coeFn_compLp u.1)

private lemma contDiff_gradVec_coord {s : R3 → ℝ} (hs : ContDiff ℝ 2 s) (k : Fin 3) :
    ContDiff ℝ 1 (fun z => gradVec s z k) :=
  (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k (1 : ℝ))).contDiff.comp
    (contDiff_succ_iff_fderiv.mp hs).2.2

private lemma gradVec_mul {a b : R3 → ℝ} (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ 1 b)
    (x : R3) (j : Fin 3) :
    gradVec (fun z => a z * b z) x j = a x * gradVec b x j + gradVec a x j * b x := by
  unfold gradVec
  have h1 := (ha.differentiable one_ne_zero x).hasFDerivAt
  have h2 := (hb.differentiable one_ne_zero x).hasFDerivAt
  have hm : HasFDerivAt (fun z => a z * b z) (a x • fderiv ℝ b x + b x • fderiv ℝ a x) x :=
    h1.mul h2
  rw [hm.fderiv]
  simp [mul_comm]

/-- **The scaling identity.** `A = s² · 1` and `Δ s = 0` on the collar, `w ∈ H¹₀(Q_L)`, `χ` and
`∇χ` zero on the core: `∫ ∇(s w) · ∇(s χ) = ∫ A ∇w · ∇χ`. -/
theorem h1AnisoBilin_harmonic_sq {L R : ℝ} (hL : 0 < L) {s : R3 → ℝ} (hs : ContDiff ℝ 2 s)
    (hharm : HarmonicOnWedgeCollar3D L R s) {A : AnisoMatR 3} (hA : WedgeSqCollar3D L R s A)
    {w : H1Box3 L} (hw : w ∈ H10Box3 L hL) {χ : R3 → ℝ} (hχ : ContDiff ℝ 2 χ)
    (hsχ : ContDiff ℝ 2 (fun x => s x * χ x))
    (hχ0 : ∀ x, WedgeCore3D R x → χ x = 0)
    (hgr : ∀ᵐ x ∂(μBox3 L), WedgeCore3D R x → gradVec χ x = 0) :
    h1AnisoBilin L (fun _ => 1) (h1MulSmooth L hs w)
        (embH1 L hL (fun x => s x * χ x) (hsχ.of_le (by norm_num))) =
      h1AnisoBilin L A w (embH1 L hL χ (hχ.of_le (by norm_num))) := by
  have hs1 : ContDiff ℝ 1 s := hs.of_le (by norm_num)
  have hχ1 : ContDiff ℝ 1 χ := hχ.of_le (by norm_num)
  have hsχ1 : ContDiff ℝ 1 (fun x => s x * χ x) := hsχ.of_le (by norm_num)
  have hη : ∀ k : Fin 3, ContDiff ℝ 1 (fun z => (s z * χ z) * gradVec s z k) := fun k =>
    hsχ1.mul (contDiff_gradVec_coord hs k)
  let v := h1MulSmooth L hs w
  let F : R3 → ℝ := fun x => ∑ k : Fin 3,
    (v.1 x : EuclideanSpace ℝ (Fin 4)) k.succ * gradVec (fun z => s z * χ z) x k
  let J : Fin 3 → R3 → ℝ := fun k x =>
    (w.1 x : EuclideanSpace ℝ (Fin 4)) k.succ * ((s x * χ x) * gradVec s x k) +
      (w.1 x : EuclideanSpace ℝ (Fin 4)) 0 * gradVec (fun z => (s z * χ z) * gradVec s z k) x k
  have hFi : Integrable F (μBox3 L) := integrable_finsetSum _ fun k _ =>
    (memLp_coord L v k.succ).integrable_mul
      (memLp_two_μBox3_of_continuous L (continuous_gradVec_coord_h1 hsχ1 k))
  have hJi : ∀ k, Integrable (J k) (μBox3 L) := fun k =>
    ((memLp_coord L w k.succ).integrable_mul
      (memLp_two_μBox3_of_continuous L (hη k).continuous)).add
      ((memLp_coord L w 0).integrable_mul
        (memLp_two_μBox3_of_continuous L (continuous_gradVec_coord_h1 (hη k) k)))
  have hJ0 : ∀ k, ∫ x, J k x ∂(μBox3 L) = 0 := fun k => h10_ibp_free_test hL hw (hη k) k
  have hLHS : h1AnisoBilin L (fun _ => 1) v (embH1 L hL (fun x => s x * χ x) hsχ1) =
      ∫ x, F x ∂(μBox3 L) := by
    unfold h1AnisoBilin
    refine integral_congr_ae ?_
    filter_upwards [(memLp_two_μBox3_of_continuous L (continuous_jet4 hsχ1)).coeFn_toLp] with x hx
    have hvec : (fun j : Fin 3 => ((embH1 L hL (fun x => s x * χ x) hsχ1).1 x :
        EuclideanSpace ℝ (Fin 4)) j.succ) = gradVec (fun z => s z * χ z) x := by
      funext j
      change ((memLp_two_μBox3_of_continuous L (continuous_jet4 hsχ1)).toLp
        (jet4 (fun z => s z * χ z)) x) j.succ = _
      rw [hx]; simp [jet4]
    rw [hvec, Matrix.one_mulVec]; rfl
  have hRHS : h1AnisoBilin L A w (embH1 L hL χ hχ1) =
      ∫ x, (F x - ∑ k : Fin 3, J k x) ∂(μBox3 L) := by
    unfold h1AnisoBilin
    refine integral_congr_ae ?_
    have hbox : ∀ᵐ x ∂(μBox3 L), x ∈ boxSetND b3 L :=
      ae_restrict_mem (measurableSet_boxSetND b3 L)
    filter_upwards [(memLp_two_μBox3_of_continuous L (continuous_jet4 hχ1)).coeFn_toLp, hA, hgr,
      h1MulSmooth_coeFn_ae L hs w, hbox] with x hx hAx hgx hvx hxb
    have hvec : (fun j : Fin 3 => ((embH1 L hL χ hχ1).1 x : EuclideanSpace ℝ (Fin 4)) j.succ) =
        gradVec χ x := by
      funext j
      change ((memLp_two_μBox3_of_continuous L (continuous_jet4 hχ1)).toLp (jet4 χ) x) j.succ = _
      rw [hx]; simp [jet4]
    have hvk : ∀ k : Fin 3, (v.1 x : EuclideanSpace ℝ (Fin 4)) k.succ =
        s x * (w.1 x : EuclideanSpace ℝ (Fin 4)) k.succ +
          (w.1 x : EuclideanSpace ℝ (Fin 4)) 0 * gradVec s x k := fun k => by
      change ((h1MulSmooth L hs w).1 x : EuclideanSpace ℝ (Fin 4)) k.succ = _
      rw [hvx]; simp [jet4Mul]
    have hg1 : ∀ k : Fin 3, gradVec (fun z => s z * χ z) x k =
        s x * gradVec χ x k + gradVec s x k * χ x := fun k => gradVec_mul hs1 hχ1 x k
    have hg2 : ∀ k : Fin 3, gradVec (fun z => (s z * χ z) * gradVec s z k) x k =
        (s x * χ x) * gradVec (fun z => gradVec s z k) x k +
          gradVec (fun z => s z * χ z) x k * gradVec s x k := fun k =>
      gradVec_mul hsχ1 (contDiff_gradVec_coord hs k) x k
    rw [hvec]
    simp only [F, J, hvk, hg2, hg1]
    by_cases hc : WedgeCore3D R x
    · simp [hχ0 x hc, hgx hc]
    · have hcol := not_wedgeCore3D hc
      have hl := hharm x hxb hcol
      rw [hAx hcol, Matrix.smul_mulVec, Matrix.one_mulVec]
      simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three] at hl ⊢
      linear_combination ((w.1 x : EuclideanSpace ℝ (Fin 4)) 0 * (s x * χ x)) * hl
  change h1AnisoBilin L (fun _ => 1) v (embH1 L hL (fun x => s x * χ x) hsχ1) = _
  rw [hLHS, hRHS, integral_sub hFi (integrable_finsetSum _ fun k _ => hJi k),
    integral_finsetSum _ fun k _ => hJi k, Finset.sum_eq_zero fun k _ => hJ0 k, sub_zero]

end Scaling

/-! ## Section 2: slab propagation for an abstract weakly harmonic `w` -/

section Propagation

/-- **`AH88W`'s slab propagation as a stand-alone lemma.** `w ∈ H¹₀(Q_L)`, `∫ ∇w · ∇φ = 0` for
every `C²` `φ` that is zero on the core together with its gradient and that either vanishes on
`∂Q_L` or vanishes on `∂Q_L` outside a front-face rectangle. Then `w = 0` a.e. on the four-face
collar. -/
theorem wedge_collar_vanish_of_patch
    {L R a₁ b₁ a₂ b₂ : ℝ} (hL : 0 < L) (hR : 0 ≤ R) (hRL : 2 * R < L)
    (ha₁ : -L / 2 ≤ a₁) (h1 : a₁ < b₁) (hb₁ : b₁ ≤ L / 2)
    (ha₂ : -L / 2 ≤ a₂) (h2 : a₂ < b₂) (hb₂ : b₂ ≤ L / 2)
    {w : H1Box3 L} (hw_H10 : w ∈ H10Box3 L hL)
    (hharm : ∀ (φ : R3 → ℝ) (hφ : ContDiff ℝ 2 φ), VanishesBoxBdryR L φ →
      (∀ x, WedgeCore3D R x → φ x = 0) →
      (∀ᵐ x ∂(μBox3 L), WedgeCore3D R x → gradVec φ x = 0) →
      h1AnisoBilin L (fun _ => 1) w (embH1 L hL φ (hφ.of_le (by norm_num))) = 0)
    (hpatch : ∀ (φ : R3 → ℝ) (hφ : ContDiff ℝ 2 φ), VanishesOutsidePatch3D L a₁ b₁ a₂ b₂ φ →
      (∀ x, WedgeCore3D R x → φ x = 0) →
      (∀ᵐ x ∂(μBox3 L), WedgeCore3D R x → gradVec φ x = 0) →
      h1AnisoBilin L (fun _ => 1) w (embH1 L hL φ (hφ.of_le (by norm_num))) = 0) :
    ∀ᵐ x ∂(μBox3 L), (R < x 0 ∨ R < -x 0 ∨ R < x 1 ∨ R < x 2) →
      (w.1 x : EuclideanSpace ℝ (Fin 4)) 0 = 0 := by
  have hR_lo : -L / 2 ≤ R := by linarith
  have hR_hi : R < L / 2 := by linarith
  have hharm_half : ∀ (j : Fin 3) (s : ℝ) (_hs : s = 1 ∨ s = -1)
      (_hcore : ∀ x : R3, WedgeCore3D R x → s * x j ≤ R)
      (φ : R3 → ℝ) (hφ : ContDiff ℝ 2 φ),
      VanishesBoxBdryR L φ → (∀ x : R3, s * x j ≤ R → φ x = 0) →
      h1AnisoBilin L (fun _ => 1) w (embH1 L hL φ (hφ.of_le (by norm_num))) = 0 :=
    fun j s hs hcore φ hφ hbdry hzero => by
      refine hharm φ hφ hbdry (fun x hx => hzero x (hcore x hx)) ?_
      filter_upwards [ae_gradVec_zero_of_zero_halfspace (L := L) hs j hzero] with x hx hc
      exact hx (hcore x hc)
  -- Step 1: Front slab `{x ∈ Q_L | R < x 0}` via `front_slab_vanish_of_patch_normal_zero`!
  have hvan_front : ∀ᵐ x ∂(volume.restrict (boxSetND b3 L ∩ {x : R3 | R < x 0})),
      (w.1 x : EuclideanSpace ℝ (Fin 4)) 0 = 0 := by
    refine front_slab_vanish_of_patch_normal_zero hL hR_lo hR_hi ha₁ h1 hb₁ ha₂ h2 hb₂ hw_H10
      (fun φ hφ hbdry hzero => hharm_half 0 1 (Or.inl rfl)
        (fun x hx => by rw [one_mul]; exact (abs_le.mp hx.1).2) φ hφ hbdry
        (fun x hx => hzero x (by linarith)))
      (fun χ η₁ η₂ hχ hη₁ hη₂ hχ0 hη₁0 hη₂0 => ?_)
    let φ : R3 → ℝ := fun x => χ (x 0) * η₁ (x 1) * η₂ (x 2)
    have hφ2 : ContDiff ℝ 2 φ :=
      ((hχ.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff).mul
        (hη₁.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff)).mul
        (hη₂.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff)
    have hRmid_ge : R ≤ (R + L / 2) / 2 := by linarith
    have hφ_half : ∀ x : R3, (1 : ℝ) * x 0 ≤ R → φ x = 0 := fun x hx => by
      dsimp only [φ]
      rw [hχ0 (x 0) (by linarith), zero_mul, zero_mul]
    have hgr : ∀ᵐ x ∂(μBox3 L), WedgeCore3D R x → gradVec φ x = 0 := by
      filter_upwards [ae_gradVec_zero_of_zero_halfspace (L := L) (Or.inl rfl) 0 hφ_half]
        with x hx hc
      exact hx (by rw [one_mul]; exact (abs_le.mp hc.1).2)
    have hφ_patch : VanishesOutsidePatch3D L a₁ b₁ a₂ b₂ φ :=
      vanishesOutsidePatch3D_separable (by linarith) ha₁ hb₁ ha₂ hb₂ hχ0 hη₁0 hη₂0
    exact hpatch φ hφ2 hφ_patch (fun x hx => hφ_half x (by
      rw [one_mul]; exact (abs_le.mp hx.1).2)) hgr
  -- Step 2: Generic face-propagation helper using `pullbackH1Face` +
  -- `front_slab_vanish_of_subbox_zero`!
  let R₁ : ℝ := (R + L / 2) / 2
  have hR₁_lt : R₁ < L / 2 := by dsimp only [R₁]; linarith
  have hface_harm : ∀ (j : Fin 3) (σ : Bool)
      (_hjσ : ∀ x : R3, WedgeCore3D R x → (if !σ then (-1 : ℝ) else 1) * x j ≤ R)
      (φ : R3 → ℝ) (hφ : ContDiff ℝ 2 φ),
      VanishesBoxBdryR L φ → (∀ x : R3, x 0 ≤ R → φ x = 0) →
      h1AnisoBilin L (fun _ => 1) (pullbackH1Face hL j σ w)
        (embH1 L hL φ (hφ.of_le (by norm_num))) = 0 := fun j σ hjσ φ hφ hbdry hzero => by
    rw [(pullbackH1Face_props hL j σ hw_H10).2.2 φ (hφ.of_le (by norm_num))]
    let ψ : R3 → ℝ := φ ∘ (faceIso j σ).symm
    have hψ2 : ContDiff ℝ 2 ψ :=
      hφ.comp (faceIso j σ).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff
    have hψ_bdry : VanishesBoxBdryR L ψ :=
      vanishesBoxBdryR_comp_faceIso_symm hL j σ hφ.continuous hbdry
    let s : ℝ := if !σ then -1 else 1
    have hs : s = 1 ∨ s = -1 := by dsimp only [s]; split_ifs <;> simp
    have hψ_zero : ∀ y : R3, s * y j ≤ R → ψ y = 0 := fun y hy => by
      dsimp only [ψ]
      refine hzero ((faceIso j σ).symm y) ?_
      rw [faceIso_symm_apply]
      simpa [s, Equiv.swap_apply_left] using hy
    exact hharm_half j s hs hjσ ψ hψ2 hψ_bdry hψ_zero
  -- Helper: pull `w0 = 0` a.e. on `S_target` back to `pullbackH1Face j σ w = 0` a.e. on `Bbox`,
  -- then push forward `pullbackH1Face j σ w = 0` a.e. on `S_front` back to `w0 = 0` a.e. on
  -- `{x ∈ Q_L | R < sgn(σ) * x j}`!
  have hprop_face : ∀ (j : Fin 3) (σ : Bool)
      (_hjσ : ∀ x : R3, WedgeCore3D R x → (if !σ then (-1 : ℝ) else 1) * x j ≤ R)
      (a₁' b₁' a₂' b₂' : ℝ)
      (_ha₁' : -L / 2 ≤ a₁') (_h1' : a₁' < b₁') (_hb₁' : b₁' ≤ L / 2)
      (_ha₂' : -L / 2 ≤ a₂') (_h2' : a₂' < b₂') (_hb₂' : b₂' ≤ L / 2)
      (S_src : Set R3) (_hS_meas : MeasurableSet S_src)
      (_hS_sub : S_src ⊆ boxSetND b3 L)
      (_hvan_src : ∀ᵐ x ∂(volume.restrict S_src), (w.1 x : EuclideanSpace ℝ (Fin 4)) 0 = 0)
      (_hmap_sub : ∀ x : R3, x 0 ∈ Set.Ioo R₁ (L / 2) → x 1 ∈ Set.Ioo a₁' b₁' →
        x 2 ∈ Set.Ioo a₂' b₂' → faceIso j σ x ∈ S_src),
      ∀ᵐ x ∂(volume.restrict
          (boxSetND b3 L ∩ {x : R3 | R < (if !σ then (-1 : ℝ) else 1) * x j})),
        (w.1 x : EuclideanSpace ℝ (Fin 4)) 0 = 0 :=
    fun j σ hjσ a₁' b₁' a₂' b₂' ha₁' h1' hb₁' ha₂' h2' hb₂' S_src hS_meas hS_sub hvan_src
      hmap_sub => by
      let T := faceIso j σ
      let w' := pullbackH1Face hL j σ w
      let Bbox : Set R3 :=
        {x : R3 | x 0 ∈ Set.Ioo R₁ (L / 2) ∧ x 1 ∈ Set.Ioo a₁' b₁' ∧ x 2 ∈ Set.Ioo a₂' b₂'}
      have hBbox_sub : Bbox ⊆ boxSetND b3 L := fun x hx k => by
        rw [show ⟪b3 k, x⟫ = x k by simp [b3, EuclideanSpace.inner_single_left]]
        fin_cases k
        · exact ⟨lt_of_le_of_lt (by dsimp only [R₁]; linarith) hx.1.1, hx.1.2.le⟩
        · exact ⟨lt_of_le_of_lt ha₁' hx.2.1.1, le_trans hx.2.1.2.le hb₁'⟩
        · exact ⟨lt_of_le_of_lt ha₂' hx.2.2.1, le_trans hx.2.2.2.le hb₂'⟩
      have hBbox_pre : Bbox ⊆ T ⁻¹' S_src := fun x hx => hmap_sub x hx.1 hx.2.1 hx.2.2
      have hmp_vol : MeasurePreserving T volume volume := T.measurePreserving
      have hvol_B : ∀ᵐ x ∂(volume.restrict Bbox),
          (w'.1 x : EuclideanSpace ℝ (Fin 4)) 0 = 0 := by
        have hval_B := ae_mono (Measure.restrict_mono hBbox_sub le_rfl)
          (pullbackH1Face_props hL j σ hw_H10).2.1
        have hzero_comp : ∀ᵐ x ∂(volume.restrict (T ⁻¹' S_src)),
            (w.1 (T x) : EuclideanSpace ℝ (Fin 4)) 0 = 0 := by
          have hmp_res : MeasurePreserving T
              (volume.restrict (T ⁻¹' S_src)) (volume.restrict S_src) :=
            hmp_vol.restrict_preimage hS_meas
          exact hmp_res.quasiMeasurePreserving.ae_eq_comp hvan_src
        have hzero_B := ae_mono (Measure.restrict_mono hBbox_pre le_rfl) hzero_comp
        filter_upwards [hval_B, hzero_B] with x hv hz
        rw [hv, hz]
      have hw'_front := front_slab_vanish_of_subbox_zero hL hR_lo hR_hi le_rfl hR₁_lt le_rfl
        ha₁' h1' hb₁' ha₂' h2' hb₂' (pullbackH1Face_props hL j σ hw_H10).1
        (hface_harm j σ hjσ) hvol_B
      -- Pull back from `S_front` via `T.symm` (maps `S_face` to `S_front`).
      let S_front : Set R3 := boxSetND b3 L ∩ {x : R3 | R < x 0}
      let S_face : Set R3 :=
        boxSetND b3 L ∩ {x : R3 | R < (if !σ then (-1 : ℝ) else 1) * x j}
      let openBox : Set R3 := {x : R3 | ∀ k : Fin 3, -L / 2 < x k ∧ x k < L / 2}
      have hSfront_meas : MeasurableSet S_front :=
        (measurableSet_boxSetND b3 L).inter
          (isOpen_lt continuous_const
            (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).measurableSet
      have hmp_symm : MeasurePreserving T.symm volume volume := T.symm.measurePreserving
      have hSf_sub : S_front ⊆ boxSetND b3 L := Set.inter_subset_left
      have hw'_eq : ∀ᵐ x ∂(volume.restrict S_front),
          (w.1 (T x) : EuclideanSpace ℝ (Fin 4)) 0 = 0 := by
        have hv := ae_mono (Measure.restrict_mono hSf_sub le_rfl)
          (pullbackH1Face_props hL j σ hw_H10).2.1
        filter_upwards [hv, hw'_front] with x h1x h2x
        rw [← h1x, h2x]
      have hsymm_ae : ∀ᵐ y ∂(volume.restrict (T.symm ⁻¹' S_front)),
          (w.1 y : EuclideanSpace ℝ (Fin 4)) 0 = 0 := by
        have hmp_res := hmp_symm.restrict_preimage hSfront_meas
        filter_upwards [hmp_res.quasiMeasurePreserving.ae_eq_comp hw'_eq] with y hy
        simpa [T.apply_symm_apply] using hy
      -- `S_face \ (T.symm ⁻¹' S_front)` lies inside the measure-zero boundary `boxSetND \ openBox`!
      have hopen_sub : openBox ∩ {x : R3 | R < (if !σ then (-1 : ℝ) else 1) * x j} ⊆
          T.symm ⁻¹' S_front := by
        intro y ⟨hyo, hyr⟩
        refine ⟨fun k => ?_, ?_⟩
        · rw [show ⟪b3 k, T.symm y⟫ = T.symm y k by simp [b3, EuclideanSpace.inner_single_left],
            faceIso_symm_apply]
          have hpk := hyo (Equiv.swap 0 j k)
          split_ifs <;> exact ⟨by linarith [hpk.1, hpk.2], by linarith [hpk.1, hpk.2]⟩
        · change R < T.symm y 0
          rw [faceIso_symm_apply]
          simpa [Equiv.swap_apply_left] using hyr
      have hdiff_null : volume (S_face \ (T.symm ⁻¹' S_front)) = 0 := by
        have hsub_bdry : S_face \ (T.symm ⁻¹' S_front) ⊆
            ⋃ k : Fin 3, {x : R3 | x k = L / 2} := by
          intro y ⟨hyf, hyn⟩
          by_cases hyo : y ∈ openBox
          · exact absurd (hopen_sub ⟨hyo, hyf.2⟩) hyn
          · simp only [openBox, Set.mem_ofPred_eq, not_forall, not_and_or, not_lt] at hyo
            obtain ⟨k, hk⟩ := hyo
            refine Set.mem_iUnion.mpr ⟨k, ?_⟩
            have hbk := hyf.1 k
            rw [show ⟪b3 k, y⟫ = y k by simp [b3, EuclideanSpace.inner_single_left]] at hbk
            rcases hk with hle | hge
            · exfalso; linarith [hbk.1]
            · exact le_antisymm hbk.2 hge
        refine measure_mono_null hsub_bdry (measure_iUnion_null fun k => ?_)
        have hfm : MeasurableSet {x : R3 | x k = L / 2} :=
          (isClosed_eq (EuclideanSpace.proj (𝕜 := ℝ) k).continuous continuous_const).measurableSet
        have hpre : boxCoordEquiv b3 ⁻¹' {x : R3 | x k = L / 2} =
            Set.univ.pi (fun m : Fin 3 => if m = k then {L / 2} else Set.univ) := by
          ext v; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ_pi]
          have hvk : (boxCoordEquiv b3 v) k = v k := by
            have h := boxCoordEquiv_inner b3 v k
            rwa [show ⟪b3 k, boxCoordEquiv b3 v⟫ = (boxCoordEquiv b3 v) k by
              simp [b3, EuclideanSpace.inner_single_left]] at h
          rw [hvk]
          constructor
          · intro h m; by_cases hmk : m = k <;> simp [hmk, h]
          · intro h; simpa using h k
        rw [← (measurePreserving_boxCoordEquiv b3).measure_preimage hfm.nullMeasurableSet, hpre,
          volume_pi_pi]
        exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp)
      have hSface_meas : MeasurableSet S_face :=
        (measurableSet_boxSetND b3 L).inter
          (isOpen_lt continuous_const
            (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) j).continuous)).measurableSet
      have hle_meas : volume.restrict S_face ≤ volume.restrict (T.symm ⁻¹' S_front) := by
        intro s
        have hsub : s ∩ S_face ⊆ (s ∩ (T.symm ⁻¹' S_front)) ∪ (S_face \ (T.symm ⁻¹' S_front)) := by
          intro x ⟨hxs, hxf⟩
          by_cases hxp : x ∈ T.symm ⁻¹' S_front
          · exact Or.inl ⟨hxs, hxp⟩
          · exact Or.inr ⟨hxf, hxp⟩
        rw [Measure.restrict_apply' hSface_meas,
          Measure.restrict_apply' (T.symm.continuous.measurable hSfront_meas)]
        calc volume (s ∩ S_face)
            ≤ volume ((s ∩ (T.symm ⁻¹' S_front)) ∪ (S_face \ (T.symm ⁻¹' S_front))) :=
              measure_mono hsub
          _ ≤ volume (s ∩ (T.symm ⁻¹' S_front)) + volume (S_face \ (T.symm ⁻¹' S_front)) :=
              measure_union_le _ _
          _ = volume (s ∩ (T.symm ⁻¹' S_front)) := by rw [hdiff_null, add_zero]
      exact ae_mono hle_meas hsymm_ae
  -- Step 3: Propagate to all 4 lateral slabs from the front slab, then to the back slab from
  -- the `+x₁` slab!
  have hface_box : ∀ (j : Fin 3) (σ : Bool) (x : R3),
      (∀ k : Fin 3, -L / 2 < x k ∧ x k < L / 2) → faceIso j σ x ∈ boxSetND b3 L :=
    fun j σ x hx k => by
      rw [show ⟪b3 k, faceIso j σ x⟫ = faceIso j σ x k by
        simp [b3, EuclideanSpace.inner_single_left], faceIso_apply]
      have hp := hx (Equiv.swap 0 j k)
      split_ifs <;> exact ⟨by linarith [hp.1, hp.2], by linarith [hp.1, hp.2]⟩
  have hopen_of_coords : ∀ (x : R3), (-L / 2 < x 0 ∧ x 0 < L / 2) →
      (-L / 2 < x 1 ∧ x 1 < L / 2) → (-L / 2 < x 2 ∧ x 2 < L / 2) →
      ∀ k : Fin 3, -L / 2 < x k ∧ x k < L / 2 := fun x h0 h1' h2' k => by
    fin_cases k
    · exact h0
    · exact h1'
    · exact h2'
  have hSfront_meas : MeasurableSet (boxSetND b3 L ∩ {x : R3 | R < x 0}) :=
    (measurableSet_boxSetND b3 L).inter
      (isOpen_lt continuous_const
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).measurableSet
  have hvan_1_pos : ∀ᵐ x ∂(volume.restrict (boxSetND b3 L ∩ {x : R3 | R < x 1})),
      (w.1 x : EuclideanSpace ℝ (Fin 4)) 0 = 0 := by
    have h := hprop_face 1 true (fun x hx => by simpa using hx.2.1) R (L / 2) (-L / 2) (L / 2)
      hR_lo hR_hi le_rfl le_rfl (by linarith)
      le_rfl (boxSetND b3 L ∩ {x : R3 | R < x 0}) hSfront_meas Set.inter_subset_left hvan_front
      (fun x hx0 hx1 hx2 =>
        ⟨hface_box 1 true x (hopen_of_coords x
            ⟨by dsimp only [R₁] at hx0; linarith [hx0.1], hx0.2⟩
            ⟨by linarith [hx1.1], hx1.2⟩ hx2),
          by change R < faceIso 1 true x 0; rw [faceIso_apply]; simp [hx1.1]⟩)
    simpa using h
  have hvan_2_pos : ∀ᵐ x ∂(volume.restrict (boxSetND b3 L ∩ {x : R3 | R < x 2})),
      (w.1 x : EuclideanSpace ℝ (Fin 4)) 0 = 0 := by
    have h := hprop_face 2 true (fun x hx => by simpa using hx.2.2) (-L / 2) (L / 2) R (L / 2)
      le_rfl (by linarith) le_rfl hR_lo hR_hi
      le_rfl (boxSetND b3 L ∩ {x : R3 | R < x 0}) hSfront_meas Set.inter_subset_left hvan_front
      (fun x hx0 hx1 hx2 =>
        ⟨hface_box 2 true x (hopen_of_coords x
            ⟨by dsimp only [R₁] at hx0; linarith [hx0.1], hx0.2⟩
            hx1 ⟨by linarith [hx2.1], hx2.2⟩),
          by change R < faceIso 2 true x 0; rw [faceIso_apply]; simp [hx2.1]⟩)
    simpa using h
  have hS1pos_meas : MeasurableSet (boxSetND b3 L ∩ {x : R3 | R < x 1}) :=
    (measurableSet_boxSetND b3 L).inter
      (isOpen_lt continuous_const
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous).measurableSet
  have hvan_0_neg : ∀ᵐ x ∂(volume.restrict (boxSetND b3 L ∩ {x : R3 | R < -x 0})),
      (w.1 x : EuclideanSpace ℝ (Fin 4)) 0 = 0 := by
    have h := hprop_face 0 false
      (fun x hx => by change (-1 : ℝ) * x 0 ≤ R; linarith [(abs_le.mp hx.1).1])
      R (L / 2) (-L / 2) (L / 2) hR_lo hR_hi le_rfl le_rfl (by linarith)
      le_rfl (boxSetND b3 L ∩ {x : R3 | R < x 1}) hS1pos_meas Set.inter_subset_left hvan_1_pos
      (fun x hx0 hx1 hx2 =>
        ⟨hface_box 0 false x (hopen_of_coords x
            ⟨by dsimp only [R₁] at hx0; linarith [hx0.1], hx0.2⟩
            ⟨by linarith [hx1.1], hx1.2⟩ hx2),
          by change R < faceIso 0 false x 1; rw [faceIso_apply]; simp [hx1.1]⟩)
    simpa using h
  -- Combine the 4 collared slabs.
  have to_imp : ∀ {S : Set R3}, MeasurableSet S →
      (∀ᵐ x ∂(volume.restrict (boxSetND b3 L ∩ S)), (w.1 x : EuclideanSpace ℝ (Fin 4)) 0 = 0) →
      ∀ᵐ x ∂(μBox3 L), x ∈ S → (w.1 x : EuclideanSpace ℝ (Fin 4)) 0 = 0 := by
    intro S hS hvan
    have heq : volume.restrict (boxSetND b3 L ∩ S) = (μBox3 L).restrict S := by
      rw [Set.inter_comm]; exact (Measure.restrict_restrict hS).symm
    rw [heq, ae_restrict_iff' hS] at hvan
    exact hvan
  have h0p := to_imp (isOpen_lt continuous_const
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).measurableSet hvan_front
  have h0n := to_imp (isOpen_lt continuous_const
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.neg)).measurableSet hvan_0_neg
  have h1p := to_imp (isOpen_lt continuous_const
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous).measurableSet hvan_1_pos
  have h2p := to_imp (isOpen_lt continuous_const
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous).measurableSet hvan_2_pos
  filter_upwards [h0p, h0n, h1p, h2p] with x f0p f0n f1p f2p hor
  rcases hor with h | h | h | h
  · exact f0p h
  · exact f0n h
  · exact f1p h
  · exact f2p h

end Propagation

/-! ## Section 3: one-sided upgrade -/

section Upgrade

/-- **One-sided upgrade.** Fix `g ∈ C²(ℝ³)`. If `⟨Λ_{A₁} g, φ⟩ = ⟨Λ_{A₂} g, φ⟩` for every `φ ∈ C²`
vanishing outside the front rectangle `{L/2} × (a₁, b₁) × (a₂, b₂)`, then the same holds for every
`h ∈ C²` vanishing on the two wedge faces. Collar value `s²`, `s > 0` harmonic there. -/
theorem weakAnisoDtNPairingMeas_eq_wedge_right_of_patch_sq
    {L R c_min C_max a₁ b₁ a₂ b₂ : ℝ} (hL : 0 < L) (hR : 0 ≤ R) (hRL : 2 * R < L)
    (hc_min : 0 < c_min)
    (ha₁ : -L / 2 ≤ a₁) (h1 : a₁ < b₁) (hb₁ : b₁ ≤ L / 2)
    (ha₂ : -L / 2 ≤ a₂) (h2 : a₂ < b₂) (hb₂ : b₂ ≤ L / 2)
    {s : R3 → ℝ} (hs : ContDiff ℝ 2 s) (hspos : ∀ x, 0 < s x)
    (hsharm : HarmonicOnWedgeCollar3D L R s)
    {A₁ A₂ : AnisoMatR 3}
    (hE₁ : IsMeasurableAnisoElliptic L c_min C_max A₁)
    (hE₂ : IsMeasurableAnisoElliptic L c_min C_max A₂)
    (hA₁ : WedgeSqCollar3D L R s A₁) (hA₂ : WedgeSqCollar3D L R s A₂)
    {g : R3 → ℝ} (hg : ContDiff ℝ 2 g)
    (hpatch_eq : ∀ (φ : R3 → ℝ) (hφ : ContDiff ℝ 2 φ),
      VanishesOutsidePatch3D L a₁ b₁ a₂ b₂ φ →
      weakAnisoDtNPairingMeas hL hc_min hE₁
          (embH1 L hL g (hg.of_le (by norm_num)))
          (embH1 L hL φ (hφ.of_le (by norm_num))) =
        weakAnisoDtNPairingMeas hL hc_min hE₂
          (embH1 L hL g (hg.of_le (by norm_num)))
          (embH1 L hL φ (hφ.of_le (by norm_num)))) :
    ∀ (h : R3 → ℝ) (hh : ContDiff ℝ 2 h), VanishesOnWedgeFaces3D L h →
      weakAnisoDtNPairingMeas hL hc_min hE₁
          (embH1 L hL g (hg.of_le (by norm_num)))
          (embH1 L hL h (hh.of_le (by norm_num))) =
        weakAnisoDtNPairingMeas hL hc_min hE₂
          (embH1 L hL g (hg.of_le (by norm_num)))
          (embH1 L hL h (hh.of_le (by norm_num))) := by
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  let eg : H1Box3 L := embH1 L hL g hg1
  let u₁ : H1Box3 L := weakAnisoDirichletLiftMeas hL hc_min hE₁ eg
  let u₂ : H1Box3 L := weakAnisoDirichletLiftMeas hL hc_min hE₂ eg
  let w : H1Box3 L := u₁ - u₂
  have hw_H10 : w ∈ H10Box3 L hL := by
    have h1_mem := weakAnisoDirichletLiftMeas_sub_mem hL hc_min hE₁ eg
    have h2_mem := weakAnisoDirichletLiftMeas_sub_mem hL hc_min hE₂ eg
    have hsub := (H10Box3 L hL).sub_mem h1_mem h2_mem
    have heq : (u₁ - eg) - (u₂ - eg) = w := by dsimp only [w]; abel
    rwa [heq] at hsub
  let v : H1Box3 L := h1MulSmooth L hs w
  have hv_H10 : v ∈ H10Box3 L hL := h1MulSmooth_mem_H10 hL hs hw_H10
  -- For `χ` vanishing with its gradient on the core,
  -- `∫ ∇(s w) · ∇(s χ) = Λ_{A₁}(g, χ) - Λ_{A₂}(g, χ)`.
  have hbilin_diff : ∀ (χ : R3 → ℝ) (hχ : ContDiff ℝ 2 χ)
      (hsχ : ContDiff ℝ 2 (fun x => s x * χ x)),
      (∀ x, WedgeCore3D R x → χ x = 0) →
      (∀ᵐ x ∂(μBox3 L), WedgeCore3D R x → gradVec χ x = 0) →
      h1AnisoBilin L (fun _ => 1) v
          (embH1 L hL (fun x => s x * χ x) (hsχ.of_le (by norm_num))) =
        weakAnisoDtNPairingMeas hL hc_min hE₁ eg (embH1 L hL χ (hχ.of_le (by norm_num))) -
          weakAnisoDtNPairingMeas hL hc_min hE₂ eg (embH1 L hL χ (hχ.of_le (by norm_num))) :=
    fun χ hχ hsχ hχ0 hgr => by
      rw [h1AnisoBilin_harmonic_sq hL hs hsharm hA₁ hw_H10 hχ hsχ hχ0 hgr,
        h1AnisoBilin_sub_left_meas hL hc_min hE₁]
      have h12 : h1AnisoBilin L A₁ u₂ (embH1 L hL χ (hχ.of_le (by norm_num))) =
          h1AnisoBilin L A₂ u₂ (embH1 L hL χ (hχ.of_le (by norm_num))) := by
        unfold h1AnisoBilin
        refine integral_congr_ae ?_
        filter_upwards [hA₁, hA₂, hgr, (memLp_two_μBox3_of_continuous L
          (continuous_jet4 (hχ.of_le (by norm_num)))).coeFn_toLp] with x hx1 hx2 hgx hcx
        have hvec : (fun j : Fin 3 => ((embH1 L hL χ (hχ.of_le (by norm_num))).1 x :
            EuclideanSpace ℝ (Fin 4)) j.succ) = gradVec χ x := by
          funext j
          change ((memLp_two_μBox3_of_continuous L
            (continuous_jet4 (hχ.of_le (by norm_num)))).toLp (jet4 χ) x) j.succ = _
          rw [hcx]; simp [jet4]
        rw [hvec]
        by_cases hc : WedgeCore3D R x
        · rw [hgx hc, Matrix.mulVec_zero, Matrix.mulVec_zero]
        · rw [hx1 (not_wedgeCore3D hc), hx2 (not_wedgeCore3D hc)]
      rw [h12]
      rfl
  have hsi : ContDiff ℝ 2 (fun x => (s x)⁻¹) := hs.inv fun x => (hspos x).ne'
  -- The same with `φ = s χ`, i.e. `χ = s⁻¹ φ`.
  have hbilin_inv : ∀ (φ : R3 → ℝ) (hφ : ContDiff ℝ 2 φ),
      (∀ x, WedgeCore3D R x → φ x = 0) →
      (∀ᵐ x ∂(μBox3 L), WedgeCore3D R x → gradVec φ x = 0) →
      h1AnisoBilin L (fun _ => 1) v (embH1 L hL φ (hφ.of_le (by norm_num))) =
        weakAnisoDtNPairingMeas hL hc_min hE₁ eg (embH1 L hL (fun x => (s x)⁻¹ * φ x)
            ((hsi.mul hφ).of_le (by norm_num))) -
          weakAnisoDtNPairingMeas hL hc_min hE₂ eg (embH1 L hL (fun x => (s x)⁻¹ * φ x)
            ((hsi.mul hφ).of_le (by norm_num))) := fun φ hφ hφ0 hgr => by
    have he : (fun x => s x * ((s x)⁻¹ * φ x)) = φ := funext fun x => by
      rw [← mul_assoc, mul_inv_cancel₀ (hspos x).ne', one_mul]
    have hgr' : ∀ᵐ x ∂(μBox3 L), WedgeCore3D R x →
        gradVec (fun z => (s z)⁻¹ * φ z) x = 0 := by
      filter_upwards [hgr] with x hx hc
      funext k
      rw [gradVec_mul (hsi.of_le (by norm_num)) (hφ.of_le (by norm_num)), hx hc, hφ0 x hc]
      simp
    have h := hbilin_diff (fun x => (s x)⁻¹ * φ x) (hsi.mul hφ) (hs.mul (hsi.mul hφ))
      (fun x hx => by simp only [hφ0 x hx, mul_zero]) hgr'
    simp only [he] at h
    exact h
  have hvan_collar := wedge_collar_vanish_of_patch hL hR hRL ha₁ h1 hb₁ ha₂ h2 hb₂ hv_H10
    (fun φ hφ hbdry hφ0 hgr => by
      have hbdry' : VanishesBoxBdryR L (fun x => (s x)⁻¹ * φ x) := fun k y hy => by
        obtain ⟨e1, e2⟩ := hbdry k y hy
        simp [e1, e2]
      have hmem := embH1_mem_H10Box3 hL (hsi.mul hφ) hbdry'
      have hz1 : weakAnisoDtNPairingMeas hL hc_min hE₁ eg _ = 0 :=
        weakAnisoDirichletLiftMeas_harmonic hL hc_min hE₁ eg _ hmem
      have hz2 : weakAnisoDtNPairingMeas hL hc_min hE₂ eg _ = 0 :=
        weakAnisoDirichletLiftMeas_harmonic hL hc_min hE₂ eg _ hmem
      rw [hbilin_inv φ hφ hφ0 hgr, hz1, hz2, sub_self])
    (fun φ hφ hφP hφ0 hgr => by
      have hφP' : VanishesOutsidePatch3D L a₁ b₁ a₂ b₂ (fun x => (s x)⁻¹ * φ x) := fun i y hy =>
        ⟨by simp only [(hφP i y hy).1, mul_zero],
          fun hi => by simp only [(hφP i y hy).2 hi, mul_zero]⟩
      rw [hbilin_inv φ hφ hφ0 hgr, hpatch_eq _ (hsi.mul hφ) hφP', sub_self])
  -- One-sided cutoff `ψ = B(x 0) (1 - B'(x 1)) (1 - B'(x 2))`.
  intro h hh hwedge
  let R₁ : ℝ := (R + L / 2) / 2
  have hR₁_lt : R₁ < L / 2 := by dsimp only [R₁]; linarith
  let R' : ℝ := (R + R₁) / 2
  have hR'_pos : 0 < R' := by dsimp only [R', R₁]; linarith
  have hR'_lt : R' < R₁ := by dsimp only [R', R₁]; linarith
  have hR_lt_R' : R < R' := by dsimp only [R', R₁]; linarith
  let B : ContDiffBump (0 : ℝ) := ⟨R', R₁, hR'_pos, hR'_lt⟩
  let B' : ContDiffBump (R₁ + L) := ⟨L, L + R₁ - R', hL, by linarith⟩
  -- `B' = 0` on `(-∞, R']` and `B' = 1` on `[R₁, L/2]`.
  have hB'_zero : ∀ t : ℝ, t ≤ R' → B' t = 0 := fun t ht => by
    refine B'.zero_of_le_dist ?_
    change L + R₁ - R' ≤ dist t (R₁ + L)
    rw [Real.dist_eq, abs_of_nonpos (by linarith)]; linarith
  have hB'_one : B' (L / 2) = 1 := by
    refine B'.one_of_mem_closedBall ?_
    rw [Metric.mem_closedBall, Real.dist_eq, abs_of_nonpos (by linarith)]
    change -(L / 2 - (R₁ + L)) ≤ L
    linarith
  let ψ : R3 → ℝ := fun x => B (x 0) * (1 - B' (x 1)) * (1 - B' (x 2))
  have hψ_c2 : ContDiff ℝ 2 ψ :=
    (((B.contDiff (n := 2)).comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff).mul
      (contDiff_const.sub
        ((B'.contDiff (n := 2)).comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff))).mul
      (contDiff_const.sub
        ((B'.contDiff (n := 2)).comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff))
  let h_col : R3 → ℝ := fun x => (1 - ψ x) * h x
  have hhcol_c2 : ContDiff ℝ 2 h_col := (contDiff_const.sub hψ_c2).mul hh
  have hhcol_c1 : ContDiff ℝ 1 h_col := hhcol_c2.of_le (by norm_num)
  have hdiff_c2 : ContDiff ℝ 2 (fun x => h x - h_col x) := hh.sub hhcol_c2
  have hcoord : ∀ (m : Fin 3) (r : ℝ) (y : Fin 2 → ℝ), boxPoint b3 m r y m = r := fun m r y => by
    have h' := boxPoint_inner_same b3 m r y
    rwa [show ⟪b3 m, boxPoint b3 m r y⟫ = boxPoint b3 m r y m by
      simp [b3, EuclideanSpace.inner_single_left]] at h'
  have hB_edge : ∀ r : ℝ, (r = L / 2 ∨ r = -L / 2) → B r = 0 := fun r hr => by
    refine B.zero_of_le_dist ?_
    rw [Real.dist_eq, sub_zero]
    change R₁ ≤ |r|
    rcases hr with rfl | rfl
    · rw [abs_of_pos (by linarith)]; exact hR₁_lt.le
    · rw [abs_of_neg (by linarith)]; linarith
  have hdiff_bdry : VanishesBoxBdryR L (fun x => h x - h_col x) := fun m y hy => by
    have hform : ∀ x : R3, h x - h_col x = ψ x * h x := fun x => by dsimp only [h_col]; ring
    simp only [hform]
    fin_cases m
    · constructor
      · change B (boxPoint b3 0 (L / 2) y 0) * _ * _ * _ = 0
        rw [hcoord 0, hB_edge _ (Or.inl rfl)]; ring
      · change B (boxPoint b3 0 (-L / 2) y 0) * _ * _ * _ = 0
        rw [hcoord 0, hB_edge _ (Or.inr rfl)]; ring
    · constructor
      · change _ * (1 - B' (boxPoint b3 1 (L / 2) y 1)) * _ * _ = 0
        rw [hcoord 1, hB'_one]; ring
      · change ψ (boxPoint b3 1 (-L / 2) y) * h (boxPoint b3 1 (-L / 2) y) = 0
        rw [(hwedge y hy).1, mul_zero]
    · constructor
      · change _ * _ * (1 - B' (boxPoint b3 2 (L / 2) y 2)) * _ = 0
        rw [hcoord 2, hB'_one]; ring
      · change ψ (boxPoint b3 2 (-L / 2) y) * h (boxPoint b3 2 (-L / 2) y) = 0
        rw [(hwedge y hy).2, mul_zero]
  have htrace_mem : embH1 L hL h (hh.of_le (by norm_num)) - embH1 L hL h_col hhcol_c1 ∈
      H10Box3 L hL := by
    have heq : embH1 L hL h (hh.of_le (by norm_num)) - embH1 L hL h_col hhcol_c1 =
        embH1 L hL (fun x => h x - h_col x) (hdiff_c2.of_le (by norm_num)) := by
      rw [← embH1_sub hL (hh.of_le (by norm_num)) hhcol_c1]; rfl
    rw [heq]
    exact embH1_mem_H10Box3 hL hdiff_c2 hdiff_bdry
  have hcongr1 := weakAnisoDtNPairingMeas_congr_trace hL hc_min hE₁
    (by simp : eg - eg ∈ H10Box3 L hL) htrace_mem
  have hcongr2 := weakAnisoDtNPairingMeas_congr_trace hL hc_min hE₂
    (by simp : eg - eg ∈ H10Box3 L hL) htrace_mem
  rw [hcongr1, hcongr2]
  -- On the open region `V = {|x 0| < R', x 1 < R', x 2 < R'}` (containing the core), `h_col = 0`.
  let V : Set R3 := {x : R3 | |x 0| < R' ∧ x 1 < R' ∧ x 2 < R'}
  have hV_open : IsOpen V :=
    (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.abs)
      continuous_const).inter
      ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous continuous_const).inter
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous continuous_const))
  have hhcol_V : ∀ x ∈ V, h_col x = 0 := fun x hx => by
    have hB0 : B (x 0) = 1 := B.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]; exact hx.1.le)
    dsimp only [h_col, ψ]
    rw [hB0, hB'_zero _ hx.2.1.le, hB'_zero _ hx.2.2.le]; ring
  -- `H = s h_col` also vanishes on `V`.
  let H : R3 → ℝ := fun x => s x * h_col x
  have hH_c2 : ContDiff ℝ 2 H := hs.mul hhcol_c2
  have hH_V : ∀ x ∈ V, H x = 0 := fun x hx => by dsimp only [H]; rw [hhcol_V x hx, mul_zero]
  have grad_zero : ∀ {f : R3 → ℝ}, (∀ x ∈ V, f x = 0) → ∀ x ∈ V, gradVec f x = 0 :=
    fun {f} hf x hx => by
      have hev : f =ᶠ[𝓝 x] (0 : R3 → ℝ) := Filter.eventually_of_mem (hV_open.mem_nhds hx) hf
      have hfd : fderiv ℝ f x = 0 := by rw [hev.fderiv_eq]; simp
      funext m; unfold gradVec; rw [hfd]; simp
  have hlap_V : ∀ x ∈ V, ∑ j : Fin 3, gradVec (fun z => gradVec H z j) x j = 0 := fun x hx =>
    Finset.sum_eq_zero fun j _ => by
      rw [grad_zero (fun z hz => by rw [grad_zero hH_V z hz]; rfl) x hx]; rfl
  have hcore_sub_V : ∀ x : R3, WedgeCore3D R x → x ∈ V := fun x hx =>
    ⟨lt_of_le_of_lt hx.1 hR_lt_R', lt_of_le_of_lt hx.2.1 hR_lt_R',
      lt_of_le_of_lt hx.2.2 hR_lt_R'⟩
  have hdiff0 : weakAnisoDtNPairingMeas hL hc_min hE₁ eg (embH1 L hL h_col hhcol_c1) -
      weakAnisoDtNPairingMeas hL hc_min hE₂ eg (embH1 L hL h_col hhcol_c1) = 0 := by
    rw [← hbilin_diff h_col hhcol_c2 hH_c2 (fun x hx => hhcol_V x (hcore_sub_V x hx))
        (Eventually.of_forall fun x hx => grad_zero hhcol_V x (hcore_sub_V x hx)),
      h10_green_laplacian_free_test hL hv_H10 hH_c2]
    suffices hint0 : ∫ x in boxSetND b3 L, (v.1 x : EuclideanSpace ℝ (Fin 4)) 0 *
        ∑ j : Fin 3, gradVec (fun z => gradVec H z j) x j = 0 by
      rw [hint0, neg_zero]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hvan_collar] with x hx
    simp only [Pi.zero_apply]
    by_cases hxV : x ∈ V
    · rw [hlap_V x hxV, mul_zero]
    · have hor : R < x 0 ∨ R < -x 0 ∨ R < x 1 ∨ R < x 2 := by
        simp only [V, Set.mem_ofPred_eq, not_and_or, not_lt] at hxV
        rcases hxV with h0 | h1x | h2x
        · rcases lt_or_ge (x 0) 0 with hn | hp
          · rw [abs_of_neg hn] at h0; exact Or.inr (Or.inl (by linarith))
          · rw [abs_of_nonneg hp] at h0; exact Or.inl (by linarith)
        · exact Or.inr (Or.inr (Or.inl (by linarith)))
        · exact Or.inr (Or.inr (Or.inr (by linarith)))
      rw [hx hor, zero_mul]
  exact sub_eq_zero.mp hdiff0

end Upgrade

/-! ## Section 4: Separate source and receiver patches -/

section Main

/-- **Tiny patches ⇒ wedge-class data, collar `s²` with `s > 0` harmonic there.** Separate
open source patch `Γ_D` and receiver patch `Γ_N`, each meeting the open front face (tiny or
disjoint allowed). Equal patch data
`(Γ_D, Γ_N)` gives equal pairings for all `C²` `g, h` vanishing on the two wedge faces. -/
theorem harmonic_sq_collar_patch_dtn_3D_H1
    {L R c_min C_max : ℝ} (hL : 0 < L) (hR : 0 ≤ R) (hRL : 2 * R < L) (hc_min : 0 < c_min)
    {ΓD ΓN : Set R3} (hDo : IsOpen ΓD) (hNo : IsOpen ΓN)
    {pD pN : R3} (hpD : pD ∈ ΓD) (hpN : pN ∈ ΓN)
    (hpD' : pD ∈ OpenFrontFace3D L) (hpN' : pN ∈ OpenFrontFace3D L)
    {s : R3 → ℝ} (hs : ContDiff ℝ 2 s) (hspos : ∀ x, 0 < s x)
    (hsharm : HarmonicOnWedgeCollar3D L R s)
    {A₁ A₂ : AnisoMatR 3}
    (hE₁ : IsMeasurableAnisoElliptic L c_min C_max A₁)
    (hE₂ : IsMeasurableAnisoElliptic L c_min C_max A₂)
    (hA₁ : WedgeSqCollar3D L R s A₁) (hA₂ : WedgeSqCollar3D L R s A₂)
    (hdata : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h),
      VanishesOnBdryOutside3D L ΓD g → VanishesOnBdryOutside3D L ΓN h →
      weakAnisoDtNPairingMeas hL hc_min hE₁
          (embH1 L hL g (hg.of_le (by norm_num)))
          (embH1 L hL h (hh.of_le (by norm_num))) =
        weakAnisoDtNPairingMeas hL hc_min hE₂
          (embH1 L hL g (hg.of_le (by norm_num)))
          (embH1 L hL h (hh.of_le (by norm_num)))) :
    ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h),
      VanishesOnWedgeFaces3D L g → VanishesOnWedgeFaces3D L h →
      weakAnisoDtNPairingMeas hL hc_min hE₁
          (embH1 L hL g (hg.of_le (by norm_num)))
          (embH1 L hL h (hh.of_le (by norm_num))) =
        weakAnisoDtNPairingMeas hL hc_min hE₂
          (embH1 L hL g (hg.of_le (by norm_num)))
          (embH1 L hL h (hh.of_le (by norm_num))) := by
  obtain ⟨a₁, b₁, a₂, b₂, ha₁, h1, hb₁, ha₂, h2, hb₂, hrectN⟩ :=
    exists_front_rect_subset_of_isOpen hNo hpN hpN'
  obtain ⟨c₁, d₁, c₂, d₂, hc₁, h1', hd₁, hc₂, h2', hd₂, hrectD⟩ :=
    exists_front_rect_subset_of_isOpen hDo hpD hpD'
  -- Pass 1: sources on `Γ_D`, receivers upgraded from the `Γ_N` rectangle to the wedge class.
  have hpass1 : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h),
      VanishesOnBdryOutside3D L ΓD g → VanishesOnWedgeFaces3D L h →
      weakAnisoDtNPairingMeas hL hc_min hE₁
          (embH1 L hL g (hg.of_le (by norm_num)))
          (embH1 L hL h (hh.of_le (by norm_num))) =
        weakAnisoDtNPairingMeas hL hc_min hE₂
          (embH1 L hL g (hg.of_le (by norm_num)))
          (embH1 L hL h (hh.of_le (by norm_num))) :=
    fun g h hg hh hgD hhw =>
      weakAnisoDtNPairingMeas_eq_wedge_right_of_patch_sq hL hR hRL hc_min ha₁ h1 hb₁ ha₂ h2 hb₂
        hs hspos hsharm hE₁ hE₂ hA₁ hA₂ hg
        (fun φ hφ hφP => hdata g φ hg hφ hgD
          (vanishesOnBdryOutside3D_of_vanishesOutsidePatch3D hrectN hφP)) h hh hhw
  -- Pass 2: any wedge-class source; the `Γ_D` rectangle in the right slot via symmetry.
  intro g h hg hh hgw hhw
  refine weakAnisoDtNPairingMeas_eq_wedge_right_of_patch_sq hL hR hRL hc_min hc₁ h1' hd₁ hc₂ h2' hd₂
    hs hspos hsharm hE₁ hE₂ hA₁ hA₂ hg (fun φ hφ hφP => ?_) h hh hhw
  rw [weakAnisoDtNPairingMeas_symm hL hc_min hE₁, weakAnisoDtNPairingMeas_symm hL hc_min hE₂]
  exact hpass1 φ g hφ hg (vanishesOnBdryOutside3D_of_vanishesOutsidePatch3D hrectD hφP) hgw

end Main

end MathlibExt.Analysis.Scattering.WedgeHarmonicCollarPatchCalderon3D
