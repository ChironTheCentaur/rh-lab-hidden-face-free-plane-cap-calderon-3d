/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.PlaneCapUnitCollarCalderon3D
public import MathlibExt.Analysis.Scattering.SineSeriesHarmonicSlab3D
public import MathlibExt.Analysis.PDE.SchrodingerUniqueContinuation3D
public import MathlibExt.Analysis.Scattering.TinyPatchHiddenFaceFreeCalderon3D

/-!
# Plane + cap Calderón with the `γ = 1` collar: physical data ⇒ the cube Schrödinger lift (AH96b)

`plane_cap_unit_collar_calderon_3D` (#1204) assumed two hypotheses:

* `hlift : HasWedgeSchrodingerLift L hL q̂₁ q̂₂ K` for the cube Liouville potentials
  `q̂_j = Δ√γ̂_j / √γ̂_j` of `γ̂_j = capHatCond … γ_j`, and
* `hucp : CubeSchrodingerUCP3D L`.

#1204's `_of_lift` forms already discharge `hucp` (#1206 via #1208); this file discharges
`hlift`. The conclusion `γ₁ = γ₂` on `Ω̄ = M(Q̄_L)` now follows from

* equal **physical** single-face variational Dirichlet-to-Neumann data on `Ω = M(Q_L)` (sources
  `g ∈ C²` arbitrary, receivers `φ ∈ C²` vanishing on `M` of the five unmeasured faces; the
  `capVarPair` form of #1151), and
* the physical collar `γ_j = 1` on `M(openCollar L δ)`,

with no condition on the hidden plane or the hidden cap.

## The catch, and how it is handled

The cube image of the physical collar `γ = 1` is `γ̂ = λ²` (`λ = r/‖· + b − p‖`), not `1`, so
AH95b's `hasWedgeSchrodingerLift_of_conductivity` (which needs `HasWedgeCollar`, i.e. `γ̂ = 1`)
does not apply. Its proof uses the collar in exactly two places, both through the Liouville
identity `∫ (∇u · ∇φ + q u φ) = ∫ γ ∇U · ∇(φ/√γ) + B(√γ, U, φ)`
(`weak_liouville_pairing_H1_bdry`), where `B = wedgeBdryTerm` is the boundary term
`∫_{∂Q} U φ ∂_ν √γ` in weak form. With only `γ̂₁ = γ̂₂` on the collar (`HasWedgeCollarEq`):

1. `B(√γ̂₁, U, φ) = B(√γ̂₂, U, φ)`: apply AH95b's `B = 0` to the auxiliary collared conductivity
   `γ* = (1 + ε(√γ̂₁ − √γ̂₂))²` (`= 1` on the collar) and use that `B` is linear in `s`
   (`wedgeBdryTerm_eq_of_collarEq`);
2. `B(s, U₁, φ) = B(s, U₂, φ)` since `U₁ − U₂ ∈ H¹₀` (`h10_ibp_free_test`);
3. `∫ γ̂₁ ∇U₁ · ∇(φ/√γ̂₁) = ∫ γ̂₂ ∇U₂ · ∇(φ/√γ̂₂)`: both are DtN pairings, equal by the data with
   the test `φ/√γ̂₁`, and `φ/√γ̂₁ − φ/√γ̂₂ ∈ H¹₀` (it vanishes on the collar faces and, through
   `φ`, on the hidden faces).

So the two Liouville pairings agree, which is the hypothesis `hpair` of AH95b's
`wedge_forward_lift_approx_L2_3D_of_pairing`; this gives `HasWedgeSchrodingerLift`.

The lift is fed to #1204's `plane_cap_unit_collar_calderon_3D_of_lift`, whose unique
continuation step is `cubeSchrodingerUCP3D_holds` (#1206 via #1208).

## Not covered here

Tiny (possibly disjoint) source / receiver patches: #1191 reached them through AH95's
patches ⇒ single-face step, which assumes the collar `γ̂ = 1`. That step is not redone for
`γ̂₁ = γ̂₂` here; the data below are single-face (the whole measured face `M({z 0 = L/2})`).
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.PlaneCapSchrodingerLift3D

open MeasureTheory EuclideanGeometry Metric Filter Topology
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.CalderonLiouvilleEIT
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D
open MathlibExt.Analysis.Scattering.PlaneCapCalderonInterior3D
open MathlibExt.Analysis.Scattering.NonVacuousPartialDataCalderon3D
open MathlibExt.Analysis.Scattering.PartialDataCalderon3DBukhgeimUhlmann
open MathlibExt.Analysis.Scattering.KSUSingleFaceCalderon3D
open MathlibExt.Analysis.Scattering.MultiFaceCornerReflectionCalderon3D
open MathlibExt.Analysis.Scattering.SineSeriesHarmonicSlab3D
open MathlibExt.Analysis.Scattering.PlaneCapInversionTransport3D
open MathlibExt.Analysis.Scattering.PlaneCapCalderon3D
open MathlibExt.Analysis.Scattering.PlaneCapCalderonMain3D
open MathlibExt.Analysis.Scattering.PlaneCapKelvinSchrodinger3D
open MathlibExt.Analysis.Scattering.WedgeSchrodingerLiftData3D
open MathlibExt.Analysis.Scattering.KenigSaloHybridHiddenFaceFree3D
open MathlibExt.Analysis.Scattering.PlaneCapUnitCollarCalderon3D
open MathlibExt.Analysis.Scattering.TinyPatchHiddenFaceFreeCalderon3D

/-! ## Section 1: small helpers -/

private lemma memLp_coord (L : ℝ) (u : H1Box3 L) (k : Fin 4) :
    MemLp (fun x => (u.1 x : EuclideanSpace ℝ (Fin 4)) k) 2 (μBox3 L) :=
  (Lp.memLp ((EuclideanSpace.proj (𝕜 := ℝ) k).compLpL 2 (μBox3 L) u.1)).ae_eq
    ((EuclideanSpace.proj (𝕜 := ℝ) k).coeFn_compLp u.1)

private lemma contDiff_gradVec_coord {s : R3 → ℝ} (hs : ContDiff ℝ 2 s) (k : Fin 3) :
    ContDiff ℝ 1 (fun z => gradVec s z k) :=
  (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k (1 : ℝ))).contDiff.comp
    (contDiff_succ_iff_fderiv.mp hs).2.2

/-- `gradVec` of `a + c (f − g)`. -/
private lemma gradVec_affine {f g : R3 → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (a c : ℝ) (x : R3) (k : Fin 3) :
    gradVec (fun z => a + c * (f z - g z)) x k = c * (gradVec f x k - gradVec g x k) := by
  unfold gradVec
  have hf' := (hf.differentiable one_ne_zero x).hasFDerivAt
  have hg' := (hg.differentiable one_ne_zero x).hasFDerivAt
  have h := ((hf'.sub hg').const_mul c).const_add a
  change fderiv ℝ (fun x => a + c * (f - g) x) x _ = _
  rw [h.fderiv]
  simp

private lemma integrableOn_bdryIntegrand {L : ℝ} {s : R3 → ℝ} (hs : ContDiff ℝ 2 s)
    (U : H1Box3 L) {φ : R3 → ℝ} (hφ : ContDiff ℝ 2 φ) (k : Fin 3) :
    IntegrableOn (fun x => (U.1 x : EuclideanSpace ℝ (Fin 4)) 0 *
        gradVec (fun z => φ z * gradVec s z k) x k +
      (U.1 x : EuclideanSpace ℝ (Fin 4)) k.succ * (φ x * gradVec s x k))
      (boxSetND b3 L) volume := by
  have hη : ContDiff ℝ 1 (fun z => φ z * gradVec s z k) :=
    (hφ.of_le (by norm_num)).mul (contDiff_gradVec_coord hs k)
  exact ((memLp_coord L U 0).integrable_mul
    (memLp_two_μBox3_of_continuous L (continuous_gradVec_coord_h1 hη k))).add
    ((memLp_coord L U k.succ).integrable_mul (memLp_two_μBox3_of_continuous L hη.continuous))

/-! ## Section 2: the boundary term is the same for two conductivities that agree on the collar -/

/-- **`B` depends only on `s` near the collar faces.** If `γ₁ = γ₂` on the wedge collar then
`wedgeBdryTerm L √γ₁ U φ = wedgeBdryTerm L √γ₂ U φ` for every `U ∈ H¹(Q_L)` and every `C²` `φ`
vanishing on the five unmeasured faces. Proof: AH95b's `B(√γ*, U, φ) = 0` for the collared
`γ* = (1 + ε(√γ₁ − √γ₂))²` (`ε = 1/(2√C_max)`), and `B` is affine in `s`. -/
theorem wedgeBdryTerm_eq_of_collarEq {L δ c_min C_max : ℝ} (hL : 0 < L) (hδ : 0 < δ)
    (hδL : δ < L / 2) (hc_min : 0 < c_min)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁ : ContDiff ℝ 2 γ₁) (hγ₂ : ContDiff ℝ 2 γ₂)
    (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hcolEq : HasWedgeCollarEq L δ γ₁ γ₂)
    (U : H1Box3 L) {φ : R3 → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hfive : VanishesFiveUnmeasuredFaces3D L φ) :
    wedgeBdryTerm L (fun x => Real.sqrt (γ₁ x)) U φ =
      wedgeBdryTerm L (fun x => Real.sqrt (γ₂ x)) U φ := by
  set s₁ : R3 → ℝ := fun x => Real.sqrt (γ₁ x)
  set s₂ : R3 → ℝ := fun x => Real.sqrt (γ₂ x)
  have hpos : ∀ {γ : R3 → ℝ}, (∀ x, c_min ≤ γ x ∧ γ x ≤ C_max) → ∀ x, 0 < γ x :=
    fun hb x => lt_of_lt_of_le hc_min (hb x).1
  have hsq : ∀ {γ : R3 → ℝ}, ContDiff ℝ 2 γ → (∀ x, c_min ≤ γ x ∧ γ x ≤ C_max) →
      ContDiff ℝ 2 (fun x => Real.sqrt (γ x)) := fun hγ hb =>
    contDiff_iff_contDiffAt.mpr fun z => hγ.contDiffAt.sqrt (hpos hb z).ne'
  have hs₁ : ContDiff ℝ 2 s₁ := hsq hγ₁ hbnd₁
  have hs₂ : ContDiff ℝ 2 s₂ := hsq hγ₂ hbnd₂
  have hC : 0 < C_max := lt_of_lt_of_le hc_min ((hbnd₁ 0).1.trans (hbnd₁ 0).2)
  have hsC : 0 < Real.sqrt C_max := Real.sqrt_pos.mpr hC
  set ε : ℝ := 1 / (2 * Real.sqrt C_max)
  have hε : 0 < ε := by positivity
  -- `|ε (s₁ - s₂)| ≤ 1/2`
  have hsle : ∀ {γ : R3 → ℝ}, (∀ x, c_min ≤ γ x ∧ γ x ≤ C_max) → ∀ x,
      0 ≤ Real.sqrt (γ x) ∧ Real.sqrt (γ x) ≤ Real.sqrt C_max := fun hb x =>
    ⟨Real.sqrt_nonneg _, Real.sqrt_le_sqrt (hb x).2⟩
  have hd : ∀ x, |ε * (s₁ x - s₂ x)| ≤ 1 / 2 := fun x => by
    obtain ⟨a0, a1⟩ := hsle hbnd₁ x; obtain ⟨b0, b1⟩ := hsle hbnd₂ x
    rw [abs_mul, abs_of_pos hε]
    have h1 : |s₁ x - s₂ x| ≤ Real.sqrt C_max := abs_le.mpr ⟨by linarith, by linarith⟩
    calc ε * |s₁ x - s₂ x| ≤ ε * Real.sqrt C_max := mul_le_mul_of_nonneg_left h1 hε.le
      _ = 1 / 2 := by simp only [ε]; field_simp
  set t : R3 → ℝ := fun x => 1 + ε * (s₁ x - s₂ x)
  have ht_lo : ∀ x, 1 / 2 ≤ t x := fun x => by
    have := (abs_le.mp (hd x)).1; simp only [t]; linarith
  have ht_hi : ∀ x, t x ≤ 3 / 2 := fun x => by
    have := (abs_le.mp (hd x)).2; simp only [t]; linarith
  set γs : R3 → ℝ := fun x => t x ^ 2
  have ht : ContDiff ℝ 2 t := contDiff_const.add (contDiff_const.mul (hs₁.sub hs₂))
  have hγs : ContDiff ℝ 2 γs := ht.pow 2
  have hbnds : ∀ x, (1 / 4 : ℝ) ≤ γs x ∧ γs x ≤ 9 / 4 := fun x => by
    have a := ht_lo x; have b := ht_hi x
    simp only [γs]; constructor <;> nlinarith
  have hcols : HasWedgeCollar L δ γs := fun x h1 h2 hc => by
    have h := hcolEq x h1 h2 hc
    simp only [γs, t, s₁, s₂, h, sub_self, mul_zero, add_zero, one_pow]
  have hsqrt : (fun x => Real.sqrt (γs x)) = t := funext fun x => by
    simp only [γs]; exact Real.sqrt_sq (by linarith [ht_lo x])
  have h0 := wedgeBdryTerm_eq_zero_of_wedgeCollar hL hδ hδL (by norm_num : (0 : ℝ) < 1 / 4)
    hγs hbnds hcols U hφ hfive
  rw [hsqrt] at h0
  -- `B(t) = ε (B(s₁) − B(s₂))`
  have hlin : wedgeBdryTerm L t U φ =
      ε * (wedgeBdryTerm L s₁ U φ - wedgeBdryTerm L s₂ U φ) := by
    unfold wedgeBdryTerm
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hg1 := contDiff_gradVec_coord hs₁ k
    have hg2 := contDiff_gradVec_coord hs₂ k
    have hη1 : ContDiff ℝ 1 (fun z => φ z * gradVec s₁ z k) := (hφ.of_le (by norm_num)).mul hg1
    have hη2 : ContDiff ℝ 1 (fun z => φ z * gradVec s₂ z k) := (hφ.of_le (by norm_num)).mul hg2
    have hgt : ∀ z, gradVec t z k = ε * (gradVec s₁ z k - gradVec s₂ z k) := fun z =>
      gradVec_affine (hs₁.of_le (by norm_num)) (hs₂.of_le (by norm_num)) 1 ε z k
    have hηt : (fun z => φ z * gradVec t z k) =
        fun z => 0 + ε * (φ z * gradVec s₁ z k - φ z * gradVec s₂ z k) := funext fun z => by
      rw [hgt]; ring
    have hgηt : ∀ x, gradVec (fun z => φ z * gradVec t z k) x k =
        ε * (gradVec (fun z => φ z * gradVec s₁ z k) x k -
          gradVec (fun z => φ z * gradVec s₂ z k) x k) := fun x => by
      rw [hηt]; exact gradVec_affine hη1 hη2 0 ε x k
    rw [← integral_sub (integrableOn_bdryIntegrand hs₁ U hφ k)
      (integrableOn_bdryIntegrand hs₂ U hφ k), ← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
    rw [hgηt x, hgt x]; ring
  rw [hlin] at h0
  have := (mul_eq_zero.mp h0).resolve_left hε.ne'
  linarith

/-- **`B` vanishes on `H¹₀`.** -/
theorem wedgeBdryTerm_eq_zero_of_mem_H10 {L : ℝ} (hL : 0 < L) {s : R3 → ℝ}
    (hs : ContDiff ℝ 2 s) {W : H1Box3 L} (hW : W ∈ H10Box3 L hL) {φ : R3 → ℝ}
    (hφ : ContDiff ℝ 2 φ) : wedgeBdryTerm L s W φ = 0 := by
  unfold wedgeBdryTerm
  refine Finset.sum_eq_zero fun k _ => ?_
  have hη : ContDiff ℝ 1 (fun z => φ z * gradVec s z k) :=
    (hφ.of_le (by norm_num)).mul (contDiff_gradVec_coord hs k)
  have h := h10_ibp_free_test hL hW hη k
  rw [← h]
  refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
  ring

/-- **`B` is additive in `U`.** -/
theorem wedgeBdryTerm_sub {L : ℝ} {s : R3 → ℝ} (hs : ContDiff ℝ 2 s) (U V : H1Box3 L)
    {φ : R3 → ℝ} (hφ : ContDiff ℝ 2 φ) :
    wedgeBdryTerm L s (U - V) φ = wedgeBdryTerm L s U φ - wedgeBdryTerm L s V φ := by
  unfold wedgeBdryTerm
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← integral_sub (integrableOn_bdryIntegrand hs U hφ k)
    (integrableOn_bdryIntegrand hs V hφ k)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub U.1 V.1] with x hx
  have hx' : ((U - V).1 x : EuclideanSpace ℝ (Fin 4)) = U.1 x - V.1 x := hx
  simp only [hx', PiLp.sub_apply]
  ring

/-! ## Section 3: the two Liouville pairings agree -/

/-- `∫ γ ∇U · ∇ψ` is the bilinear form against `embH1 ψ`. -/
private lemma bilin_eq_integral {L : ℝ} (hL : 0 < L) (γ : R3 → ℝ) (U : H1Box3 L) {ψ : R3 → ℝ}
    (hψ1 : ContDiff ℝ 1 ψ) :
    h1AnisoBilin L (isoMat3 γ) U (embH1 L hL ψ hψ1) =
      ∫ x in boxSetND b3 L, ∑ k : Fin 3,
        γ x * (U.1 x : EuclideanSpace ℝ (Fin 4)) k.succ * gradVec ψ x k := by
  unfold h1AnisoBilin
  refine integral_congr_ae ?_
  filter_upwards [(memLp_two_μBox3_of_continuous L (continuous_jet4 hψ1)).coeFn_toLp] with x hx
  change dotProduct (fun i : Fin 3 => (U.1 x : EuclideanSpace ℝ (Fin 4)) i.succ)
    ((isoMat3 γ x).mulVec (fun j : Fin 3 =>
      ((memLp_two_μBox3_of_continuous L (continuous_jet4 hψ1)).toLp (jet4 ψ) x) j.succ)) = _
  rw [hx]
  simp only [dotProduct, Matrix.mulVec, isoMat3, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, jet4, WithLp.ofLp_toLp, Fin.cases_succ]
  refine Finset.sum_congr rfl fun k _ => by ring

/-- **Equal Liouville pairings from equal DtN data and a collar on which `γ₁ = γ₂` (`AH96b`).**
This is the hypothesis `hpair` of `wedge_forward_lift_approx_L2_3D_of_pairing`. -/
theorem wedge_liouville_pairing_eq_of_collarEq {L δ c_min C_max : ℝ} (hL : 0 < L) (hδ : 0 < δ)
    (hδL : δ < L / 2) (hc_min : 0 < c_min)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁ : ContDiff ℝ 2 γ₁) (hγ₂ : ContDiff ℝ 2 γ₂)
    (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hcolEq : HasWedgeCollarEq L δ γ₁ γ₂)
    (hdtn : HasEqualWeakH1SingleFaceWedgeDtN hL hc_min hγ₁.continuous hγ₂.continuous hbnd₁ hbnd₂)
    {g : R3 → ℝ} (hg : ContDiff ℝ 2 g)
    (hgf1 : ∀ x : R3, x 1 = -L / 2 → g x = 0) (hgf2 : ∀ x : R3, x 2 = -L / 2 → g x = 0)
    (φ : R3 → ℝ) (hφ : ContDiff ℝ 2 φ) (hfive : VanishesFiveUnmeasuredFaces3D L φ) :
    let G := embH1 L hL g (hg.of_le (by norm_num))
    (∫ x in boxSetND e3 L, ∑ k : Fin 3,
        ((liouvilleLiftH1 hL hc_min hγ₂ hbnd₂ G).1 x : EuclideanSpace ℝ (Fin 4)) k.succ *
          gradVec φ x k) -
      (∫ x in boxSetND e3 L, ∑ k : Fin 3,
        ((liouvilleLiftH1 hL hc_min hγ₁ hbnd₁ G).1 x : EuclideanSpace ℝ (Fin 4)) k.succ *
          gradVec φ x k) =
      (∫ x in boxSetND e3 L, liouvillePotentialR γ₁ x *
        ((liouvilleLiftH1 hL hc_min hγ₁ hbnd₁ G).1 x : EuclideanSpace ℝ (Fin 4)) 0 * φ x) -
      (∫ x in boxSetND e3 L, liouvillePotentialR γ₂ x *
        ((liouvilleLiftH1 hL hc_min hγ₂ hbnd₂ G).1 x : EuclideanSpace ℝ (Fin 4)) 0 * φ x) := by
  intro G
  have hpos : ∀ {γ : R3 → ℝ}, (∀ x, c_min ≤ γ x ∧ γ x ≤ C_max) → ∀ x, 0 < γ x :=
    fun hb x => lt_of_lt_of_le hc_min (hb x).1
  have hsq : ∀ {γ : R3 → ℝ}, ContDiff ℝ 2 γ → (∀ x, c_min ≤ γ x ∧ γ x ≤ C_max) →
      ContDiff ℝ 2 (fun x => Real.sqrt (γ x)) := fun hγ hb =>
    contDiff_iff_contDiffAt.mpr fun z => hγ.contDiffAt.sqrt (hpos hb z).ne'
  have hψ : ∀ {γ : R3 → ℝ}, ContDiff ℝ 2 γ → (∀ x, c_min ≤ γ x ∧ γ x ≤ C_max) →
      ContDiff ℝ 2 (fun x => (Real.sqrt (γ x))⁻¹ * φ x) := fun {γ} hγ hb => by
    have hsi : ContDiff ℝ 2 (fun x => (Real.sqrt (γ x))⁻¹) :=
      contDiff_iff_contDiffAt.mpr fun z =>
        (contDiffAt_inv ℝ (Real.sqrt_pos.mpr (hpos hb z)).ne').comp z (hsq hγ hb).contDiffAt
    exact hsi.mul hφ
  have hψ₁ := hψ hγ₁ hbnd₁
  have hψ₂ := hψ hγ₂ hbnd₂
  set U₁ := weakAnisoDirichletLift hL hc_min (continuous_isoMat3 hγ₁.continuous)
    (isAnisoElliptic_isoMat3 hbnd₁) G
  set U₂ := weakAnisoDirichletLift hL hc_min (continuous_isoMat3 hγ₂.continuous)
    (isAnisoElliptic_isoMat3 hbnd₂) G
  have P₁ := weak_liouville_pairing_H1_bdry hL hc_min hγ₁ hbnd₁ G hφ
  have P₂ := weak_liouville_pairing_H1_bdry hL hc_min hγ₂ hbnd₂ G hφ
  simp only [] at P₁ P₂
  -- the bilinear parts are DtN pairings, equal by the data
  have hfiveψ : VanishesFiveUnmeasuredFaces3D L (fun x => (Real.sqrt (γ₁ x))⁻¹ * φ x) :=
    ⟨fun y hy => by simp only [hfive.1 y hy, mul_zero],
      fun y hy => ⟨by simp only [(hfive.2.1 y hy).1, mul_zero],
        by simp only [(hfive.2.1 y hy).2, mul_zero]⟩,
      fun y hy => ⟨by simp only [(hfive.2.2 y hy).1, mul_zero],
        by simp only [(hfive.2.2 y hy).2, mul_zero]⟩⟩
  have hd := hdtn g _ hg hψ₁ hgf1 hgf2 hfiveψ
  have hH10 := embH1_div_sqrt_sub_mem_H10 hL hδ hc_min hγ₁ hγ₂ hbnd₁ hbnd₂ hcolEq hφ hfive
    (hψ₁.of_le (by norm_num)) (hψ₂.of_le (by norm_num))
  have hharm := weakAnisoDirichletLift_harmonic hL hc_min (continuous_isoMat3 hγ₂.continuous)
    (isAnisoElliptic_isoMat3 hbnd₂) G _ hH10
  rw [h1AnisoBilin_sub_right hc_min (continuous_isoMat3 hγ₂.continuous)
    (isAnisoElliptic_isoMat3 hbnd₂)] at hharm
  have hbil : (∫ x in boxSetND b3 L, ∑ k : Fin 3,
        γ₁ x * (U₁.1 x : EuclideanSpace ℝ (Fin 4)) k.succ *
          gradVec (fun z => (Real.sqrt (γ₁ z))⁻¹ * φ z) x k) =
      ∫ x in boxSetND b3 L, ∑ k : Fin 3,
        γ₂ x * (U₂.1 x : EuclideanSpace ℝ (Fin 4)) k.succ *
          gradVec (fun z => (Real.sqrt (γ₂ z))⁻¹ * φ z) x k := by
    rw [← bilin_eq_integral hL γ₁ U₁ (hψ₁.of_le (by norm_num)),
      ← bilin_eq_integral hL γ₂ U₂ (hψ₂.of_le (by norm_num))]
    unfold weakAnisoDtNPairing at hd
    change h1AnisoBilin L (isoMat3 γ₁) U₁ _ = h1AnisoBilin L (isoMat3 γ₂) U₂ _ at hd
    rw [hd]; linarith
  -- the boundary terms agree
  have hU : U₁ - U₂ ∈ H10Box3 L hL := by
    have h1 := weakAnisoDirichletLift_sub_mem hL hc_min (continuous_isoMat3 hγ₁.continuous)
      (isAnisoElliptic_isoMat3 hbnd₁) G
    have h2 := weakAnisoDirichletLift_sub_mem hL hc_min (continuous_isoMat3 hγ₂.continuous)
      (isAnisoElliptic_isoMat3 hbnd₂) G
    have := (H10Box3 L hL).sub_mem h1 h2
    rwa [sub_sub_sub_cancel_right] at this
  have hB1 := wedgeBdryTerm_eq_of_collarEq hL hδ hδL hc_min hγ₁ hγ₂ hbnd₁ hbnd₂ hcolEq U₁ hφ hfive
  have hB2 := wedgeBdryTerm_sub (hsq hγ₂ hbnd₂) U₁ U₂ hφ
  rw [wedgeBdryTerm_eq_zero_of_mem_H10 hL (hsq hγ₂ hbnd₂) hU hφ] at hB2
  change (∫ x in boxSetND b3 L, ∑ k : Fin 3,
        ((h1MulSmooth L (hsq hγ₂ hbnd₂) U₂).1 x : EuclideanSpace ℝ (Fin 4)) k.succ *
          gradVec φ x k) -
      (∫ x in boxSetND b3 L, ∑ k : Fin 3,
        ((h1MulSmooth L (hsq hγ₁ hbnd₁) U₁).1 x : EuclideanSpace ℝ (Fin 4)) k.succ *
          gradVec φ x k) =
      (∫ x in boxSetND b3 L, liouvillePotentialR γ₁ x *
        ((h1MulSmooth L (hsq hγ₁ hbnd₁) U₁).1 x : EuclideanSpace ℝ (Fin 4)) 0 * φ x) -
      (∫ x in boxSetND b3 L, liouvillePotentialR γ₂ x *
        ((h1MulSmooth L (hsq hγ₂ hbnd₂) U₂).1 x : EuclideanSpace ℝ (Fin 4)) 0 * φ x)
  linarith

/-! ## Section 4: the Schrödinger lift for a collar on which `γ₁ = γ₂` -/

private lemma continuous_liouvillePotentialR {γ : R3 → ℝ} (hγ : ContDiff ℝ 2 γ)
    (hγp : ∀ x, 0 < γ x) : Continuous (liouvillePotentialR γ) := by
  have h1 : ∀ x, liouvillePotentialR γ x = (liouvillePotentialReal γ x).re := fun x => by
    rw [liouvillePotentialReal_eq_ofReal_R hγ hγp x, Complex.ofReal_re]
  rw [funext h1]
  have hsc := contDiff_realCondSqrt hγ hγp
  have hl : Continuous (Laplacian.laplacian (realCondSqrt γ)) := by
    rw [funext (laplacian_eq_sum_dirDeriv2 e3 (realCondSqrt γ))]
    exact continuous_finsetSum _ fun j _ => continuous_dirDeriv2 e3 j hsc
  exact Complex.continuous_re.comp (hl.div hsc.continuous (realCondSqrt_ne_zero hγp))

/-- **Conductivity single-face data with a collar on which `γ₁ = γ₂` give the Schrödinger lift
(`AH96b`).** Same `K = C_max² L⁴ / (144 c_min²)` as AH95b's
`hasWedgeSchrodingerLift_of_conductivity`, which is the special case `γ₁ = γ₂ = 1` on the
collar. -/
theorem hasWedgeSchrodingerLift_of_collarEq {L δ c_min C_max : ℝ} (hL : 0 < L) (hδ : 0 < δ)
    (hδL : δ < L / 2) (hc_min : 0 < c_min)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁ : ContDiff ℝ 2 γ₁) (hγ₂ : ContDiff ℝ 2 γ₂)
    (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hcolEq : HasWedgeCollarEq L δ γ₁ γ₂)
    (hdtn : HasEqualWeakH1SingleFaceWedgeDtN hL hc_min hγ₁.continuous hγ₂.continuous hbnd₁ hbnd₂) :
    HasWedgeSchrodingerLift L hL (ofRealPot (liouvillePotentialR γ₁))
      (ofRealPot (liouvillePotentialR γ₂)) (C_max ^ 2 * (L ^ 4 / (144 * c_min ^ 2))) := by
  have hγ₁pos : ∀ x, 0 < γ₁ x := fun x => lt_of_lt_of_le hc_min (hbnd₁ x).1
  have hγ₂pos : ∀ x, 0 < γ₂ x := fun x => lt_of_lt_of_le hc_min (hbnd₂ x).1
  have hcont : ∀ {γ : R3 → ℝ}, ContDiff ℝ 2 γ → (∀ x, 0 < γ x) →
      Continuous (liouvillePotentialReal γ) := fun hγ hp => by
    rw [funext (liouvillePotentialReal_eq_ofReal_R hγ hp)]
    exact Complex.continuous_ofReal.comp (continuous_liouvillePotentialR hγ hp)
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBox3 L).exists_bound_of_continuousOn
    (hcont hγ₁ hγ₁pos).continuousOn
  obtain ⟨M₂, hM₂⟩ := (isCompact_closedBox3 L).exists_bound_of_continuousOn
    (hcont hγ₂ hγ₂pos).continuousOn
  have he₁ : ofRealPot (liouvillePotentialR γ₁) = liouvillePotentialReal γ₁ :=
    funext fun x => (liouvillePotentialReal_eq_ofReal_R hγ₁ hγ₁pos x).symm
  have he₂ : ofRealPot (liouvillePotentialR γ₂) = liouvillePotentialReal γ₂ :=
    funext fun x => (liouvillePotentialReal_eq_ofReal_R hγ₂ hγ₂pos x).symm
  rw [he₁, he₂]
  intro η₁ v₁ hv₁ hf1 hf2 hres
  exact wedge_forward_lift_approx_L2_3D_of_pairing (M := max (max M₁ M₂) 0) hL hδ hδL hc_min
    (le_max_right _ _) hγ₁ hγ₂ hbnd₁ hbnd₂ hcolEq
    (fun x hx => (hM₁ x hx).trans ((le_max_left _ _).trans (le_max_left _ _)))
    (fun x hx => (hM₂ x hx).trans ((le_max_right _ _).trans (le_max_left _ _)))
    (fun hg hgf1 hgf2 φ hφ hfive => wedge_liouville_pairing_eq_of_collarEq hL hδ hδL hc_min
      hγ₁ hγ₂ hbnd₁ hbnd₂ hcolEq hdtn hg hgf1 hgf2 φ hφ hfive) hv₁ hf1 hf2 hres

/-! ## Section 5: plane + cap — physical data and the `γ = 1` collar give the lift -/

/-- `q̂ = capHatPot` is AH95b's `liouvillePotentialR` of `γ̂ = capHatCond`. -/
theorem capHatPot_eq_liouvillePotentialR {L : ℝ} (hL : 0 < L) {p : E3} {r : ℝ} (hr : r ≠ 0)
    {b : E3} (hpb : 2 * L < ‖p - b‖) {γ : E3 → ℝ} (hγ : ContDiff ℝ 2 γ) (hpos : ∀ x, 0 < γ x)
    (z : E3) : capHatPot hL p r b γ z = liouvillePotentialR (capHatCond hL p r b γ) z := by
  have hc := contDiff_capHatCond (r := r) hL hpb hγ
  have hp := capHatCond_pos hL hr hpb hγ hpos
  have hs := contDiff_sqrt_capHatCond hL hr hpb hγ hpos
  have h := liouvillePotentialReal_eq_ofReal_R hc hp z
  unfold liouvillePotentialReal liouvillePotential realCondSqrt at h
  have hl := hs.contDiffAt (x := z) |>.laplacian_CLM_comp_left (l := Complex.ofRealCLM)
  rw [show (fun x => ((Real.sqrt (capHatCond hL p r b γ x) : ℝ) : ℂ)) =
    Complex.ofRealCLM ∘ (fun y => Real.sqrt (capHatCond hL p r b γ y)) from rfl, hl] at h
  apply Complex.ofReal_injective
  rw [← h]
  unfold capHatPot liouvillePot
  simp [Complex.ofReal_div]

variable {ρ r L b₀ : ℝ}

/-- **The physical collar `γ = 1` makes the two cube conductivities agree on the cube collar.**
On `M(openCollar L δ)` both `γ_j = 1`, so `γ̂_j = 1 + ψ(λ² − 1)` there, the same for `j = 1, 2`
(and `γ̂_j = 1` where the cut-off `ψ` vanishes). The collar shrinks from `δ` to `δ/2` because
`openCollar` is open (strict inequalities) and `HasWedgeCollarEq` is closed. -/
theorem hasWedgeCollarEq_capHatCond (hL : 0 < L) {δ : ℝ} (hδ : 0 < δ) {γ₁ γ₂ : E3 → ℝ}
    (hcol₁ : ∀ z ∈ openCollar L δ, γ₁ (capMap ρ r L b₀ z) = 1)
    (hcol₂ : ∀ z ∈ openCollar L δ, γ₂ (capMap ρ r L b₀ z) = 1) :
    HasWedgeCollarEq L (δ / 2) (capHatCond hL (capPole ρ) r (capShift ρ r L b₀) γ₁)
      (capHatCond hL (capPole ρ) r (capShift ρ r L b₀) γ₂) := by
  intro z _ _ hc
  by_cases h0 : capCutoff hL z = 0
  · rw [capHatCond_eq_one_of_cutoff_zero hL h0, capHatCond_eq_one_of_cutoff_zero hL h0]
  · have hzo : z ∈ openCollar L δ := by
      refine ⟨mem_ball_zero_iff.mpr (norm_lt_of_capCutoff_ne_zero hL h0), ?_⟩
      rcases hc with h | h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (Or.inl (by linarith))
      · exact Or.inr (Or.inr (by linarith))
    have e : ∀ γ : E3 → ℝ, capHatCond hL (capPole ρ) r (capShift ρ r L b₀) γ z =
        1 + capCutoff hL z * (invFactor (capPole ρ) r (z + capShift ρ r L b₀) *
          γ (capMap ρ r L b₀ z) - 1) := fun γ => rfl
    rw [e, e, hcol₁ z hzo, hcol₂ z hzo]

/-- **Hidden plane + hidden spherical cap 3D Calderón with the standard collar `γ = 1`, from
physical single-face data, no named hypothesis (`AH96b`).** Frame of #1151: `p = capPole ρ`,
`M = capMap ρ r L b₀ = inversion p r (· + b)`, `2L < |b₀|`; `Ω = M(Q_L)` (`capDomain`) has the
hidden plane piece `M({z 1 = −L/2}) ⊂ {x 1 = 0}` and the hidden cap
`M({z 2 = −L/2}) ⊂ {‖x‖ = |ρ|}` on its boundary.

Hypotheses on the two `C²` positive conductivities `γ_j : ℝ³ → ℝ`:
* `hcol`: `γ_j = 1` on `M(openCollar L δ)` (the open `δ`-collar of the four accessible faces);
* NO condition on the hidden plane and NO condition (Robin or other) on the hidden cap;
* `hdata`: equal physical variational DtN data `capVarPair` on `Ω` for all `C²` sources `g` and
  all `C²` receivers `φ` vanishing on `M` of the five unmeasured faces (#1151's data, i.e. the
  measured surface is the whole face `M({z 0 = L/2})`).

Conclusion: `γ₁ = γ₂` on `Ω̄ = M(Q̄_L)`, hidden plane piece and hidden cap included. -/
theorem plane_cap_unit_collar_calderon_3D_of_data (hr : r ≠ 0) (hL : 0 < L) {δ : ℝ}
    (hδ : 0 < δ) (hδL : δ < L / 2) (hb : 2 * L < |b₀|)
    {γ₁ γ₂ : E3 → ℝ} (hγ₁ : ContDiff ℝ 2 γ₁) (hγ₂ : ContDiff ℝ 2 γ₂)
    (hpos₁ : ∀ x, 0 < γ₁ x) (hpos₂ : ∀ x, 0 < γ₂ x)
    (hcol₁ : ∀ z ∈ openCollar L δ, γ₁ (capMap ρ r L b₀ z) = 1)
    (hcol₂ : ∀ z ∈ openCollar L δ, γ₂ (capMap ρ r L b₀ z) = 1)
    (hdata : ∀ g φ : E3 → ℝ, ContDiff ℝ 2 g → ContDiff ℝ 2 φ →
      (∀ x ∈ capUnmeasured (capPole ρ) r (capShift ρ r L b₀) L, φ x = 0) →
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
  have hdtn := hasEqualWeakH1SingleFaceWedgeDtN_of_singleFace hL hc_min _ _
    (hasEqualWeakH1SingleFaceDtN_capHatCond hL hr hpb hc_min hγ₁ hγ₂ hbnd₁ hbnd₂ hdata)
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

/-- **Exterior case** (`ρ > 0`, `Ω` outside the ball `‖x‖ < ρ`). -/
theorem plane_cap_unit_collar_calderon_3D_of_data_exterior (_hρ : 0 < ρ) (hr : r ≠ 0)
    (hL : 0 < L) {δ : ℝ} (hδ : 0 < δ) (hδL : δ < L / 2) (hb : 2 * L < |b₀|)
    {γ₁ γ₂ : E3 → ℝ} (hγ₁ : ContDiff ℝ 2 γ₁) (hγ₂ : ContDiff ℝ 2 γ₂)
    (hpos₁ : ∀ x, 0 < γ₁ x) (hpos₂ : ∀ x, 0 < γ₂ x)
    (hcol₁ : ∀ z ∈ openCollar L δ, γ₁ (capMap ρ r L b₀ z) = 1)
    (hcol₂ : ∀ z ∈ openCollar L δ, γ₂ (capMap ρ r L b₀ z) = 1)
    (hdata : ∀ g φ : E3 → ℝ, ContDiff ℝ 2 g → ContDiff ℝ 2 φ →
      (∀ x ∈ capUnmeasured (capPole ρ) r (capShift ρ r L b₀) L, φ x = 0) →
      capVarPair (capDomain (capPole ρ) r (capShift ρ r L b₀) L)
          (capBoundary (capPole ρ) r (capShift ρ r L b₀) L) γ₁ g φ =
        capVarPair (capDomain (capPole ρ) r (capShift ρ r L b₀) L)
          (capBoundary (capPole ρ) r (capShift ρ r L b₀) L) γ₂ g φ) :
    ∀ x ∈ capMap ρ r L b₀ '' closedBox3 L, γ₁ x = γ₂ x :=
  plane_cap_unit_collar_calderon_3D_of_data hr hL hδ hδL hb hγ₁ hγ₂ hpos₁ hpos₂ hcol₁ hcol₂ hdata

/-- **Interior case** (`ρ = −s < 0`; `Ω` inside the closed ball `‖x‖ ≤ s`). -/
theorem plane_cap_unit_collar_calderon_3D_of_data_interior {s : ℝ} (hs : 0 < s) (hr : r ≠ 0)
    (hL : 0 < L) {δ : ℝ} (hδ : 0 < δ) (hδL : δ < L / 2) (hb : 2 * L < |b₀|)
    {γ₁ γ₂ : E3 → ℝ} (hγ₁ : ContDiff ℝ 2 γ₁) (hγ₂ : ContDiff ℝ 2 γ₂)
    (hpos₁ : ∀ x, 0 < γ₁ x) (hpos₂ : ∀ x, 0 < γ₂ x)
    (hcol₁ : ∀ z ∈ openCollar L δ, γ₁ (capMap (-s) r L b₀ z) = 1)
    (hcol₂ : ∀ z ∈ openCollar L δ, γ₂ (capMap (-s) r L b₀ z) = 1)
    (hdata : ∀ g φ : E3 → ℝ, ContDiff ℝ 2 g → ContDiff ℝ 2 φ →
      (∀ x ∈ capUnmeasured (capPole (-s)) r (capShift (-s) r L b₀) L, φ x = 0) →
      capVarPair (capDomain (capPole (-s)) r (capShift (-s) r L b₀) L)
          (capBoundary (capPole (-s)) r (capShift (-s) r L b₀) L) γ₁ g φ =
        capVarPair (capDomain (capPole (-s)) r (capShift (-s) r L b₀) L)
          (capBoundary (capPole (-s)) r (capShift (-s) r L b₀) L) γ₂ g φ) :
    (capMap (-s) r L b₀ '' closedBox3 L ⊆ closedBall (0 : E3) s) ∧
      ∀ x ∈ capMap (-s) r L b₀ '' closedBox3 L, γ₁ x = γ₂ x :=
  ⟨capMap_closedBox3_subset_closedBall hs hr hL hb,
    plane_cap_unit_collar_calderon_3D_of_data hr hL hδ hδL hb hγ₁ hγ₂ hpos₁ hpos₂ hcol₁ hcol₂
      hdata⟩

end MathlibExt.Analysis.Scattering.PlaneCapSchrodingerLift3D

end
