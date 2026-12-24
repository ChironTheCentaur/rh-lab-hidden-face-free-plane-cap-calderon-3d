/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.PlaneCapKelvinSchrodinger3D
public import MathlibExt.Analysis.Scattering.KenigSaloHybridHiddenFaceFree3D
public import MathlibExt.Analysis.Scattering.TinyPatchHiddenFaceFreeCalderon3D

/-!
# Hidden plane + spherical cap 3D Calderón with the standard `γ = 1` collar (AH96b, rung K5)

AH96 (#1151/#1175/#1191) needed, on the two hidden faces of `Ω = M(Q_L)`, a Neumann condition on the
plane `{x 1 = 0}` and the Robin condition `Dγ(x) x = −γ(x)` on the sphere `‖x‖ = |ρ|`, and a
background collar `γ = r²/‖x − p‖²`; `plane_cap_unit_collar_vacuous` (#1175) shows the Robin
condition rules out `γ = 1` next to the measured face.

Here, through the Schrödinger–Kelvin transport of `PlaneCapKelvinSchrodinger3D` and AH95b's
`hidden_face_free_schrodinger_calderon_3D` (which reflects the potential `q`, a `C⁰` function,
instead of the conductivity), the theorem holds with

* the **standard collar `γ_j = 1`** on `M` of the open 4-face collar `openCollar L δ`;
* **no condition at all** on the hidden plane or on the hidden cap.

**What is still a hypothesis (read before citing).**
* `hlift : HasWedgeSchrodingerLift …`: the cube-frame Schrödinger lift data for the transported
  potentials `q̂_j = Δ√γ̂_j / √γ̂_j` (AH95b's data predicate). Deriving it from physical
  Dirichlet-to-Neumann data on `Ω` (the Liouville step in the physical frame, where `γ = 1` on the
  collar, plus the Kelvin transport of the Schrödinger form,
  `setIntegral_kelvin_schrodinger_energy`)
  is the next rung and is NOT done here.
* `hucp : CubeSchrodingerUCP3D L` in the first three theorems: weak unique continuation for
  `Δ w = q w`. It is now PROVED (`TinyPatchHiddenFaceFreeCalderon3D.cubeSchrodingerUCP3D_holds`,
  #1206 via #1208), and the `_of_lift` forms below drop it: they assume only `hlift`.

The conclusion is `γ₁ = γ₂` on all of `M(closedBox3 L) = Ω̄`. Both signs of `ρ` are covered: `ρ > 0`
is the exterior case (#1151), `ρ < 0` the interior case (#1175, `Ω` inside the ball).
`plane_cap_unit_collar_witness` shows the hypotheses on the conductivity are met by a nonconstant
`γ` that VIOLATES #1191's Robin hypothesis.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.PlaneCapUnitCollarCalderon3D

open MeasureTheory EuclideanGeometry Metric Filter Topology
open _root_.InnerProductSpace
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.PartialDataCalderon3DBukhgeimUhlmann
open MathlibExt.Analysis.Scattering.MultiFaceCornerReflectionCalderon3D
open MathlibExt.Analysis.Scattering.KenigSaloHybridSingleFaceNoCollar3D
open MathlibExt.Analysis.Scattering.PlaneCapInversionTransport3D
open MathlibExt.Analysis.Scattering.PlaneCapCalderon3D
open MathlibExt.Analysis.Scattering.PlaneCapCalderonMain3D
open MathlibExt.Analysis.Scattering.PlaneCapCalderonInterior3D
open MathlibExt.Analysis.Scattering.PlaneCapKelvinSchrodinger3D
open MathlibExt.Analysis.Scattering.WedgeSchrodingerLiftData3D
open MathlibExt.Analysis.Scattering.KenigSaloHybridHiddenFaceFree3D
open scoped RealInnerProductSpace

/-! ## Section 1: `√γ̂` and its Schrödinger equation -/

theorem capHatCond_pos {L : ℝ} (hL : 0 < L) {p : E3} {r : ℝ} (hr : r ≠ 0) {b : E3}
    (hpb : 2 * L < ‖p - b‖) {γ : E3 → ℝ} (hγ : ContDiff ℝ 2 γ) (hpos : ∀ x, 0 < γ x) :
    ∀ z, 0 < capHatCond hL p r b γ z := by
  obtain ⟨m, M, hm, hB⟩ := exists_bounds_planeCapCond hL hr hpb hγ hpos
  exact fun z => lt_of_lt_of_le (lt_min one_pos hm) (capHatCond_bounds hL hB z).1

theorem contDiff_sqrt_capHatCond {L : ℝ} (hL : 0 < L) {p : E3} {r : ℝ} (hr : r ≠ 0) {b : E3}
    (hpb : 2 * L < ‖p - b‖) {γ : E3 → ℝ} (hγ : ContDiff ℝ 2 γ) (hpos : ∀ x, 0 < γ x) :
    ContDiff ℝ 2 (fun z => Real.sqrt (capHatCond hL p r b γ z)) :=
  contDiff_iff_contDiffAt.mpr fun z =>
    (contDiff_capHatCond hL hpb hγ).contDiffAt.sqrt (capHatCond_pos hL hr hpb hγ hpos z).ne'

/-- `Δ√γ̂ = q̂ · √γ̂` everywhere (definition of `q̂`, `√γ̂ > 0`). -/
theorem laplacian_sqrt_capHatCond {L : ℝ} (hL : 0 < L) {p : E3} {r : ℝ} (hr : r ≠ 0) {b : E3}
    (hpb : 2 * L < ‖p - b‖) {γ : E3 → ℝ} (hγ : ContDiff ℝ 2 γ) (hpos : ∀ x, 0 < γ x) (z : E3) :
    Laplacian.laplacian (fun z => Real.sqrt (capHatCond hL p r b γ z)) z =
      capHatPot hL p r b γ z * Real.sqrt (capHatCond hL p r b γ z) := by
  have hs : 0 < Real.sqrt (capHatCond hL p r b γ z) :=
    Real.sqrt_pos.mpr (capHatCond_pos hL hr hpb hγ hpos z)
  unfold capHatPot liouvillePot
  field_simp

/-! ## Section 2: the closed cube is in the closure of the half-open box -/

theorem mem_closure_boxSetND {L : ℝ} (hL : 0 < L) {x : E3} (hx : x ∈ closedBox3 L) :
    x ∈ closure (boxSetND b3 L) := by
  have ht : Tendsto (fun c : ℝ => c • x) (𝓝[<] 1) (𝓝 x) := by
    have h : Continuous fun c : ℝ => c • x := continuous_id.smul continuous_const
    have := h.tendsto 1
    rw [one_smul] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with c hc
  rw [mem_boxSetND_iff']
  intro j
  have h := mem_closedBox3_iff'.mp hx j
  simp only [PiLp.smul_apply, smul_eq_mul]
  obtain ⟨hc0, hc1⟩ := hc
  constructor <;> nlinarith [h.1, h.2]

/-! ## Section 3: the main theorem -/

/-- A small ball inside the half-open box and inside the open collar. -/
private lemma collar_ball_subset {L δ : ℝ} (hL : 0 < L) (hδ : 0 < δ) (hδL : δ < L / 2) :
    ball (mkR3 (L / 2 - δ / 2) 0 0) (δ / 4) ⊆ boxSetND b3 L ∩ openCollar L δ := by
  intro y hy
  have hd : ‖y - mkR3 (L / 2 - δ / 2) 0 0‖ < δ / 4 := by rw [← dist_eq_norm]; exact hy
  have hc : ∀ j : Fin 3, |y j - mkR3 (L / 2 - δ / 2) 0 0 j| < δ / 4 := fun j => by
    have := PiLp.norm_apply_le (y - mkR3 (L / 2 - δ / 2) 0 0) j
    simp only [Real.norm_eq_abs, PiLp.sub_apply] at this
    linarith
  have h0 := abs_lt.mp (hc 0); have h1 := abs_lt.mp (hc 1); have h2 := abs_lt.mp (hc 2)
  simp only [mkR3_apply_0, mkR3_apply_1, mkR3_apply_2, sub_zero] at h0 h1 h2
  have hx0 : ‖mkR3 (L / 2 - δ / 2) 0 0‖ = L / 2 - δ / 2 := by
    have : ‖mkR3 (L / 2 - δ / 2) 0 0‖ ^ 2 = (L / 2 - δ / 2) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [mkR3_apply_0, mkR3_apply_1, mkR3_apply_2]
    have hpos : 0 ≤ L / 2 - δ / 2 := by linarith
    nlinarith [norm_nonneg (mkR3 (L / 2 - δ / 2) 0 0), sq_nonneg (‖mkR3 (L / 2 - δ / 2) 0 0‖ -
      (L / 2 - δ / 2)), sq_nonneg (‖mkR3 (L / 2 - δ / 2) 0 0‖ + (L / 2 - δ / 2))]
  refine ⟨?_, ?_, Or.inl ?_⟩
  · rw [mem_boxSetND_iff']
    intro j; fin_cases j <;> simp <;> constructor <;> linarith
  · rw [mem_ball_zero_iff]
    have := norm_le_norm_add_norm_sub' y (mkR3 (L / 2 - δ / 2) 0 0)
    linarith
  · rw [abs_of_pos (by linarith)]; linarith

/-- **Hidden plane + hidden spherical cap 3D Calderón with the standard collar `γ = 1` and no
hidden-face condition.** Frame of #1151: `p = capPole ρ`,
`M = capMap ρ r L b₀ = inversion p r (· + b)`, `2L < |b₀|`; `Ω = M(Q_L)` has the hidden plane
piece `M({z 1 = −L/2}) ⊂ {x 1 = 0}` and the hidden cap
`M({z 2 = −L/2}) ⊂ {‖x‖ = |ρ|}` on its boundary (exterior case `ρ > 0`, interior case `ρ < 0`).

Hypotheses on the two `C²` positive conductivities `γ_j : ℝ³ → ℝ`:
* `hcol`: `γ_j = 1` on `M(openCollar L δ)` (the four accessible faces' `δ`-collar, as an open set);
* NO condition on the hidden plane, NO Robin condition on the cap;
* `hlift`: AH95b's cube-frame lift data for `q̂_j = capHatPot` (see the module docstring: this is
  the remaining data hypothesis, not physical DtN data);
* `hucp`: weak unique continuation on the cube (named classical Prop).

Conclusion: `γ₁ = γ₂` on `Ω̄ = M(closedBox3 L)`. -/
theorem plane_cap_unit_collar_calderon_3D {ρ r L δ b₀ K : ℝ} (hr : r ≠ 0) (hL : 0 < L)
    (hδ : 0 < δ) (hδL : δ < L / 2) (hb : 2 * L < |b₀|) (hK : 0 < K)
    {γ₁ γ₂ : E3 → ℝ} (hγ₁ : ContDiff ℝ 2 γ₁) (hγ₂ : ContDiff ℝ 2 γ₂)
    (hpos₁ : ∀ x, 0 < γ₁ x) (hpos₂ : ∀ x, 0 < γ₂ x)
    (hcol₁ : ∀ z ∈ openCollar L δ, γ₁ (capMap ρ r L b₀ z) = 1)
    (hcol₂ : ∀ z ∈ openCollar L δ, γ₂ (capMap ρ r L b₀ z) = 1)
    (hlift : HasWedgeSchrodingerLift L hL
      (ofRealPot (capHatPot hL (capPole ρ) r (capShift ρ r L b₀) γ₁))
      (ofRealPot (capHatPot hL (capPole ρ) r (capShift ρ r L b₀) γ₂)) K)
    (hucp : CubeSchrodingerUCP3D L) :
    ∀ x ∈ capMap ρ r L b₀ '' closedBox3 L, γ₁ x = γ₂ x := by
  set p := capPole ρ
  set b := capShift ρ r L b₀
  have hpb : 2 * L < ‖p - b‖ := norm_capPole_sub_capShift_gt hb
  set q₁ := capHatPot hL p r b γ₁
  set q₂ := capHatPot hL p r b γ₂
  -- Step 1: AH95b on the cube: `q̂₁ = q̂₂` on the closed cube.
  have hq : ∀ x ∈ closedBox3 L, q₁ x = q₂ x :=
    hidden_face_free_schrodinger_calderon_3D hL hδ hδL hK
      (continuous_capHatPot hL hr hpb hγ₁ hpos₁) (continuous_capHatPot hL hr hpb hγ₂ hpos₂)
      (fun x hx _ _ hc => capHatPot_eq_zero_of_collar hL hpb hcol₁ hx hc)
      (fun x hx _ _ hc => capHatPot_eq_zero_of_collar hL hpb hcol₂ hx hc) hlift
  -- Step 2: `w = √γ̂₁ − √γ̂₂` solves `Δ w = q̂₁ w` on the box and vanishes on a collar ball.
  set s₁ := fun z => Real.sqrt (capHatCond hL p r b γ₁ z)
  set s₂ := fun z => Real.sqrt (capHatCond hL p r b γ₂ z)
  have hs₁ : ContDiff ℝ 2 s₁ := contDiff_sqrt_capHatCond hL hr hpb hγ₁ hpos₁
  have hs₂ : ContDiff ℝ 2 s₂ := contDiff_sqrt_capHatCond hL hr hpb hγ₂ hpos₂
  set w : E3 → ℂ := fun z => ((s₁ z - s₂ z : ℝ) : ℂ)
  have hw : ContDiff ℝ 2 w := Complex.ofRealCLM.contDiff.comp (hs₁.sub hs₂)
  have hlapw : ∀ z, Laplacian.laplacian w z =
      ((Laplacian.laplacian s₁ z - Laplacian.laplacian s₂ z : ℝ) : ℂ) := by
    intro z
    have h := (hs₁.sub hs₂).contDiffAt (x := z) |>.laplacian_CLM_comp_left (l := Complex.ofRealCLM)
    rw [show w = Complex.ofRealCLM ∘ (fun z => s₁ z - s₂ z) from rfl, h, Function.comp_apply,
      show (fun z => s₁ z - s₂ z) = s₁ - s₂ from rfl, hs₁.contDiffAt.laplacian_sub hs₂.contDiffAt]
    rfl
  have heqn : ∀ x ∈ boxSetND e3 L, Laplacian.laplacian w x = ofRealPot q₁ x * w x := by
    intro x hx
    have hxc : x ∈ closedBox3 L := boxSetND_subset_closedBox3 L hx
    have hq' : capHatPot hL p r b γ₂ x = capHatPot hL p r b γ₁ x := (hq x hxc).symm
    rw [hlapw, laplacian_sqrt_capHatCond hL hr hpb hγ₁ hpos₁,
      laplacian_sqrt_capHatCond hL hr hpb hγ₂ hpos₂, hq']
    simp only [ofRealPot, w, s₁, s₂, q₁]
    push_cast; ring
  have hball := collar_ball_subset hL hδ hδL
  have hw0 : ∀ x ∈ ball (mkR3 (L / 2 - δ / 2) 0 0) (δ / 4), w x = 0 := by
    intro x hx
    obtain ⟨hxb, hxo⟩ := hball hx
    have hxc : x ∈ closedBox3 L := boxSetND_subset_closedBox3 L hxb
    have hc : ∀ {γ : E3 → ℝ}, (∀ z ∈ openCollar L δ, γ (capMap ρ r L b₀ z) = 1) →
        capHatCond hL p r b γ x = invFactor p r (x + b) := fun hcol => by
      rw [capHatCond_eq_of_mem_closedBox3 hL hxc, planeCapCond, invCond,
        show inversion p r (x + b) = capMap ρ r L b₀ x from rfl, hcol x hxo, mul_one]
    simp only [w, s₁, s₂, hc hcol₁, hc hcol₂, sub_self, Complex.ofReal_zero]
  have hwbox := hucp (ofRealPot q₁) w (continuous_ofRealPot
    (continuous_capHatPot hL hr hpb hγ₁ hpos₁)) hw heqn _ _ (by positivity)
    (fun y hy => (hball hy).1) hw0
  -- Step 3: extend `w = 0` to the closed cube, then read off `γ₁ = γ₂`.
  have hclosed : IsClosed {z : E3 | w z = 0} := isClosed_eq hw.continuous continuous_const
  rintro _ ⟨z, hz, rfl⟩
  have hwz : w z = 0 := by
    have hsub : boxSetND b3 L ⊆ {z : E3 | w z = 0} := fun y hy => hwbox y hy
    exact closure_minimal hsub hclosed (mem_closure_boxSetND hL hz)
  have hs : s₁ z = s₂ z := by
    have : ((s₁ z - s₂ z : ℝ) : ℂ) = 0 := hwz
    rw [Complex.ofReal_eq_zero, sub_eq_zero] at this
    exact this
  have hpos₁' := capHatCond_pos hL hr hpb hγ₁ hpos₁ z
  have hpos₂' := capHatCond_pos hL hr hpb hγ₂ hpos₂ z
  have hcc : capHatCond hL p r b γ₁ z = capHatCond hL p r b γ₂ z := by
    have := congrArg (· ^ 2) hs
    simp only [s₁, s₂, Real.sq_sqrt hpos₁'.le, Real.sq_sqrt hpos₂'.le] at this
    exact this
  rw [capHatCond_eq_of_mem_closedBox3 hL hz, capHatCond_eq_of_mem_closedBox3 hL hz,
    planeCapCond, planeCapCond, invCond, invCond] at hcc
  have hzb : z ∈ ball (0 : E3) L := by
    have h := norm_lt_of_capCutoff_ne_zero hL (z := z)
      (by rw [capCutoff_eq_one_of_mem_closedBox3 hL hz]; exact one_ne_zero)
    exact mem_ball_zero_iff.mpr h
  have hf := invFactor_pos (p := p) hr (shift_ne_pole' (ρ := ρ) (r := r) hb hzb)
  exact mul_left_cancel₀ hf.ne' hcc

/-- **Exterior case** (`ρ > 0`, `Ω` outside the ball `‖x‖ < ρ`, #1151's geometry). -/
theorem plane_cap_unit_collar_calderon_3D_exterior {ρ r L δ b₀ K : ℝ} (_hρ : 0 < ρ) (hr : r ≠ 0)
    (hL : 0 < L) (hδ : 0 < δ) (hδL : δ < L / 2) (hb : 2 * L < |b₀|) (hK : 0 < K)
    {γ₁ γ₂ : E3 → ℝ} (hγ₁ : ContDiff ℝ 2 γ₁) (hγ₂ : ContDiff ℝ 2 γ₂)
    (hpos₁ : ∀ x, 0 < γ₁ x) (hpos₂ : ∀ x, 0 < γ₂ x)
    (hcol₁ : ∀ z ∈ openCollar L δ, γ₁ (capMap ρ r L b₀ z) = 1)
    (hcol₂ : ∀ z ∈ openCollar L δ, γ₂ (capMap ρ r L b₀ z) = 1)
    (hlift : HasWedgeSchrodingerLift L hL
      (ofRealPot (capHatPot hL (capPole ρ) r (capShift ρ r L b₀) γ₁))
      (ofRealPot (capHatPot hL (capPole ρ) r (capShift ρ r L b₀) γ₂)) K)
    (hucp : CubeSchrodingerUCP3D L) :
    ∀ x ∈ capMap ρ r L b₀ '' closedBox3 L, γ₁ x = γ₂ x :=
  plane_cap_unit_collar_calderon_3D hr hL hδ hδL hb hK hγ₁ hγ₂ hpos₁ hpos₂ hcol₁ hcol₂ hlift hucp

/-- **Interior case** (`ρ = −s < 0`, south pole; `Ω` inside the closed ball `‖x‖ ≤ s`, #1175's
geometry: `capMap_closedBox3_subset_closedBall`). -/
theorem plane_cap_unit_collar_calderon_3D_interior {s r L δ b₀ K : ℝ} (hs : 0 < s) (hr : r ≠ 0)
    (hL : 0 < L) (hδ : 0 < δ) (hδL : δ < L / 2) (hb : 2 * L < |b₀|) (hK : 0 < K)
    {γ₁ γ₂ : E3 → ℝ} (hγ₁ : ContDiff ℝ 2 γ₁) (hγ₂ : ContDiff ℝ 2 γ₂)
    (hpos₁ : ∀ x, 0 < γ₁ x) (hpos₂ : ∀ x, 0 < γ₂ x)
    (hcol₁ : ∀ z ∈ openCollar L δ, γ₁ (capMap (-s) r L b₀ z) = 1)
    (hcol₂ : ∀ z ∈ openCollar L δ, γ₂ (capMap (-s) r L b₀ z) = 1)
    (hlift : HasWedgeSchrodingerLift L hL
      (ofRealPot (capHatPot hL (capPole (-s)) r (capShift (-s) r L b₀) γ₁))
      (ofRealPot (capHatPot hL (capPole (-s)) r (capShift (-s) r L b₀) γ₂)) K)
    (hucp : CubeSchrodingerUCP3D L) :
    (capMap (-s) r L b₀ '' closedBox3 L ⊆ closedBall (0 : E3) s) ∧
      ∀ x ∈ capMap (-s) r L b₀ '' closedBox3 L, γ₁ x = γ₂ x :=
  ⟨capMap_closedBox3_subset_closedBall hs hr hL hb,
    plane_cap_unit_collar_calderon_3D hr hL hδ hδL hb hK hγ₁ hγ₂ hpos₁ hpos₂ hcol₁ hcol₂ hlift
      hucp⟩

/-- **Witness (non-vacuity of the conductivity hypotheses, and strictly beyond #1191).**
`γ_w = unitCollarWitness` is `C²`, positive, `= 1` on the physical collar, NOT constant on `Ω̄`
(`γ_w(M 0) = 2`), and FAILS #1191's Robin hypothesis at a collar point of the hidden cap. -/
theorem plane_cap_unit_collar_witness {ρ r L δ b₀ : ℝ} (hρ : ρ ≠ 0) (hr : r ≠ 0) (hL : 0 < L)
    (hδ : 0 < δ) (hδL : δ < L / 2) (hb : 2 * L < |b₀|) :
    let γ := unitCollarWitness hδL (capPole ρ) r (capShift ρ r L b₀)
    ContDiff ℝ 2 γ ∧ (∀ x, 0 < γ x) ∧ (∀ z ∈ openCollar L δ, γ (capMap ρ r L b₀ z) = 1) ∧
      γ (capMap ρ r L b₀ 0) = 2 ∧ (0 : E3) ∈ closedBox3 L ∧
      ∃ x ∈ capNbhd ρ r L b₀, ‖x‖ = |ρ| ∧ fderiv ℝ γ x x ≠ -γ x := by
  have hpb : 2 * L < ‖capPole ρ - capShift ρ r L b₀‖ := norm_capPole_sub_capShift_gt hb
  refine ⟨contDiff_unitCollarWitness hL hδ hδL hr (by linarith), unitCollarWitness_pos hδL _ _ _,
    unitCollarWitness_collar hδL hr _, unitCollarWitness_centre hδL hr _, ?_,
    unitCollarWitness_not_robin hρ hr hL hδ hδL hb⟩
  rw [mem_closedBox3_iff']
  intro j; simp; constructor <;> linarith

/-! ### Forms with unique continuation discharged

`CubeSchrodingerUCP3D L` is proved for every `L` (#1206, via AH95b #1208), so the only remaining
hypothesis is the lift data `hlift`. -/

/-- **Main theorem, only `hlift` assumed.** `plane_cap_unit_collar_calderon_3D` with `hucp`
discharged by `cubeSchrodingerUCP3D_holds`. -/
theorem plane_cap_unit_collar_calderon_3D_of_lift {ρ r L δ b₀ K : ℝ} (hr : r ≠ 0) (hL : 0 < L)
    (hδ : 0 < δ) (hδL : δ < L / 2) (hb : 2 * L < |b₀|) (hK : 0 < K)
    {γ₁ γ₂ : E3 → ℝ} (hγ₁ : ContDiff ℝ 2 γ₁) (hγ₂ : ContDiff ℝ 2 γ₂)
    (hpos₁ : ∀ x, 0 < γ₁ x) (hpos₂ : ∀ x, 0 < γ₂ x)
    (hcol₁ : ∀ z ∈ openCollar L δ, γ₁ (capMap ρ r L b₀ z) = 1)
    (hcol₂ : ∀ z ∈ openCollar L δ, γ₂ (capMap ρ r L b₀ z) = 1)
    (hlift : HasWedgeSchrodingerLift L hL
      (ofRealPot (capHatPot hL (capPole ρ) r (capShift ρ r L b₀) γ₁))
      (ofRealPot (capHatPot hL (capPole ρ) r (capShift ρ r L b₀) γ₂)) K) :
    ∀ x ∈ capMap ρ r L b₀ '' closedBox3 L, γ₁ x = γ₂ x :=
  plane_cap_unit_collar_calderon_3D hr hL hδ hδL hb hK hγ₁ hγ₂ hpos₁ hpos₂ hcol₁ hcol₂ hlift
    (TinyPatchHiddenFaceFreeCalderon3D.cubeSchrodingerUCP3D_holds L)

/-- **Exterior case, only `hlift` assumed.** -/
theorem plane_cap_unit_collar_calderon_3D_exterior_of_lift {ρ r L δ b₀ K : ℝ} (hρ : 0 < ρ)
    (hr : r ≠ 0) (hL : 0 < L) (hδ : 0 < δ) (hδL : δ < L / 2) (hb : 2 * L < |b₀|) (hK : 0 < K)
    {γ₁ γ₂ : E3 → ℝ} (hγ₁ : ContDiff ℝ 2 γ₁) (hγ₂ : ContDiff ℝ 2 γ₂)
    (hpos₁ : ∀ x, 0 < γ₁ x) (hpos₂ : ∀ x, 0 < γ₂ x)
    (hcol₁ : ∀ z ∈ openCollar L δ, γ₁ (capMap ρ r L b₀ z) = 1)
    (hcol₂ : ∀ z ∈ openCollar L δ, γ₂ (capMap ρ r L b₀ z) = 1)
    (hlift : HasWedgeSchrodingerLift L hL
      (ofRealPot (capHatPot hL (capPole ρ) r (capShift ρ r L b₀) γ₁))
      (ofRealPot (capHatPot hL (capPole ρ) r (capShift ρ r L b₀) γ₂)) K) :
    ∀ x ∈ capMap ρ r L b₀ '' closedBox3 L, γ₁ x = γ₂ x :=
  plane_cap_unit_collar_calderon_3D_exterior hρ hr hL hδ hδL hb hK hγ₁ hγ₂ hpos₁ hpos₂ hcol₁
    hcol₂ hlift (TinyPatchHiddenFaceFreeCalderon3D.cubeSchrodingerUCP3D_holds L)

/-- **Interior case, only `hlift` assumed.** -/
theorem plane_cap_unit_collar_calderon_3D_interior_of_lift {s r L δ b₀ K : ℝ} (hs : 0 < s)
    (hr : r ≠ 0) (hL : 0 < L) (hδ : 0 < δ) (hδL : δ < L / 2) (hb : 2 * L < |b₀|) (hK : 0 < K)
    {γ₁ γ₂ : E3 → ℝ} (hγ₁ : ContDiff ℝ 2 γ₁) (hγ₂ : ContDiff ℝ 2 γ₂)
    (hpos₁ : ∀ x, 0 < γ₁ x) (hpos₂ : ∀ x, 0 < γ₂ x)
    (hcol₁ : ∀ z ∈ openCollar L δ, γ₁ (capMap (-s) r L b₀ z) = 1)
    (hcol₂ : ∀ z ∈ openCollar L δ, γ₂ (capMap (-s) r L b₀ z) = 1)
    (hlift : HasWedgeSchrodingerLift L hL
      (ofRealPot (capHatPot hL (capPole (-s)) r (capShift (-s) r L b₀) γ₁))
      (ofRealPot (capHatPot hL (capPole (-s)) r (capShift (-s) r L b₀) γ₂)) K) :
    (capMap (-s) r L b₀ '' closedBox3 L ⊆ closedBall (0 : E3) s) ∧
      ∀ x ∈ capMap (-s) r L b₀ '' closedBox3 L, γ₁ x = γ₂ x :=
  plane_cap_unit_collar_calderon_3D_interior hs hr hL hδ hδL hb hK hγ₁ hγ₂ hpos₁ hpos₂ hcol₁
    hcol₂ hlift (TinyPatchHiddenFaceFreeCalderon3D.cubeSchrodingerUCP3D_holds L)

end MathlibExt.Analysis.Scattering.PlaneCapUnitCollarCalderon3D
