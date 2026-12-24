/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.PlaneCapTinyPatchCalderon3D
public import MathlibExt.Analysis.Scattering.SphericalKelvinReflectionKSU3D
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic

/-!
# Schrödinger–Kelvin transport for the plane + cap problem (AH96b, rung K1)

AH96 (#1151/#1175/#1191) transports the conductivity through `M = inversion p r (· + b)` with
`γ̃ = invCond p r γ = λ² · γ ∘ K`, `λ(y) = |r| / ‖y − p‖`, and reflects `γ̃` across the two hidden
faces of the cube. That needs a Neumann condition on the hidden plane and a Robin condition on the
cap, and `plane_cap_unit_collar_vacuous` (#1175) shows the Robin condition is incompatible with
`γ = 1` next to the measured face.

AH96b works one level down, with the Liouville potential `q_γ = Δ√γ / √γ`, which is reflected
evenly as a `C⁰` function (AH95b) and needs no hidden-face condition. This file proves the pieces
of that route that do not depend on AH95b:

* `inversion_eq_kelvin`, `invFactor_eq_kAmp`: the `#1151` inversion is the Kelvin map of
  `SphericalKelvinReflectionKSU3D` (copied verbatim from #1008, branch
  `claude/project-thread-kre8js` @ `6ee83a1b1`), and `invFactor = λ²` with `λ = |r| · kAmp p`.
* `sqrt_invCond`: `√γ̃ = λ · (√γ ∘ K)` — the transformed conductivity's square root IS the Kelvin
  transform of `√γ`.
* `liouvillePot_invCond`: **Schrödinger–Kelvin covariance** `q_{γ̃} = λ⁴ · (q_γ ∘ K)`, i.e. the
  board's `q̃ = λ⁴ (q ∘ K)` is exactly the Liouville potential of #1151's `γ̃`.
* `harmonicAt_kAmp`: `λ` is harmonic off the pole.
* `liouvillePot_invCond_eq_zero`: `γ = 1` near `K y` gives `q_{γ̃}(y) = 0` although
  `γ̃(y) = λ² ≠ 1`.
* cube frame: `capHatPot = q_{γ̂}` for #1151's `C²` extension `γ̂ = capHatCond`; it is continuous
  on `ℝ³` (`continuous_capHatPot`) and vanishes on the closed-cube collar when `γ = 1` on the
  physical collar (`capHatPot_eq_zero_of_collar`) — the input shape of AH95b's theorem.
* `unitCollarWitness`: a nonconstant `C²` positive conductivity equal to `1` on the physical collar,
  which FAILS the cap Robin condition at a collar point of the cap (so it is outside #1191's scope).
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.PlaneCapKelvinSchrodinger3D

open MeasureTheory EuclideanGeometry Metric Filter Topology
open _root_.InnerProductSpace
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.PartialDataCalderon3DBukhgeimUhlmann
open MathlibExt.Analysis.Scattering.MultiFaceCornerReflectionCalderon3D
open MathlibExt.Analysis.Scattering.KenigSaloHybridSingleFaceNoCollar3D
open MathlibExt.Analysis.Scattering.PlaneCapInversionTransport3D
open MathlibExt.Analysis.Scattering.PlaneCapCalderon3D
open MathlibExt.Analysis.Scattering.PlaneCapCalderonMain3D
open MathlibExt.Analysis.Scattering.PlaneCapCalderonInterior3D
open scoped RealInnerProductSpace

/-- Kelvin's map and amplitude from #1008, under local names. -/
abbrev kelvin := MathlibExt.Analysis.Scattering.SphericalKelvinReflectionKSU3D.kelvin
abbrev kAmp := MathlibExt.Analysis.Scattering.SphericalKelvinReflectionKSU3D.kAmp

/-- The Liouville potential `q_γ = Δ√γ / √γ`. -/
def liouvillePot (γ : E3 → ℝ) (x : E3) : ℝ :=
  Laplacian.laplacian (fun y => Real.sqrt (γ y)) x / Real.sqrt (γ x)

/-! ## Section 1: the inversion is Kelvin's map, `invFactor = λ²` -/

theorem inversion_eq_kelvin (p : E3) (r : ℝ) : inversion p r = kelvin p r := by
  funext x
  simp only [kelvin, MathlibExt.Analysis.Scattering.SphericalKelvinReflectionKSU3D.kelvin,
    inversion, dist_eq_norm, div_pow, vsub_eq_sub, vadd_eq_add]
  abel

theorem invFactor_eq_kAmp (p : E3) (r : ℝ) (y : E3) :
    invFactor p r y = (|r| * kAmp p y) ^ 2 := by
  simp only [invFactor, kAmp, MathlibExt.Analysis.Scattering.SphericalKelvinReflectionKSU3D.kAmp,
    dist_eq_norm, div_eq_mul_inv, mul_pow, sq_abs]

theorem kAmp_nonneg (p y : E3) : 0 ≤ kAmp p y := by
  simp only [kAmp, MathlibExt.Analysis.Scattering.SphericalKelvinReflectionKSU3D.kAmp]
  positivity

/-- `√γ̃ = λ · (√γ ∘ K)`: the square root of #1151's transformed conductivity is the Kelvin
transform of `√γ`. -/
theorem sqrt_invCond (p : E3) (r : ℝ) (γ : E3 → ℝ) :
    (fun y => Real.sqrt (invCond p r γ y)) =
      fun y => |r| * (kAmp p y * Real.sqrt (γ (kelvin p r y))) := by
  funext y
  rw [invCond, invFactor_eq_kAmp, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq
    (mul_nonneg (abs_nonneg r) (kAmp_nonneg p y)), inversion_eq_kelvin]
  ring

/-! ## Section 2: Schrödinger–Kelvin covariance and harmonicity of `λ` -/

/-- `Δ√γ̃ (y) = |r| r⁴ ρ⁵ (Δ√γ)(K y)`, `ρ = ‖y − p‖⁻¹`. -/
theorem laplacian_sqrt_invCond {p y : E3} (r : ℝ) (hy : y ≠ p) {γ : E3 → ℝ}
    (hs : ContDiffAt ℝ 2 (fun x => Real.sqrt (γ x)) (kelvin p r y)) :
    Laplacian.laplacian (fun y => Real.sqrt (invCond p r γ y)) y =
      |r| * (r ^ 4 * kAmp p y ^ 5 *
        Laplacian.laplacian (fun x => Real.sqrt (γ x)) (kelvin p r y)) := by
  rw [sqrt_invCond p r γ]
  have hK : ContDiffAt ℝ 2 (fun w => kAmp p w * Real.sqrt (γ (kelvin p r w))) y :=
    (MathlibExt.Analysis.Scattering.SphericalKelvinReflectionKSU3D.contDiffAt_kAmp hy).mul
      (hs.comp y (MathlibExt.Analysis.Scattering.SphericalKelvinReflectionKSU3D.contDiffAt_kelvin
        r hy))
  have h := laplacian_smul (|r|) hK
  simp only [smul_eq_mul] at h
  rw [show (fun w => |r| * (kAmp p w * Real.sqrt (γ (kelvin p r w)))) =
      |r| • fun w => kAmp p w * Real.sqrt (γ (kelvin p r w)) from rfl, h]
  rw [MathlibExt.Analysis.Scattering.SphericalKelvinReflectionKSU3D.laplacian_kelvin r hy
    (u := fun x => Real.sqrt (γ x)) hs]

/-- **Schrödinger–Kelvin covariance of the Liouville potential.** For `γ̃ = invCond p r γ`,
`q_{γ̃}(y) = λ(y)⁴ · q_γ(K y)` with `λ⁴ = invFactor²`. This is the board's `q̃ = λ⁴ (q ∘ K)`. -/
theorem liouvillePot_invCond {p y : E3} {r : ℝ} (hr : r ≠ 0) (hy : y ≠ p) {γ : E3 → ℝ}
    (hγ : ∀ x, 0 < γ x) (hs : ContDiffAt ℝ 2 (fun x => Real.sqrt (γ x)) (inversion p r y)) :
    liouvillePot (invCond p r γ) y = invFactor p r y ^ 2 * liouvillePot γ (inversion p r y) := by
  rw [inversion_eq_kelvin] at hs ⊢
  unfold liouvillePot
  rw [laplacian_sqrt_invCond r hy hs, congrFun (sqrt_invCond p r γ) y, invFactor_eq_kAmp]
  have hk : 0 < kAmp p y := by
    simp only [kAmp, MathlibExt.Analysis.Scattering.SphericalKelvinReflectionKSU3D.kAmp]
    exact inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr hy))
  have hsq : 0 < Real.sqrt (γ (kelvin p r y)) := Real.sqrt_pos.mpr (hγ _)
  have hra : 0 < |r| := abs_pos.mpr hr
  have hr4 : r ^ 4 = |r| ^ 4 := by rw [pow_abs, abs_of_nonneg (by positivity)]
  field_simp
  rw [hr4]

/-- `λ = ‖· − p‖⁻¹` is harmonic off the pole (Kelvin's formula with `u = 1`). -/
theorem harmonicAt_kAmp {p x : E3} (hx : x ≠ p) : HarmonicAt (kAmp p) x := by
  refine ⟨MathlibExt.Analysis.Scattering.SphericalKelvinReflectionKSU3D.contDiffAt_kAmp hx, ?_⟩
  filter_upwards [isOpen_ne.mem_nhds hx] with y hy
  have h := MathlibExt.Analysis.Scattering.SphericalKelvinReflectionKSU3D.laplacian_kelvin
    (1 : ℝ) hy (u := fun _ => (1 : ℝ)) contDiffAt_const
  simp only [mul_one, laplacian_const, Pi.zero_apply, mul_zero] at h
  exact h

/-- Harmonicity of the translated weight `w ↦ kAmp p (w + b)` off `p − b`. -/
theorem harmonicAt_kAmp_add {p b z : E3} (hz : z ≠ p - b) :
    HarmonicAt (fun w => kAmp p (w + b)) z := by
  have he : (fun w => kAmp p (w + b)) = kAmp (p - b) := by
    funext w
    simp only [kAmp, MathlibExt.Analysis.Scattering.SphericalKelvinReflectionKSU3D.kAmp]
    congr 2; abel
  rw [he]; exact harmonicAt_kAmp hz

/-- A function that is `1` near `x` has zero Liouville potential at `x`. -/
theorem liouvillePot_eq_zero_of_eventually {γ : E3 → ℝ} {x : E3} (h : γ =ᶠ[𝓝 x] fun _ => 1) :
    liouvillePot γ x = 0 := by
  have hs : (fun y => Real.sqrt (γ y)) =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
    filter_upwards [h] with y hy; rw [hy, Real.sqrt_one]
  unfold liouvillePot
  rw [(laplacian_congr_nhds hs).eq_of_nhds, laplacian_const, Pi.zero_apply, zero_div]

/-- **`γ = 1` gives `q̃ = 0`.** If `γ = 1` near `K y` then `q_{γ̃}(y) = 0`, although
`γ̃(y) = λ(y)² ≠ 1`. -/
theorem liouvillePot_invCond_eq_zero {p y : E3} {r : ℝ} (hr : r ≠ 0) (hy : y ≠ p)
    {γ : E3 → ℝ} (hγ : ∀ x, 0 < γ x) (h1 : γ =ᶠ[𝓝 (inversion p r y)] fun _ => 1) :
    liouvillePot (invCond p r γ) y = 0 := by
  have hs : ContDiffAt ℝ 2 (fun x => Real.sqrt (γ x)) (inversion p r y) := by
    refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [h1] with x hx; rw [hx, Real.sqrt_one]
  rw [liouvillePot_invCond hr hy hγ hs, liouvillePot_eq_zero_of_eventually h1, mul_zero]

/-! ## Section 2b: the weak Schrödinger–Kelvin energy identity (volume form) -/

/-- The Kelvin weight `λ = |r| · ‖· − p‖⁻¹`, so `λ² = invFactor`. -/
def kelvinWeight (p : E3) (r : ℝ) (y : E3) : ℝ := |r| * kAmp p y

/-- The Kelvin transform `ũ = λ · (u ∘ K)`. -/
def kelvinTransform (p : E3) (r : ℝ) (u : E3 → ℝ) (y : E3) : ℝ :=
  kelvinWeight p r y * u (inversion p r y)

/-- The Kelvin-transformed potential `q̃ = λ⁴ · (q ∘ K)`. -/
def kelvinPot (p : E3) (r : ℝ) (q : E3 → ℝ) (y : E3) : ℝ :=
  invFactor p r y ^ 2 * q (inversion p r y)

theorem sq_kelvinWeight (p : E3) (r : ℝ) (y : E3) : kelvinWeight p r y ^ 2 = invFactor p r y :=
  (invFactor_eq_kAmp p r y).symm

theorem kelvinWeight_pos {p y : E3} {r : ℝ} (hr : r ≠ 0) (hy : y ≠ p) : 0 < kelvinWeight p r y := by
  unfold kelvinWeight kAmp MathlibExt.Analysis.Scattering.SphericalKelvinReflectionKSU3D.kAmp
  have : 0 < ‖y - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy)
  have : 0 < |r| := abs_pos.mpr hr
  positivity

theorem differentiableAt_kelvinWeight {p y : E3} (r : ℝ) (hy : y ≠ p) :
    DifferentiableAt ℝ (kelvinWeight p r) y :=
  ((MathlibExt.Analysis.Scattering.SphericalKelvinReflectionKSU3D.contDiffAt_kAmp (n := 1)
    hy).differentiableAt (by norm_num)).const_mul _

/-- Product rule for the gradient. -/
theorem gradient_mul' {f g : E3 → ℝ} {y : E3} (hf : DifferentiableAt ℝ f y)
    (hg : DifferentiableAt ℝ g y) :
    gradient (fun x => f x * g x) y = f y • gradient g y + g y • gradient f y := by
  refine ext_inner_right ℝ fun v => ?_
  rw [inner_add_left, inner_smul_left, inner_smul_left]
  simp only [gradient, InnerProductSpace.toDual_symm_apply, RCLike.conj_to_real]
  rw [fderiv_fun_mul hf hg]
  simp

/-- **Pointwise Kelvin energy identity** (no harmonicity needed): for `λ > 0` and differentiable
`λ, U, P`,
`⟪∇(λU), ∇(λP)⟫ − ⟪∇(λU·λP), ∇λ⟫/λ + ‖∇λ‖² (λU)(λP)/λ² = λ² ⟪∇U, ∇P⟫`. -/
theorem kelvin_energy_pointwise {l U P : E3 → ℝ} {y : E3} (hl : DifferentiableAt ℝ l y)
    (hU : DifferentiableAt ℝ U y) (hP : DifferentiableAt ℝ P y) (hl0 : l y ≠ 0) :
    ⟪gradient (fun x => l x * U x) y, gradient (fun x => l x * P x) y⟫ -
        ⟪gradient (fun x => (l x * U x) * (l x * P x)) y, gradient l y⟫ / l y +
        ‖gradient l y‖ ^ 2 * (l y * U y) * (l y * P y) / l y ^ 2 =
      l y ^ 2 * ⟪gradient U y, gradient P y⟫ := by
  have hlU : DifferentiableAt ℝ (fun x => l x * U x) y := hl.mul hU
  have hlP : DifferentiableAt ℝ (fun x => l x * P x) y := hl.mul hP
  rw [gradient_mul' hl hU, gradient_mul' hl hP, gradient_mul' hlU hlP, gradient_mul' hl hU,
    gradient_mul' hl hP]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, real_inner_self_eq_norm_sq]
  rw [real_inner_comm (gradient l y) (gradient U y), real_inner_comm (gradient P y) (gradient U y)]
  field_simp
  rw [real_inner_comm (gradient P y) (gradient l y)]
  ring

/-- **The weak Schrödinger–Kelvin energy identity (volume form).** For `K = inversion p r`
(`r ≠ 0`), measurable `Ω ∌ p`, any potential `q`, and `u, φ` differentiable on `Ω`, with
`ũ = λ (u∘K)`, `φ̃ = λ (φ∘K)`, `q̃ = λ⁴ (q∘K)`:
`∫_{KΩ} (⟪∇ũ,∇φ̃⟫ + q̃ ũ φ̃ − ⟪∇(ũφ̃),∇λ⟫/λ + ‖∇λ‖² ũφ̃/λ²) = ∫_Ω (⟪∇u,∇φ⟫ + q u φ)`.
The correction is `−div(ũφ̃ ∇λ/λ)` because `λ` is harmonic (`harmonicAt_kAmp`), i.e. the board's
boundary term `−∫_{∂Q} λ⁻¹ ∂_ν λ ũ φ̃`. No integrability is needed: the integrands agree pointwise
after the change of variables. -/
theorem setIntegral_kelvin_schrodinger_energy {p : E3} {r : ℝ} (hr : r ≠ 0) {Ω : Set E3}
    (hΩ : MeasurableSet Ω) (hp : p ∉ Ω) (q u φ : E3 → ℝ)
    (hu : ∀ x ∈ Ω, DifferentiableAt ℝ u x) (hφ : ∀ x ∈ Ω, DifferentiableAt ℝ φ x) :
    ∫ y in inversion p r '' Ω,
        (⟪gradient (kelvinTransform p r u) y, gradient (kelvinTransform p r φ) y⟫ +
          kelvinPot p r q y * kelvinTransform p r u y * kelvinTransform p r φ y -
          ⟪gradient (fun x => kelvinTransform p r u x * kelvinTransform p r φ x) y,
            gradient (kelvinWeight p r) y⟫ / kelvinWeight p r y +
          ‖gradient (kelvinWeight p r) y‖ ^ 2 * kelvinTransform p r u y *
            kelvinTransform p r φ y / kelvinWeight p r y ^ 2) =
      ∫ x in Ω, (⟪gradient u x, gradient φ x⟫ + q x * u x * φ x) := by
  have hne : ∀ x ∈ Ω, x ≠ p := fun x hx h => hp (h ▸ hx)
  have hder : ∀ x ∈ Ω, HasFDerivWithinAt (inversion p r) (fderiv ℝ (inversion p r) x) Ω x :=
    fun x hx => by
      have h := hasFDerivAt_inversion (c := p) (R := r) (hne x hx)
      rw [← h.fderiv] at h
      exact h.hasFDerivWithinAt
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hΩ hder
    (inversion_injective p hr).injOn]
  refine setIntegral_congr_fun hΩ fun x hx => ?_
  have hxp := hne x hx
  set y := inversion p r x
  have hyp : y ≠ p := fun h => hxp ((inversion_eq_center hr).mp h)
  have hKK : inversion p r y = x := inversion_inversion p hr x
  have hKd : DifferentiableAt ℝ (inversion p r) y :=
    (hasFDerivAt_inversion (c := p) (R := r) hyp).differentiableAt
  have hu' : DifferentiableAt ℝ u (inversion p r y) := by rw [hKK]; exact hu x hx
  have hφ' : DifferentiableAt ℝ φ (inversion p r y) := by rw [hKK]; exact hφ x hx
  have hl := differentiableAt_kelvinWeight r hyp
  have hl0 := (kelvinWeight_pos hr hyp).ne'
  have hU : DifferentiableAt ℝ (u ∘ inversion p r) y := hu'.comp y hKd
  have hP : DifferentiableAt ℝ (φ ∘ inversion p r) y := hφ'.comp y hKd
  have hpt := kelvin_energy_pointwise hl hU hP hl0
  have hTu : kelvinTransform p r u = fun x => kelvinWeight p r x * (u ∘ inversion p r) x := rfl
  have hTφ : kelvinTransform p r φ = fun x => kelvinWeight p r x * (φ ∘ inversion p r) x := rfl
  have hprod : (fun x => kelvinTransform p r u x * kelvinTransform p r φ x) =
      fun x => (kelvinWeight p r x * (u ∘ inversion p r) x) *
        (kelvinWeight p r x * (φ ∘ inversion p r) x) := rfl
  have hsum : ⟪gradient (kelvinTransform p r u) y, gradient (kelvinTransform p r φ) y⟫ +
        kelvinPot p r q y * kelvinTransform p r u y * kelvinTransform p r φ y -
        ⟪gradient (fun x => kelvinTransform p r u x * kelvinTransform p r φ x) y,
          gradient (kelvinWeight p r) y⟫ / kelvinWeight p r y +
        ‖gradient (kelvinWeight p r) y‖ ^ 2 * kelvinTransform p r u y *
          kelvinTransform p r φ y / kelvinWeight p r y ^ 2 =
      kelvinWeight p r y ^ 2 * ⟪gradient (u ∘ inversion p r) y, gradient (φ ∘ inversion p r) y⟫ +
        kelvinPot p r q y * kelvinTransform p r u y * kelvinTransform p r φ y := by
    rw [hprod, hTu, hTφ, ← hpt]; simp only [Function.comp]; ring
  simp only [smul_eq_mul]
  rw [hsum, abs_det_fderiv_inversion, inner_gradient_comp_inversion hyp hu' hφ', hKK,
    sq_kelvinWeight, kelvinPot, kelvinTransform, kelvinTransform, hKK, ← sq_kelvinWeight p r y,
    ← sq_kelvinWeight p r x]
  have h1 := invFactor_mul_invFactor_inversion (p := p) (r := r) hr hxp
  rw [← sq_kelvinWeight p r x, ← sq_kelvinWeight p r y] at h1
  set a := kelvinWeight p r x
  set c := kelvinWeight p r y
  have h3 : (a ^ 2) ^ 3 * (c ^ 2) ^ 3 = 1 := by
    calc (a ^ 2) ^ 3 * (c ^ 2) ^ 3 = (a ^ 2 * c ^ 2) ^ 3 := by ring
      _ = 1 := by rw [h1, one_pow]
  linear_combination (⟪gradient u x, gradient φ x⟫ + q x * u x * φ x) * h3

/-! ## Section 3: the cube frame — a continuous potential, zero on the collar -/

/-- The potential fed to AH95b: `q̂ = q_{γ̂}` for #1151's `C²` extension `γ̂ = capHatCond`. -/
def capHatPot {L : ℝ} (hL : 0 < L) (p : E3) (r : ℝ) (b : E3) (γ : E3 → ℝ) (z : E3) : ℝ :=
  liouvillePot (capHatCond hL p r b γ) z

/-- The Laplacian of a `C²` function on `ℝ³` is continuous. -/
theorem continuous_laplacian_of_contDiff {f : E3 → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (Laplacian.laplacian f) := by
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  have hc := hf.continuous_iteratedFDeriv (m := 2) le_rfl
  refine continuous_finsetSum _ fun i _ => ?_
  exact (continuous_eval_const _).comp hc

theorem continuous_capHatPot {L : ℝ} (hL : 0 < L) {p : E3} {r : ℝ} (hr : r ≠ 0) {b : E3}
    (hpb : 2 * L < ‖p - b‖) {γ : E3 → ℝ} (hγ : ContDiff ℝ 2 γ) (hpos : ∀ x, 0 < γ x) :
    Continuous (capHatPot hL p r b γ) := by
  obtain ⟨m, M, hm, hB⟩ := exists_bounds_planeCapCond hL hr hpb hγ hpos
  have hc : ContDiff ℝ 2 (capHatCond hL p r b γ) := contDiff_capHatCond hL hpb hγ
  have hpos' : ∀ z, 0 < capHatCond hL p r b γ z := fun z =>
    lt_of_lt_of_le (lt_min one_pos hm) (capHatCond_bounds hL hB z).1
  have hs : ContDiff ℝ 2 (fun z => Real.sqrt (capHatCond hL p r b γ z)) :=
    contDiff_iff_contDiffAt.mpr fun z => (hc.contDiffAt).sqrt (hpos' z).ne'
  unfold capHatPot liouvillePot
  refine (continuous_laplacian_of_contDiff hs).div ?_ fun z => (Real.sqrt_pos.mpr (hpos' z)).ne'
  exact hc.continuous.sqrt

/-- The open collar (cube frame): the points of `ball 0 L` strictly inside one of the four
accessible `δ`-collars. Its image under `M` is where `γ = 1` is assumed; it also contains points
just beyond the hidden faces (where `γ : ℝ³ → ℝ` is still defined). -/
def openCollar (L δ : ℝ) : Set E3 :=
  {z | z ∈ ball (0 : E3) L ∧ (L / 2 - δ < |z 0| ∨ L / 2 - δ < z 1 ∨ L / 2 - δ < z 2)}

theorem isOpen_openCollar (L δ : ℝ) : IsOpen (openCollar L δ) := by
  have h0 : Continuous fun z : E3 => z 0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous
  have h1 : Continuous fun z : E3 => z 1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous
  have h2 : Continuous fun z : E3 => z 2 := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous
  refine isOpen_ball.inter ((isOpen_lt continuous_const h0.abs).union
    ((isOpen_lt continuous_const h1).union (isOpen_lt continuous_const h2)))

/-- **`γ = 1` on the physical collar ⇒ `q̂ = 0` on the cube collar.** If `γ ∘ M = 1` on the open
collar, then the potential `q̂` vanishes at every point of the closed cube in the open `δ`-collar
(the collar shape of AH95b's `hidden_face_free_schrodinger_calderon_3D`). -/
theorem capHatPot_eq_zero_of_collar {L δ : ℝ} (hL : 0 < L) {p : E3} {r : ℝ}
    {b : E3} (hpb : 2 * L < ‖p - b‖) {γ : E3 → ℝ}
    (hcol : ∀ z ∈ openCollar L δ, γ (planeCapMap p r b z) = 1) {z : E3}
    (hz : z ∈ closedBox3 L) (hzc : L / 2 - δ < |z 0| ∨ L / 2 - δ < z 1 ∨ L / 2 - δ < z 2) :
    capHatPot hL p r b γ z = 0 := by
  -- `z` lies in the open collar
  have hzb : z ∈ ball (0 : E3) L := by
    have h := norm_lt_of_capCutoff_ne_zero hL (z := z)
      (by rw [capCutoff_eq_one_of_mem_closedBox3 hL hz]; exact one_ne_zero)
    exact mem_ball_zero_iff.mpr h
  have hzo : z ∈ openCollar L δ := ⟨hzb, hzc⟩
  have hzp : z ≠ p - b := by
    intro h; rw [h, mem_ball_zero_iff] at hzb; linarith
  -- near `z`, `γ̂ = λ²` with `λ = |r| kAmp p (· + b)`
  have hcut : ∀ᶠ w in 𝓝 z, capCutoff hL w = 1 := by
    have hU : IsOpen {w : E3 | ∀ j, |w j| < L / 2 + L / 40} := by
      simp only [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun j =>
        isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.abs) continuous_const
    have hzU : z ∈ {w : E3 | ∀ j, |w j| < L / 2 + L / 40} := fun j => by
      have h := mem_closedBox3_iff'.mp hz j
      rw [abs_lt]; constructor <;> linarith [h.1, h.2]
    filter_upwards [hU.mem_nhds hzU] with w hw
    exact capCutoff_eq_one hL fun j => (hw j).le
  have hev : capHatCond hL p r b γ =ᶠ[𝓝 z] fun w => (|r| * kAmp p (w + b)) ^ 2 := by
    filter_upwards [hcut, (isOpen_openCollar L δ).mem_nhds hzo] with w hw hwo
    rw [capHatCond, hw, one_mul, planeCapCond, invCond, ← invFactor_eq_kAmp,
      show inversion p r (w + b) = planeCapMap p r b w from rfl, hcol w hwo, mul_one]
    ring
  have hsq : (fun w => Real.sqrt (capHatCond hL p r b γ w)) =ᶠ[𝓝 z]
      fun w => |r| * kAmp p (w + b) := by
    filter_upwards [hev] with w hw
    rw [hw, Real.sqrt_sq (mul_nonneg (abs_nonneg r) (kAmp_nonneg p _))]
  have hH := (harmonicAt_kAmp_add (p := p) (b := b) hzp).const_smul (c := |r|)
  unfold capHatPot liouvillePot
  rw [(laplacian_congr_nhds hsq).eq_of_nhds]
  have h0 := hH.2.self_of_nhds
  simp only [Pi.zero_apply] at h0
  rw [show (fun w => |r| * kAmp p (w + b)) = |r| • fun w => kAmp p (w + b) from rfl, h0, zero_div]

/-! ## Section 4: a nonconstant `γ = 1`-collar conductivity that fails the cap Robin condition -/

private lemma abs_coord_le_norm (x : E3) (j : Fin 3) : |x j| ≤ ‖x‖ := by
  have := PiLp.norm_apply_le x j
  simpa [Real.norm_eq_abs] using this

/-- The bump of the witness: `1` on `‖z‖ ≤ (L/2 − δ)/2`, `0` for `‖z‖ ≥ L/2 − δ` (cube frame). -/
def witnessBump {L δ : ℝ} (hδL : δ < L / 2) : ContDiffBump (0 : E3) :=
  ⟨(L / 2 - δ) / 2, L / 2 - δ, by linarith, by linarith⟩

/-- The witness `γ_w(x) = 1 + bump(M⁻¹ x)`, `M⁻¹ = planeCapMapInv p r b`. -/
def unitCollarWitness {L δ : ℝ} (hδL : δ < L / 2) (p : E3) (r : ℝ) (b : E3) (x : E3) : ℝ :=
  1 + witnessBump hδL (planeCapMapInv p r b x)

theorem witnessBump_eq_zero_of_mem_openCollar {L δ : ℝ} (hδL : δ < L / 2) {z : E3}
    (hz : z ∈ openCollar L δ) : witnessBump hδL z = 0 := by
  refine (witnessBump hδL).zero_of_le_dist ?_
  rw [dist_zero_right]
  change L / 2 - δ ≤ ‖z‖
  rcases hz.2 with h | h | h
  · linarith [abs_coord_le_norm z 0]
  · linarith [abs_coord_le_norm z 1, le_abs_self (z 1)]
  · linarith [abs_coord_le_norm z 2, le_abs_self (z 2)]

theorem unitCollarWitness_pos {L δ : ℝ} (hδL : δ < L / 2) (p : E3) (r : ℝ) (b : E3) (x : E3) :
    0 < unitCollarWitness hδL p r b x := by
  unfold unitCollarWitness
  linarith [(witnessBump hδL).nonneg (x := planeCapMapInv p r b x)]

theorem unitCollarWitness_planeCapMap {L δ : ℝ} (hδL : δ < L / 2) {p : E3} {r : ℝ}
    (hr : r ≠ 0) (b z : E3) :
    unitCollarWitness hδL p r b (planeCapMap p r b z) = 1 + witnessBump hδL z := by
  rw [unitCollarWitness, planeCapMapInv_planeCapMap hr]

/-- The witness is `1` on the whole physical collar. -/
theorem unitCollarWitness_collar {L δ : ℝ} (hδL : δ < L / 2) {p : E3} {r : ℝ} (hr : r ≠ 0)
    (b : E3) : ∀ z ∈ openCollar L δ, unitCollarWitness hδL p r b (planeCapMap p r b z) = 1 := by
  intro z hz
  rw [unitCollarWitness_planeCapMap hδL hr, witnessBump_eq_zero_of_mem_openCollar hδL hz, add_zero]

/-- The witness is not constant: it is `2` at `M 0`. -/
theorem unitCollarWitness_centre {L δ : ℝ} (hδL : δ < L / 2) {p : E3} {r : ℝ} (hr : r ≠ 0)
    (b : E3) : unitCollarWitness hδL p r b (planeCapMap p r b 0) = 2 := by
  rw [unitCollarWitness_planeCapMap hδL hr, (witnessBump hδL).one_of_mem_closedBall
    (by rw [mem_closedBall, dist_self]; change (0 : ℝ) ≤ (L / 2 - δ) / 2; linarith)]
  norm_num

/-- The witness is `C²` on all of `ℝ³` (it vanishes near the pole, where `M⁻¹` is singular). -/
theorem contDiff_unitCollarWitness {L δ : ℝ} (hL : 0 < L) (hδ : 0 < δ) (hδL : δ < L / 2) {p : E3}
    {r : ℝ} (hr : r ≠ 0)
    {b : E3} (hpb : L < ‖p - b‖) : ContDiff ℝ 2 (unitCollarWitness hδL p r b) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  unfold unitCollarWitness
  refine contDiffAt_const.add ?_
  by_cases hx : x = p
  · subst hx
    -- near the pole `M⁻¹` sends everything outside `ball 0 L`
    set ε : ℝ := r ^ 2 / (‖x - b‖ + L)
    have hε : 0 < ε := by
      have := norm_nonneg (x - b); have := pow_pos (abs_pos.mpr hr) 2; rw [sq_abs] at this
      positivity
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [ball_mem_nhds x hε] with y hy
    refine (witnessBump hδL).zero_of_le_dist ?_
    rw [dist_zero_right, planeCapMapInv]
    by_cases hyx : y = x
    · subst hyx; rw [inversion_self]; change L / 2 - δ ≤ ‖y - b‖; linarith
    · have hd : 0 < dist y x := dist_pos.mpr hyx
      have hdε : dist y x < ε := hy
      have hfar : ‖x - b‖ + L ≤ dist (inversion x r y) x := by
        rw [dist_inversion_center]
        rw [lt_div_iff₀ (by have := norm_nonneg (x - b); linarith)] at hdε
        rw [le_div_iff₀ hd]; nlinarith
      have htri : dist (inversion x r y) x ≤ ‖inversion x r y - b‖ + ‖x - b‖ := by
        rw [dist_eq_norm]
        calc ‖inversion x r y - x‖ = ‖(inversion x r y - b) - (x - b)‖ := by congr 1; abel
          _ ≤ _ := norm_sub_le _ _
      change L / 2 - δ ≤ ‖inversion x r y - b‖
      linarith
  · exact (witnessBump hδL).contDiff.contDiffAt.comp x (contDiffAt_planeCapMapInv hx)

/-- **The witness fails Robin.** At the collar point `x₀ = M(L/2, 0, −L/2)` of the hidden cap
(`‖x₀‖ = |ρ|`), `Dγ_w(x₀) x₀ = 0 ≠ −1 = −γ_w(x₀)`. So `γ_w` violates `#1191`'s `hrobin`, while it
meets every hypothesis of the `γ = 1` collar theorem. -/
theorem unitCollarWitness_not_robin {ρ r L δ b₀ : ℝ} (hρ : ρ ≠ 0) (hr : r ≠ 0) (hL : 0 < L)
    (hδ : 0 < δ) (hδL : δ < L / 2) (hb : 2 * L < |b₀|) :
    ∃ x ∈ capNbhd ρ r L b₀, ‖x‖ = |ρ| ∧
      fderiv ℝ (unitCollarWitness hδL (capPole ρ) r (capShift ρ r L b₀)) x x ≠
        -unitCollarWitness hδL (capPole ρ) r (capShift ρ r L b₀) x := by
  set p := capPole ρ
  set b := capShift ρ r L b₀
  set z₀ : E3 := mkR3 (L / 2) 0 (-L / 2)
  have hz₀n : ‖z₀‖ < L := by
    have h : ‖z₀‖ ^ 2 = L ^ 2 / 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [z₀, mkR3_apply_0, mkR3_apply_1, mkR3_apply_2]; ring_nf; rw [sq_abs]
    nlinarith [norm_nonneg z₀]
  have hz₀b : z₀ ∈ ball (0 : E3) L := mem_ball_zero_iff.mpr hz₀n
  have hz₀c : z₀ ∈ openCollar L δ := by
    refine ⟨hz₀b, Or.inl ?_⟩
    simp only [z₀, mkR3_apply_0]; rw [abs_of_pos (by linarith)]; linarith
  set x₀ := planeCapMap p r b z₀
  have hne : z₀ + b ≠ p := shift_ne_pole' hb hz₀b
  have hx₀p : x₀ ≠ p := fun h => hne ((inversion_eq_center hr).mp h)
  refine ⟨x₀, ⟨z₀, hz₀b, rfl⟩, ?_, ?_⟩
  · have hy2 : (z₀ + b) 2 = capPlaneLevel ρ r := by
      simp [b, z₀, capShift, mkR3_apply_2]; ring
    exact norm_inversion_of_plane_ne hρ hr hy2 hne
  · -- `γ_w = 1` near `x₀`
    have hinv : planeCapMapInv p r b x₀ = z₀ := planeCapMapInv_planeCapMap hr b z₀
    have hcont : ContinuousAt (planeCapMapInv p r b) x₀ :=
      (contDiffAt_planeCapMapInv (n := 1) hx₀p).continuousAt
    have hev : unitCollarWitness hδL p r b =ᶠ[𝓝 x₀] fun _ => 1 := by
      have hU : planeCapMapInv p r b ⁻¹' openCollar L δ ∈ 𝓝 x₀ :=
        hcont.preimage_mem_nhds (by rw [hinv]; exact (isOpen_openCollar L δ).mem_nhds hz₀c)
      filter_upwards [hU] with x hx
      rw [unitCollarWitness, witnessBump_eq_zero_of_mem_openCollar hδL hx, add_zero]
    rw [hev.fderiv_eq, hev.self_of_nhds]
    simp

end MathlibExt.Analysis.Scattering.PlaneCapKelvinSchrodinger3D
