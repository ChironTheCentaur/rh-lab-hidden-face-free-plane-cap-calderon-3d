/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.MultiFaceCornerReflectionCalderon3D

/-!
# Schrödinger-Level Wedge Data, Clamped Wedge Fold, and the Cube UCP Hypothesis (`AH95b`)

Three objects used by `KenigSaloHybridHiddenFaceFree3D` (`AH95b`), which drops the hidden-face
conditions `∂₁ γ = 0` on `{x 1 = -L/2}` and `∂₂ γ = 0` on `{x 2 = -L/2}` from `AH77`/`AH95`.

* `HasWedgeSchrodingerLift L hL q₁ q₂ K`: the exact form in which the `AH77` chain consumes the
  boundary data, stated for potentials `q₁, q₂` rather than conductivities. For every `C²`
  quasimode `v₁` of `-Δ + q₁` vanishing on the two hidden planes it provides `w ∈ H¹₀(Q_L)` and
  `F ∈ L²(Q_L)` with the single-face weak identity `∫ ∇w · ∇φ = ∫ F φ` (tests `φ` vanishing on the
  five unmeasured faces), an `H¹` function `u₁` with `‖u₁ - v₁‖²_{L²} ≤ K η₁`, and
  `F + q₂ w = (q₁ - q₂) u₁` a.e. In `AH77` this is the output of
  `wedge_forward_lift_approx_L2_3D` with `K = C_max² L⁴ / (144 c_min²)`; there `u₁` is the
  Liouville transform of the `γ₁` Dirichlet lift of `v₁ / √γ₁` and `w = u₂ - u₁`.
* `hfFold L`: the clamped wedge fold `y ↦ (clamp y₀, clamp (|y₁| - L/2), clamp (|y₂| - L/2))`
  onto the closed cube. `q ∘ hfFold L` is the even reflection of `q` across both hidden planes
  (after the shift `x ↦ x + (0, L/2, L/2)`), continuous for continuous `q`, with no derivative
  condition. The clamp makes only the values of `q` on the closed cube matter.
* `CubeSchrodingerUCP3D L`: weak unique continuation for `Δ w = q w` on the open cube from a ball.
  This is classical (Carleman 1939, Aronszajn 1957; Hörmander, *Linear Partial Differential
  Operators*, Thm 8.9.1). atlas-lean had no unique continuation theorem when this file was
  written, so it is stated here as a Prop; it is now proved by
  `SchrodingerUniqueContinuation3D.cube_unique_continuation`, and
  `TinyPatchHiddenFaceFreeCalderon3D.cubeSchrodingerUCP3D_holds` connects the two.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.WedgeSchrodingerLiftData3D

open MeasureTheory Filter Topology Real Laplacian

open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.CalderonLiouvilleEIT
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.PartialDataCalderon3DBukhgeimUhlmann
open MathlibExt.Analysis.Scattering.KSUSingleFaceCalderon3D
open MathlibExt.Analysis.Scattering.IsakovPartialDataCalderon3D
open MathlibExt.Analysis.Scattering.MultiFaceCornerReflectionCalderon3D

/-- A real potential viewed as a complex one. -/
def ofRealPot (p : R3 → ℝ) : R3 → ℂ := fun x => ((p x : ℝ) : ℂ)

lemma continuous_ofRealPot {p : R3 → ℝ} (hp : Continuous p) : Continuous (ofRealPot p) :=
  Complex.continuous_ofReal.comp hp

/-- **Schrödinger-level wedge single-face data (lift form).** See the module docstring. -/
def HasWedgeSchrodingerLift (L : ℝ) (hL : 0 < L) (q₁ q₂ : R3 → ℂ) (K : ℝ) : Prop :=
  ∀ (η₁ : ℝ) (v₁ : R3 → ℂ), ContDiff ℝ 2 v₁ →
    (∀ x : R3, x 1 = -L / 2 → v₁ x = 0) → (∀ x : R3, x 2 = -L / 2 → v₁ x = 0) →
    (∫ x in boxSetND e3 L, ‖-laplacian v₁ x + q₁ x * v₁ x‖ ^ 2) ≤ η₁ →
    ∃ (w_re w_im : H1Box3 L) (F_re F_im : Lp ℝ 2 (μBox3 L)) (u₁_re u₁_im : H1Box3 L),
      w_re ∈ H10Box3 L hL ∧ w_im ∈ H10Box3 L hL ∧
      (∀ (φ : R3 → ℝ), ContDiff ℝ 2 φ → VanishesFiveUnmeasuredFaces3D L φ →
        (∫ x in boxSetND e3 L,
            ∑ i : Fin 3, (w_re.1 x : EuclideanSpace ℝ (Fin 4)) i.succ * gradVec φ x i) =
          ∫ x in boxSetND e3 L, (F_re : R3 → ℝ) x * φ x) ∧
      (∀ (φ : R3 → ℝ), ContDiff ℝ 2 φ → VanishesFiveUnmeasuredFaces3D L φ →
        (∫ x in boxSetND e3 L,
            ∑ i : Fin 3, (w_im.1 x : EuclideanSpace ℝ (Fin 4)) i.succ * gradVec φ x i) =
          ∫ x in boxSetND e3 L, (F_im : R3 → ℝ) x * φ x) ∧
      (∫ x in boxSetND e3 L,
          ‖((((u₁_re.1 x : EuclideanSpace ℝ (Fin 4)) 0 : ℝ) : ℂ) +
              Complex.I * (((u₁_im.1 x : EuclideanSpace ℝ (Fin 4)) 0 : ℝ) : ℂ)) - v₁ x‖ ^ 2 ≤
        K * η₁) ∧
      (∀ᵐ x ∂(μBox3 L),
        ((((F_re : R3 → ℝ) x : ℝ) : ℂ) + Complex.I * (((F_im : R3 → ℝ) x : ℝ) : ℂ)) +
          q₂ x *
            ((((w_re.1 x : EuclideanSpace ℝ (Fin 4)) 0 : ℝ) : ℂ) +
              Complex.I * (((w_im.1 x : EuclideanSpace ℝ (Fin 4)) 0 : ℝ) : ℂ)) =
        (q₁ x - q₂ x) *
          ((((u₁_re.1 x : EuclideanSpace ℝ (Fin 4)) 0 : ℝ) : ℂ) +
            Complex.I * (((u₁_im.1 x : EuclideanSpace ℝ (Fin 4)) 0 : ℝ) : ℂ)))

/-- **Weak unique continuation for `Δ w = q w` on the open cube from a ball** (stated as a
Prop; proved in `SchrodingerUniqueContinuation3D`). -/
def CubeSchrodingerUCP3D (L : ℝ) : Prop :=
  ∀ (q w : R3 → ℂ), Continuous q → ContDiff ℝ 2 w →
    (∀ x ∈ boxSetND e3 L, laplacian w x = q x * w x) →
    ∀ (x₀ : R3) (r : ℝ), 0 < r → Metric.ball x₀ r ⊆ boxSetND e3 L →
    (∀ x ∈ Metric.ball x₀ r, w x = 0) → ∀ x ∈ boxSetND e3 L, w x = 0

/-- Clamp to `[-L/2, L/2]`. -/
def cubeClamp (L t : ℝ) : ℝ := max (-L / 2) (min (L / 2) t)

lemma continuous_cubeClamp (L : ℝ) : Continuous (cubeClamp L) :=
  continuous_const.max (continuous_const.min continuous_id)

lemma cubeClamp_of_mem {L t : ℝ} (h1 : -L / 2 ≤ t) (h2 : t ≤ L / 2) : cubeClamp L t = t := by
  unfold cubeClamp; rw [min_eq_right h2, max_eq_right h1]

lemma abs_cubeClamp_le {L t : ℝ} (hL : 0 ≤ L) : |cubeClamp L t| ≤ L / 2 := by
  unfold cubeClamp; rw [abs_le]; constructor
  · have := le_max_left (-L / 2) (min (L / 2) t); linarith
  · exact max_le (by linarith) (min_le_left _ _)

/-- If `|t| > c` with `c < L/2` then `|clamp t| > c`. -/
lemma lt_abs_cubeClamp {L c t : ℝ} (hc : c < L / 2) (ht : c < |t|) : c < |cubeClamp L t| := by
  rcases lt_or_ge c 0 with hc0 | hc0
  · exact lt_of_lt_of_le hc0 (abs_nonneg _)
  unfold cubeClamp
  rcases le_or_gt 0 t with h0 | h0
  · rw [abs_of_nonneg h0] at ht
    have hmin : c < min (L / 2) t := lt_min hc ht
    have hle : -L / 2 ≤ min (L / 2) t := le_min (by linarith) (by linarith)
    rw [max_eq_right hle]
    exact lt_of_lt_of_le hmin (le_abs_self _)
  · rw [abs_of_neg h0] at ht
    have hmin : min (L / 2) t = t := min_eq_right (by linarith)
    rw [hmin]
    rcases le_or_gt (-L / 2) t with h1 | h1
    · rw [max_eq_right h1, abs_of_neg h0]; exact ht
    · rw [max_eq_left h1.le, abs_of_neg (by linarith)]; linarith

/-- **Clamped wedge fold** onto the closed cube. -/
def hfFold (L : ℝ) (y : R3) : R3 :=
  mk3 (cubeClamp L (y 0)) (cubeClamp L (|y 1| - L / 2)) (cubeClamp L (|y 2| - L / 2))

lemma hfFold_apply_0 (L : ℝ) (y : R3) : hfFold L y 0 = cubeClamp L (y 0) := by
  simp [hfFold, mk3_0]

lemma hfFold_apply_1 (L : ℝ) (y : R3) : hfFold L y 1 = cubeClamp L (|y 1| - L / 2) := by
  simp [hfFold, mk3_1]

lemma hfFold_apply_2 (L : ℝ) (y : R3) : hfFold L y 2 = cubeClamp L (|y 2| - L / 2) := by
  simp [hfFold, mk3_2]

lemma continuous_hfFold (L : ℝ) : Continuous (hfFold L) := by
  have hc : ∀ j : Fin 3, Continuous fun y : R3 => y j := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous
  unfold hfFold mk3
  refine (PiLp.continuous_toLp 2 _).comp ?_
  refine continuous_pi fun k => ?_
  fin_cases k
  · exact (continuous_cubeClamp L).comp (hc 0)
  · exact (continuous_cubeClamp L).comp (((hc 1).abs).sub continuous_const)
  · exact (continuous_cubeClamp L).comp (((hc 2).abs).sub continuous_const)

/-- Collar transfer: if `|y 0| > L/2 - δ` or `|y j| > L - δ` (`j = 1, 2`), the fold lands in the
closed collar of the cube. -/
lemma hfFold_collar {L δ : ℝ} (hδ : 0 < δ) {y : R3}
    (hy : L / 2 - δ < |y 0| ∨ L - δ < |y 1| ∨ L - δ < |y 2|) :
    L / 2 - δ ≤ |hfFold L y 0| ∨ L / 2 - δ ≤ hfFold L y 1 ∨ L / 2 - δ ≤ hfFold L y 2 := by
  rcases hy with h | h | h
  · left; rw [hfFold_apply_0]; exact (lt_abs_cubeClamp (by linarith) h).le
  · right; left; rw [hfFold_apply_1]; unfold cubeClamp
    exact le_max_of_le_right (le_min (by linarith) (by linarith))
  · right; right; rw [hfFold_apply_2]; unfold cubeClamp
    exact le_max_of_le_right (le_min (by linarith) (by linarith))

/-- **Cutoff extension of a collared conductivity (`AH95b`).** For every `C²` positive `γ` with
the wedge collar, `γw = 1 + χ (γ - 1)` (with `χ` a product of smooth bumps in each coordinate) is
`C²`, positive, equal to `γ` on the closed quadrant `{x 1 ≥ -L/2, x 2 ≥ -L/2}`, and `γw - 1` is
supported in the doubled-box sub-box with collar `δ / 2`. It replaces `AH77`'s even reflection
`wedgeReflect L γ`, which is `C²` only when `∂₁ γ = ∂₂ γ = 0` on the hidden faces. -/
theorem wedgeCutoffCond_spec {L δ : ℝ} (_hL : 0 < L) (hδ : 0 < δ) (hδL : δ < L / 2)
    {γ : R3 → ℝ} (hγ : ContDiff ℝ 2 γ) (hγpos : ∀ x, 0 < γ x) (hcol : HasWedgeCollar L δ γ) :
    ∃ γw : R3 → ℝ, ContDiff ℝ 2 γw ∧ (∀ x, 0 < γw x) ∧
      (∀ x : R3, -L / 2 ≤ x 1 → -L / 2 ≤ x 2 → γw x = γ x) ∧
      tsupport (fun x => γw x - 1) ⊆ wedgeSubBox L (L / 2 - δ / 2) (L - δ / 2) := by
  let f0 : ContDiffBump (0 : ℝ) := ⟨L / 2 - δ, L / 2 - δ / 2, by linarith, by linarith⟩
  let f1 : ContDiffBump (-L / 2 : ℝ) := ⟨L - δ, L - δ / 2, by linarith, by linarith⟩
  let χ : R3 → ℝ := fun z => f0 (z 0) * (f1 (z 1) * f1 (z 2))
  have hproj : ∀ j : Fin 3, ContDiff ℝ 2 fun z : R3 => z j := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff
  have hχ : ContDiff ℝ 2 χ :=
    (f0.contDiff.comp (hproj 0)).mul ((f1.contDiff.comp (hproj 1)).mul
      (f1.contDiff.comp (hproj 2)))
  have hχ01 : ∀ z, 0 ≤ χ z ∧ χ z ≤ 1 := fun z => by
    have a0 := f0.nonneg (x := z 0); have a1 := f0.le_one (x := z 0)
    have b0 := f1.nonneg (x := z 1); have b1 := f1.le_one (x := z 1)
    have c0 := f1.nonneg (x := z 2); have c1 := f1.le_one (x := z 2)
    have hbc0 : 0 ≤ f1 (z 1) * f1 (z 2) := mul_nonneg b0 c0
    have hbc1 : f1 (z 1) * f1 (z 2) ≤ 1 := by nlinarith
    exact ⟨mul_nonneg a0 hbc0, by nlinarith⟩
  refine ⟨fun z => 1 + χ z * (γ z - 1), contDiff_const.add (hχ.mul (hγ.sub contDiff_const)),
    fun z => ?_, fun x h1 h2 => ?_, ?_⟩
  · change 0 < 1 + χ z * (γ z - 1)
    obtain ⟨h0, h1⟩ := hχ01 z
    have hg := hγpos z
    rcases lt_or_eq_of_le h1 with h | h
    · nlinarith [mul_nonneg h0 hg.le]
    · rw [h]; linarith
  · by_cases hc : |x 0| ≤ L / 2 - δ ∧ x 1 ≤ L / 2 - δ ∧ x 2 ≤ L / 2 - δ
    · have e0 : f0 (x 0) = 1 := f0.one_of_mem_closedBall (by
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]; exact hc.1)
      have e1 : f1 (x 1) = 1 := f1.one_of_mem_closedBall (by
        rw [Metric.mem_closedBall, Real.dist_eq, abs_le]; constructor <;> linarith [hc.2.1])
      have e2 : f1 (x 2) = 1 := f1.one_of_mem_closedBall (by
        rw [Metric.mem_closedBall, Real.dist_eq, abs_le]; constructor <;> linarith [hc.2.2])
      change 1 + f0 (x 0) * (f1 (x 1) * f1 (x 2)) * (γ x - 1) = γ x
      rw [e0, e1, e2]; ring
    · have hγ1 : γ x = 1 := hcol x h1 h2 (by
        rcases not_and_or.mp hc with h | h
        · exact Or.inl (not_le.mp h).le
        · rcases not_and_or.mp h with h | h
          · exact Or.inr (Or.inl (not_le.mp h).le)
          · exact Or.inr (Or.inr (not_le.mp h).le))
      change 1 + χ x * (γ x - 1) = γ x
      rw [hγ1]; ring
  · refine closure_minimal (fun z hz => ?_) (isClosed_wedgeSubBox L _ _)
    have hz' : χ z * (γ z - 1) ≠ 0 := by
      intro h; apply hz; change 1 + χ z * (γ z - 1) - 1 = 0; rw [h]; ring
    have hχz : χ z ≠ 0 := left_ne_zero_of_mul hz'
    have n0 : f0 (z 0) ≠ 0 := left_ne_zero_of_mul hχz
    have n12 : f1 (z 1) * f1 (z 2) ≠ 0 := right_ne_zero_of_mul hχz
    have n1 : f1 (z 1) ≠ 0 := left_ne_zero_of_mul n12
    have n2 : f1 (z 2) ≠ 0 := right_ne_zero_of_mul n12
    have m0 : z 0 ∈ Metric.ball (0 : ℝ) (L / 2 - δ / 2) := by
      have := f0.support_eq ▸ (Function.mem_support.mpr n0); exact this
    have m1 : z 1 ∈ Metric.ball (-L / 2 : ℝ) (L - δ / 2) := by
      have := f1.support_eq ▸ (Function.mem_support.mpr n1); exact this
    have m2 : z 2 ∈ Metric.ball (-L / 2 : ℝ) (L - δ / 2) := by
      have := f1.support_eq ▸ (Function.mem_support.mpr n2); exact this
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at m0
    rw [Metric.mem_ball, Real.dist_eq, show z 1 - -L / 2 = z 1 + L / 2 by ring] at m1
    rw [Metric.mem_ball, Real.dist_eq, show z 2 - -L / 2 = z 2 + L / 2 by ring] at m2
    exact ⟨m0.le, m1.le, m2.le⟩

end MathlibExt.Analysis.Scattering.WedgeSchrodingerLiftData3D

end
