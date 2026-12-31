/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionTwistRegularity

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionTwistDifferential

open Filter Complex Model Theta
open MetricPants.ActualCutInputs (CutInputs)
open ThetaFamily.CuffCircle (period period_pos)
open ThetaFamily.Dumbbell.RealizeCutPants (CutPants)
open ThetaFamily.OrbitSurface.ConcreteAtlas (thetaHexagon)
open ThinPartFermi (Plane)
open ThinPartFermiCovering (coe_analytic)
open ThinPartIsometryAnalytic (isometry_analytic)
open WPNativeQuadraticPullback (upperExpression upperExpression_apply)
open AC0070ThetaDistortionBankPlane (fixedBankPlane)
open AC0070ThetaDistortionFermiFrame
  (planeFrame liftedShear halfTwist_hasFDerivAt halfTwist_differential_in_frame)
open AC0070ThetaDistortionFrames (mirror shearMap)
open AC0070ThetaDistortionSewing (halfTwist)
open AC0070ThetaDistortionShear (shearCoefficient)
open AC0070ThetaDistortionTwistRegularity
  (fixedBankHomeomorph fixedBankHomeomorph_analytic twist_differentiable_of_bank_germ)
open scoped UpperHalfPlane Manifold ContDiff Topology ComplexConjugate

local notation "K" => thetaHexagon BolzaFN.lengths
local notation "CP" => 𝓘(ℝ, Plane)
local notation "CH" => 𝓘(ℝ, ℂ)

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {b : Bool} {cut : CutInputs D b}

/-- The real coordinate readout of a developed bank, in the chart of the
universal cover. The motion includes any chosen deck correction. -/
def bankExpression (P : CutPants cut) (i : Fin 3) (A : ℍ ≃ᵢ ℍ) (q : Plane) : ℂ :=
  (A (fixedBankPlane P i q) : ℂ)

theorem bankExpression_differentiableAt (P : CutPants cut) (i : Fin 3)
    (A : ℍ ≃ᵢ ℍ) (q : Plane) :
    DifferentiableAt ℝ (bankExpression P i A) q := by
  let E := fixedBankHomeomorph P i
  have h : ContMDiff CP CH ω (A ∘ E) :=
    (isometry_analytic A).comp (fixedBankHomeomorph_analytic P i)
  have hCoe : ContMDiff CH CH ω ((↑) : ℍ → ℂ) := coe_analytic
  exact (((hCoe.comp h) q).mdifferentiableAt (by simp)).differentiableAt

/-- In the two developed bank frames, the derivative of the chosen
native twist lift acts by the fitted shear. The target frame is read
after removal of the deck correction from the germ. -/
theorem twist_differential_of_bank_germ (P : CutPants cut) (p : Point) (i : Fin 3)
    (q : Plane) (T : ℍ ≃ₜ ℍ) (A B G : ℍ ≃ᵢ ℍ)
    (h : (fun v => G (T (A (fixedBankPlane P i v)))) =ᶠ[𝓝 q]
      fun v => B (fixedBankPlane P i (liftedShear (period K i) (9 / 16) (halfTwist p i) v)))
    (v : ℂ) :
    let ell := period K i
    let V := liftedShear ell (9 / 16) (halfTwist p i)
    let z := A (fixedBankPlane P i q)
    fderiv ℝ (upperExpression T) (z : ℂ)
        (fderiv ℝ (bankExpression P i A) q (planeFrame ell q.1 v)) =
      fderiv ℝ (bankExpression P i (B.trans G.symm)) (V q)
        (planeFrame ell q.1 (shearMap (shearCoefficient p i) v)) := by
  dsimp only
  let ell := period K i
  let V := liftedShear ell (9 / 16) (halfTwist p i)
  let f := bankExpression P i A
  let g := bankExpression P i (B.trans G.symm)
  have hEq : upperExpression T ∘ f =ᶠ[𝓝 q] g ∘ V := by
    filter_upwards [h] with s hs
    change upperExpression T (A (fixedBankPlane P i s) : ℂ) =
      (G.symm (B (fixedBankPlane P i (V s))) : ℂ)
    rw [upperExpression_apply, ← hs, G.symm_apply_apply]
  have hT : DifferentiableAt ℝ (upperExpression T) (f q) :=
    twist_differentiable_of_bank_germ P p i q T A B G h
  have hf := (bankExpression_differentiableAt P i A q).hasFDerivAt
  have hg := (bankExpression_differentiableAt P i (B.trans G.symm) (V q)).hasFDerivAt
  have hV := halfTwist_hasFDerivAt ell p i q
  have hChain := (hT.hasFDerivAt.comp q hf).fderiv.symm.trans
    ((hg.comp q hV).congr_of_eventuallyEq hEq).fderiv
  have hv := congrArg (fun F : Plane →L[ℝ] ℂ => F (planeFrame ell q.1 v)) hChain
  simp only [ContinuousLinearMap.comp_apply] at hv
  rw [halfTwist_differential_in_frame ell (period_pos K i).ne' p i q v] at hv
  exact hv

private theorem inverse_scale (a : ℂ) (ha : a ≠ 0) (v : ℂ) :
    a * (a⁻¹ * v) = v := by rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul]

/-- Converting the two developed frames to native complex coordinates
when both bank frames agree with the complex orientation. -/
theorem twist_in_positive_frames (P : CutPants cut) (p : Point) (i : Fin 3)
    (q : Plane) (T : ℍ ≃ₜ ℍ) (A B G : ℍ ≃ᵢ ℍ)
    (h : (fun v => G (T (A (fixedBankPlane P i v)))) =ᶠ[𝓝 q]
      fun v => B (fixedBankPlane P i (liftedShear (period K i) (9 / 16) (halfTwist p i) v)))
    {α β : ℂ} (hα : α ≠ 0)
    (hA : ∀ v, fderiv ℝ (bankExpression P i A) q (planeFrame (period K i) q.1 v) = α * v)
    (hB : ∀ v, fderiv ℝ (bankExpression P i (B.trans G.symm))
      (liftedShear (period K i) (9 / 16) (halfTwist p i) q)
      (planeFrame (period K i) q.1 v) = β * v) (v : ℂ) :
    fderiv ℝ (upperExpression T) (A (fixedBankPlane P i q) : ℂ) v =
      β * shearMap (shearCoefficient p i) (α⁻¹ * v) := by
  have hv := twist_differential_of_bank_germ P p i q T A B G h (α⁻¹ * v)
  dsimp only at hv
  rw [hA, hB, inverse_scale α hα v] at hv
  exact hv

private theorem mirror_involutive (v : ℂ) : mirror (mirror v) = v := by
  change -conj (-conj v) = v
  simp

private theorem mirror_shear_apply (a : ℝ) (v : ℂ) :
    mirror (shearMap a (mirror v)) = shearMap (-a) v := by
  have hS (c : ℝ) (u : ℂ) : shearMap c u = u + (c * u.im : ℝ) := by
    simp [shearMap, Complex.real_smul]
  have hM (u : ℂ) : mirror u = -conj u := rfl
  apply Complex.ext <;> simp [hS, hM] <;> ring

/-- Converting both reversing bank frames to the complex orientation
changes the sign of the shear. The reflected-pair estimate uses its square. -/
theorem twist_in_reversing_frames (P : CutPants cut) (p : Point) (i : Fin 3)
    (q : Plane) (T : ℍ ≃ₜ ℍ) (A B G : ℍ ≃ᵢ ℍ)
    (h : (fun v => G (T (A (fixedBankPlane P i v)))) =ᶠ[𝓝 q]
      fun v => B (fixedBankPlane P i (liftedShear (period K i) (9 / 16) (halfTwist p i) v)))
    {α β : ℂ} (hα : α ≠ 0)
    (hA : ∀ v, fderiv ℝ (bankExpression P i A) q (planeFrame (period K i) q.1 v) = α * mirror v)
    (hB : ∀ v, fderiv ℝ (bankExpression P i (B.trans G.symm))
      (liftedShear (period K i) (9 / 16) (halfTwist p i) q)
      (planeFrame (period K i) q.1 v) = β * mirror v) (v : ℂ) :
    fderiv ℝ (upperExpression T) (A (fixedBankPlane P i q) : ℂ) v =
      β * shearMap (-shearCoefficient p i) (α⁻¹ * v) := by
  have hv := twist_differential_of_bank_germ P p i q T A B G h (mirror (α⁻¹ * v))
  dsimp only at hv
  rw [hA, hB, mirror_involutive, inverse_scale α hα v, mirror_shear_apply] at hv
  exact hv

end Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionTwistDifferential
