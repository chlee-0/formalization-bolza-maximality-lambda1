/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionFermiFrame
import Bolza.PaperSkeleton.MetricPants.CutCollarLift
import Bolza.ThetaFamily.Dumbbell.RealizeMarkedCuts
import Bolza.ThetaFamily.Reflection
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionBankFrame

open Complex
open MetricPants.CutCollarLift (signedRadius)
open ThetaFamily.Dumbbell.RealizeMarkedCuts (angularSign)
open ThetaFamily.Reflection (conjugation conjugation_coe)
open ThinPartFermi (Plane coordinates differential coordinates_hasFDerivAt lift)
open ThinPartUniformizingAction (nativeSL2)
open WPNativeQuadraticPullback (upperExpression upperExpression_apply)
open AC0070ThetaDistortionFermiFrame
  (planeFrame fermiScale fermiScale_ne differential_planeFrame)
open AC0070ThetaDistortionFrames (mirror)
open scoped ComplexConjugate MatrixGroups UpperHalfPlane

/-- The two choices of orientation when reading the outward bank frame. -/
def frameOrientation (flip : Bool) (v : ℂ) : ℂ := if flip then mirror v else v

private theorem mirror_apply (v : ℂ) : mirror v = -conj v := rfl

private theorem mirror_mul (α v : ℂ) : mirror (α * v) = conj α * mirror v := by
  rw [mirror_apply, mirror_apply, map_mul, mul_neg]

private theorem mirror_frameOrientation (flip : Bool) (v : ℂ) :
    mirror (frameOrientation flip v) = frameOrientation (!flip) v := by
  cases flip <;> simp [frameOrientation, mirror_apply]

/-- The signed radial and angular coordinate changes are made before
the chart in the reference half-plane. -/
def bankParameters (radial angular : Bool) (c : ℝ) (q : Plane) : Plane :=
  (signedRadius radial q.1, c + angularSign angular * q.2)

private def radialSign (radial : Bool) : ℝ := if radial then 1 else -1

private theorem signedRadius_eq (r : Bool) (t : ℝ) : signedRadius r t = radialSign r * t := by
  cases r <;> simp [signedRadius, radialSign]

private def bankParametersD (radial angular : Bool) : Plane →L[ℝ] Plane :=
  (radialSign radial • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (angularSign angular • ContinuousLinearMap.snd ℝ ℝ ℝ)

private theorem bankParameters_hasFDerivAt (radial angular : Bool) (c : ℝ) (q : Plane) :
    HasFDerivAt (bankParameters radial angular c) (bankParametersD radial angular) q := by
  have hr := (hasFDerivAt_fst (𝕜 := ℝ) (p := q)).const_mul (radialSign radial)
  have hs := ((hasFDerivAt_snd (𝕜 := ℝ) (p := q)).const_mul (angularSign angular)).const_add c
  have he : bankParameters radial angular c =
      (fun v : Plane => (radialSign radial * v.1, c + angularSign angular * v.2)) :=
    funext fun v => Prod.ext (signedRadius_eq radial v.1) rfl
  rw [he]
  exact hr.prodMk hs

private theorem bankParametersD_in_frame (r a : Bool) (ell c : ℝ) (q : Plane) (v : ℂ) :
    bankParametersD r a (planeFrame ell q.1 v) =
      planeFrame ell (bankParameters r a c q).1
        ((radialSign r : ℂ) * frameOrientation (r == a) v) := by
  cases r <;> cases a <;> apply Prod.ext <;>
    simp [bankParametersD, bankParameters, radialSign, angularSign, signedRadius,
      frameOrientation, planeFrame, mirror_apply, Complex.neg_re, Complex.neg_im,
      Complex.conj_re, Complex.conj_im, Real.cosh_neg, neg_div]

private theorem complex_lift_hasFDerivAt (ell : ℝ) (p : Plane) :
    HasFDerivAt (fun q : Plane => (lift ell q : ℂ))
      (Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp (differential ell p)) p := by
  have he : (fun q : Plane => (lift ell q : ℂ)) =
      Complex.equivRealProdCLM.symm ∘ coordinates ell := by
    funext q
    change (ThinPartFermi.lift ell q : ℂ) = Complex.equivRealProdCLM.symm (coordinates ell q)
    rw [Complex.equivRealProdCLM_symm_apply]
    rfl
  rw [he]
  exact Complex.equivRealProdCLM.symm.hasFDerivAt.comp p (coordinates_hasFDerivAt ell p)

/-- The raw signed bank chart is differentiable with a nonzero scalar
times a fixed orthogonal map on the orthonormal Fermi frame. -/
theorem raw_bank_frame (ell : ℝ) (hell : ell ≠ 0) (r a : Bool) (c : ℝ) (q : Plane) :
    let f (v : Plane) := lift ell (bankParameters r a c v)
    DifferentiableAt ℝ (fun v => (f v : ℂ)) q ∧
      ∃ α : ℂ, α ≠ 0 ∧ ∀ v,
        fderiv ℝ (fun v => (f v : ℂ)) q (planeFrame ell q.1 v) = α * frameOrientation (r == a) v := by
  dsimp only
  let p := bankParameters r a c q
  have h := (complex_lift_hasFDerivAt ell p).comp q (bankParameters_hasFDerivAt r a c q)
  have hSign : (radialSign r : ℂ) ≠ 0 := by cases r <;> simp [radialSign]
  refine ⟨h.differentiableAt, fermiScale ell p * radialSign r,
    mul_ne_zero (fermiScale_ne ell p) hSign, ?_⟩
  intro v
  change fderiv ℝ ((fun v : Plane => (ThinPartFermi.lift ell v : ℂ)) ∘ bankParameters r a c) q
    (planeFrame ell q.1 v) = _
  rw [h.fderiv, ContinuousLinearMap.comp_apply, bankParametersD_in_frame r a ell c,
    ContinuousLinearMap.comp_apply]
  change Complex.equivRealProdCLM.symm (differential ell p
    (planeFrame ell p.1 ((radialSign r : ℂ) * frameOrientation (r == a) v))) = _
  rw [differential_planeFrame ell hell, mul_assoc]

/-- Postcomposition with a positive native motion changes only the
nonzero complex scale of a developed Fermi frame. -/
theorem postcompose_bank_frame (ell : ℝ) (q : Plane) (f : Plane → ℍ) (s : SL(2, ℝ))
    (hd : DifferentiableAt ℝ (fun v => (f v : ℂ)) q) {flip : Bool} {α : ℂ} (hα : α ≠ 0)
    (hFrame : ∀ v, fderiv ℝ (fun v => (f v : ℂ)) q (planeFrame ell q.1 v) =
      α * frameOrientation flip v) :
    DifferentiableAt ℝ (fun v => (nativeSL2 s (f v) : ℂ)) q ∧
      ∃ β : ℂ, β ≠ 0 ∧ ∀ v,
        fderiv ℝ (fun v => (nativeSL2 s (f v) : ℂ)) q (planeFrame ell q.1 v) =
          β * frameOrientation flip v := by
  obtain ⟨c, hc, h⟩ := LengthMap.motion_deriv s (f q)
  have hEq : (fun v => (nativeSL2 s (f v) : ℂ)) =
    upperExpression (nativeSL2 s) ∘ (fun v => (f v : ℂ)) :=
    funext fun v => (upperExpression_apply _ (f v)).symm
  rw [hEq]
  have hD := (h.hasFDerivAt.restrictScalars ℝ).comp q hd.hasFDerivAt
  refine ⟨hD.differentiableAt, c * α, mul_ne_zero hc hα, fun v => ?_⟩
  rw [hD.fderiv, ContinuousLinearMap.comp_apply, hFrame]
  change (α * frameOrientation flip v) * c = c * α * frameOrientation flip v
  ring

/-- Reflection in the imaginary axis reverses the orientation of the
developed frame independently of its radius and phase. -/
theorem reflect_bank_frame (ell : ℝ) (q : Plane) (f : Plane → ℍ)
    (hd : DifferentiableAt ℝ (fun v => (f v : ℂ)) q) {flip : Bool} {α : ℂ} (hα : α ≠ 0)
    (hFrame : ∀ v, fderiv ℝ (fun v => (f v : ℂ)) q (planeFrame ell q.1 v) =
      α * frameOrientation flip v) :
    DifferentiableAt ℝ (fun v => (conjugation (f v) : ℂ)) q ∧
      ∃ β : ℂ, β ≠ 0 ∧ ∀ v,
        fderiv ℝ (fun v => (conjugation (f v) : ℂ)) q (planeFrame ell q.1 v) =
          β * frameOrientation (!flip) v := by
  have hEq : (fun v => (conjugation (f v) : ℂ)) = mirror ∘ (fun v => (f v : ℂ)) :=
    funext fun v => conjugation_coe (f v)
  rw [hEq]
  have hD := mirror.hasFDerivAt.comp q hd.hasFDerivAt
  refine ⟨hD.differentiableAt, conj α, (map_ne_zero (starRingEnd ℂ)).mpr hα, fun v => ?_⟩
  rw [hD.fderiv, ContinuousLinearMap.comp_apply, hFrame, mirror_mul, mirror_frameOrientation]

end Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionBankFrame

#print axioms Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionBankFrame.raw_bank_frame
