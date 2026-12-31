/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KleinResidualInvariantJets

/-! The Euler and Laplace operators on polynomials in the two trial invariants. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

namespace Bolza.KYBall.KleinResidualInvariantOperators

open scoped ContDiff
open ThinPartFermi (Plane)
open KleinTrialLaplacian (euler)
open ThinPartConformalLaplacian (flatLaplacian)
open KleinResidualInvariantJets

def invariants (p : Plane) : Plane := (radial p, angular p)

def partialS (F : Plane → ℝ) (q : Plane) : ℝ := fderiv ℝ F q (1, 0)

def partialW (F : Plane → ℝ) (q : Plane) : ℝ := fderiv ℝ F q (0, 1)

/-- The Euler derivative on functions of the degree-two and degree-eight invariants. -/
def invariantEuler (F : Plane → ℝ) (q : Plane) : ℝ :=
  2 * q.1 * partialS F q + 8 * q.2 * partialW F q

/-- The positive-sign Euclidean second derivative sum after evaluation
at the two normalized side-plane invariants. -/
def invariantLaplacian (F : Plane → ℝ) (q : Plane) : ℝ :=
  4 * q.1 * partialS (partialS F) q +
    32 * q.2 * partialW (partialS F) q +
    4 * q.2 * q.1 ^ 3 * partialW (partialW F) q +
    4 * partialS F q + 2 * q.1 ^ 3 * partialW F q

private theorem radial_smooth : ContDiff ℝ 2 radial := by
  unfold radial OctagonResidualTrial.radiusSq
  fun_prop

private theorem angular_smooth : ContDiff ℝ 2 angular := by
  unfold angular OctagonResidualTrial.omega
  fun_prop

private theorem invariants_smooth : ContDiff ℝ 2 invariants :=
  radial_smooth.prodMk angular_smooth

private theorem comp_derivative {F : Plane → ℝ} {p : Plane}
    (hF : DifferentiableAt ℝ F (invariants p)) (v : Plane) :
    fderiv ℝ (F ∘ invariants) p v =
      partialS F (invariants p) * fderiv ℝ radial p v +
      partialW F (invariants p) * fderiv ℝ angular p v := by
  have hr := radial_smooth.differentiable (by norm_num) p
  have ha := angular_smooth.differentiable (by norm_num) p
  have hd : HasFDerivAt invariants _ p := hr.hasFDerivAt.prodMk ha.hasFDerivAt
  rw [(hF.hasFDerivAt.comp p hd).fderiv]
  change fderiv ℝ F (invariants p) (fderiv ℝ radial p v, fderiv ℝ angular p v) = _
  have hsplit (a b : ℝ) : ((a, b) : Plane) = a • (1, 0) + b • (0, 1) := by
    ext <;> simp [smul_eq_mul]
  rw [hsplit, map_add, map_smul, map_smul]
  simp [partialS, partialW, smul_eq_mul, mul_comm]

private theorem partial_smooth {F : Plane → ℝ} (hF : ContDiff ℝ 2 F) (v : Plane) :
    ContDiff ℝ 1 (fun p => fderiv ℝ F p v) :=
  (hF.fderiv_right (by norm_num)).clm_apply contDiff_const

theorem euler_invariants {F : Plane → ℝ} (hF : Differentiable ℝ F) :
    euler (F ∘ invariants) = invariantEuler F ∘ invariants := by
  funext p
  change fderiv ℝ (F ∘ invariants) p p = invariantEuler F (invariants p)
  rw [comp_derivative (hF _), radial_fderiv, angular_fderiv]
  unfold invariantEuler invariants radial angular OctagonResidualTrial.radiusSq OctagonResidualTrial.omega
  dsimp only
  ring

theorem euler_second_invariants {F : Plane → ℝ} (hF : ContDiff ℝ 2 F) :
    euler (euler (F ∘ invariants)) = invariantEuler (invariantEuler F) ∘ invariants := by
  have hs : ContDiff ℝ 1 (partialS F) := partial_smooth hF (1, 0)
  have hw : ContDiff ℝ 1 (partialW F) := partial_smooth hF (0, 1)
  have he : ContDiff ℝ 1 (invariantEuler F) := by unfold invariantEuler; fun_prop
  rw [euler_invariants (hF.differentiable (by norm_num))]
  exact euler_invariants (he.differentiable (by norm_num))

private theorem second_direction {F : Plane → ℝ} (hF : ContDiff ℝ 2 F)
    (p v : Plane) :
    fderiv ℝ (fun q => fderiv ℝ (F ∘ invariants) q v) p v =
      (partialS (partialS F) (invariants p) * fderiv ℝ radial p v +
        partialW (partialS F) (invariants p) * fderiv ℝ angular p v) *
        fderiv ℝ radial p v +
      partialS F (invariants p) * fderiv ℝ (fun q => fderiv ℝ radial q v) p v +
      ((partialS (partialW F) (invariants p) * fderiv ℝ radial p v +
        partialW (partialW F) (invariants p) * fderiv ℝ angular p v) *
        fderiv ℝ angular p v +
      partialW F (invariants p) * fderiv ℝ (fun q => fderiv ℝ angular q v) p v) := by
  have hS : Differentiable ℝ (partialS F) :=
    (partial_smooth hF (1, 0)).differentiable (by norm_num)
  have hW : Differentiable ℝ (partialW F) :=
    (partial_smooth hF (0, 1)).differentiable (by norm_num)
  have hr : DifferentiableAt ℝ (fun q => fderiv ℝ radial q v) p :=
    (partial_smooth radial_smooth v).differentiable (by norm_num) p
  have ha : DifferentiableAt ℝ (fun q => fderiv ℝ angular q v) p :=
    (partial_smooth angular_smooth v).differentiable (by norm_num) p
  have hSi := (hS.comp (invariants_smooth.differentiable (by norm_num))) p
  have hWi := (hW.comp (invariants_smooth.differentiable (by norm_num))) p
  have he : (fun q => fderiv ℝ (F ∘ invariants) q v) =
      (partialS F ∘ invariants) * (fun q => fderiv ℝ radial q v) +
        (partialW F ∘ invariants) * (fun q => fderiv ℝ angular q v) :=
    funext fun _ => comp_derivative (hF.differentiable (by norm_num) _) v
  rw [he, fderiv_add (hSi.mul hr) (hWi.mul ha), fderiv_mul hSi hr, fderiv_mul hWi ha]
  simp only [IsAddApply.add_apply, IsSMulApply.smul_apply, smul_eq_mul,
    comp_derivative (hS _), comp_derivative (hW _), Function.comp_apply]
  ring

private theorem mixed_partial {F : Plane → ℝ} (hF : ContDiff ℝ 2 F) (q : Plane) :
    partialS (partialW F) q = partialW (partialS F) q := by
  have hFq : ContDiffAt ℝ 2 F q := hF.contDiffAt
  have hd := (hFq.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  let H := fderiv ℝ (fderiv ℝ F) q
  have hEval (v : Plane) : HasFDerivAt (fun w => fderiv ℝ F w v) (H.flip v) q := by
    simpa only [H, ContinuousLinearMap.comp_zero, zero_add] using
      hd.hasFDerivAt.clm_apply (hasFDerivAt_const v q)
  unfold partialS partialW
  rw [(hEval (0, 1)).fderiv, (hEval (1, 0)).fderiv]
  simpa only [H, ContinuousLinearMap.flip_apply] using
    (hFq.isSymmSndFDerivAt (by norm_num)).eq (1, 0) (0, 1)

theorem laplacian_invariants {F : Plane → ℝ} (hF : ContDiff ℝ 2 F) (p : Plane) :
    flatLaplacian (F ∘ invariants) p = -invariantLaplacian F (invariants p) := by
  obtain ⟨hr, hm, ha⟩ := gradient_products p
  have hr₂ := radial_flatLaplacian p
  have ha₂ := angular_flatLaplacian p
  unfold flatLaplacian at hr₂ ha₂ ⊢
  rw [second_direction hF, second_direction hF, mixed_partial hF]
  unfold invariantLaplacian invariants
  dsimp only
  linear_combination
    -(partialS (partialS F) (radial p, angular p)) * hr -
    2 * (partialW (partialS F) (radial p, angular p)) * hm -
    (partialW (partialW F) (radial p, angular p)) * ha +
    (partialS F (radial p, angular p)) * hr₂ +
    (partialW F (radial p, angular p)) * ha₂

end Bolza.KYBall.KleinResidualInvariantOperators

#print axioms Bolza.KYBall.KleinResidualInvariantOperators.euler_invariants
#print axioms Bolza.KYBall.KleinResidualInvariantOperators.euler_second_invariants
#print axioms Bolza.KYBall.KleinResidualInvariantOperators.laplacian_invariants
