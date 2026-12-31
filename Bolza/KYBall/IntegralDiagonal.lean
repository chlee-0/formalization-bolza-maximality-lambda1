/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.IntegralLinear
import Bolza.KYBall.IntegralMixedTransport
import Bolza.KYBall.AreaResponseVarianceRotations
import Bolza.KYBall.EnergyCubic

noncomputable section

namespace Bolza.KYBall.IntegralDiagonal

open GluedCurve MeasureTheory WPNativeBolzaEvaluation EnergySymmetry EnergyIntegral
open IntegralMixedTransport
open scoped BigOperators

variable {G : Geometry} {A : ThinPartAmbientL2.Cover G.group G.disjoint}
local notation "μ" => BolzaSpectralInput.nativeVolume G

private def flip (k : Fin 3) : Rotation := if k = 0 then .halfZ else .halfX

private theorem flip_perm (k i : Fin 3) : (flip k).perm i = i := by
  fin_cases k <;> norm_num [flip, Rotation.perm, Fin.ext_iff]

private theorem flip_det (k : Fin 3) : (flip k).det = 1 := by
  fin_cases k <;> norm_num [flip, Rotation.det, Fin.ext_iff]

private theorem flip_sign (k i : Fin 3) : (flip k).sign i ^ 2 = 1 := by
  fin_cases k <;> fin_cases i <;> norm_num [flip, Rotation.sign]

private theorem flip_direction (k : Fin 3) : (flip k).directionSign k = -1 := by
  fin_cases k <;> norm_num [flip, Rotation.directionSign, Rotation.det, Rotation.sign]

private theorem flip_S (k : Fin 3) (p : Space) :
    Inputs.S G ((flip k).homeomorph p) = Inputs.S G p := by
  fin_cases k
  · exact AreaResponseVarianceRotations.rotate_invariant G .negation p
  · exact AreaResponseVarianceRotations.rotate_invariant G .reciprocal p
  · exact AreaResponseVarianceRotations.rotate_invariant G .reciprocal p

private theorem corrector_diagonal (P : Inputs.Frame G A) (inp : Inputs.Bounds P)
    (x y : Budgets.Triple) (i : Fin 3) :
    Integrable (fun p => lin (ν G x y p) (EnergyFrame.Y P x i p) (EnergyFrame.Y P x i p)) μ ∧
      (∫ p, lin (ν G x y p) (EnergyFrame.Y P x i p) (EnergyFrame.Y P x i p) ∂μ) = 0 := by
  let a := Reference.gradient G (Inputs.Z P i)
  have h := IntegralLinear.weighted_diagonal_zero P inp x y (fun _ => 1) a
    (IntegralRegularity.gradient_memLp A _ (Inputs.smooth_Z P i)) aestronglyMeasurable_const
    (K := 1) (ae_of_all _ (fun _ => by simp)) (by
      intro k
      obtain ⟨ch, _, hanti, hν, _, hZ⟩ := rotation_law P (flip k)
      exact ⟨ch, 1, hanti, by norm_num, ae_of_all _ (fun _ => rfl),
        by simpa only [flip_perm, flip_det] using hZ i,
        by simpa only [flip_perm, flip_direction, neg_one_smul] using hν k⟩)
  have he : (fun p => lin (ν G x y p) (EnergyFrame.Y P x i p) (EnergyFrame.Y P x i p)) =
      fun p => x i ^ 2 * (1 * lin (ν G x y p) (a p) (a p)) := by
    funext p
    simp only [EnergyFrame.Y, a, Complex.real_smul, lin, Complex.mul_re, Complex.mul_im,
      Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [he, integral_const_mul, h.2, mul_zero]
  exact ⟨h.1.const_mul _, rfl⟩

/-- Each corrector square has trivial character under the half turns. -/
theorem corrector (P : Inputs.Frame G A) (inp : Inputs.Bounds P) (x y : Budgets.Triple) :
    (∫ p, pairAt 1 (lin (ν G x y p))
      (fun i => EnergyFrame.Y P x i p) (fun i => EnergyFrame.Y P x i p) ∂μ) = 0 := by
  simp only [EnergyCubic.pairAt_one]
  rw [integral_finsetSum _ (fun i _ => (corrector_diagonal P inp x y i).1)]
  exact Finset.sum_eq_zero fun i _ => (corrector_diagonal P inp x y i).2

private theorem cap_integrability_data (P : Inputs.Frame G A) (inp : Inputs.Bounds P) (t : ℝ) :
    AEStronglyMeasurable (cap G t) μ ∧
      ∀ᵐ p ∂μ, ‖cap G t p‖ ≤ 2 * 0.378 ^ 2 * t ^ 2 / 2 := by
  have hm := IntegralRegularity.mu_measurable G
  have hS : Measurable (Inputs.S G) :=
    Finset.measurable_sum _ fun i _ => (hm i).norm.pow_const 2
  have hcap : Measurable (cap G t) :=
    (hS.mul measurable_const).div measurable_const
  refine ⟨hcap.aestronglyMeasurable, ?_⟩
  filter_upwards [inp.beltrami] with p hp
  have hpos : 0 ≤ Inputs.S G p := Finset.sum_nonneg fun i _ => sq_nonneg _
  rw [cap, Real.norm_of_nonneg (div_nonneg (mul_nonneg hpos (sq_nonneg t)) (by norm_num))]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hp (sq_nonneg t)) (by norm_num)

private theorem isotropic_diagonal (P : Inputs.Frame G A) (inp : Inputs.Bounds P)
    (y : Budgets.Triple) (t : ℝ) (i : Fin 3) :
    Integrable (fun p => cap G t p * lin (ν G 0 y p) (EnergyFrame.X P i p) (EnergyFrame.X P i p)) μ ∧
      (∫ p, cap G t p * lin (ν G 0 y p) (EnergyFrame.X P i p) (EnergyFrame.X P i p) ∂μ) = 0 := by
  obtain ⟨hw, hK⟩ := cap_integrability_data P inp t
  apply IntegralLinear.weighted_diagonal_zero P inp 0 y (cap G t) (EnergyFrame.X P i)
    (IntegralRegularity.gradient_memLp A _ (P.smooth i)) hw hK
  intro k
  obtain ⟨ch, hm, hanti, hn, hX, _⟩ := rotation_law P (flip k)
  refine ⟨ch, (flip k).sign i, hanti, flip_sign k i, ae_of_all _ (fun p => ?_), ?_, ?_⟩
  · simp only [cap, hm, flip_S]
  · simpa only [flip_perm] using hX i
  · simpa only [flip_perm, flip_direction, neg_one_smul] using hn k

/-- The isotropic weight is invariant under both half turns. -/
theorem isotropic (P : Inputs.Frame G A) (inp : Inputs.Bounds P) (y : Budgets.Triple) (t : ℝ) :
    (∫ p, cap G t p * LX P (ν G 0 y) p ∂μ) = 0 := by
  simp only [LX, EnergyCubic.pairAt_one, Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => (isotropic_diagonal P inp y t i).1)]
  exact Finset.sum_eq_zero fun i _ => (isotropic_diagonal P inp y t i).2

end Bolza.KYBall.IntegralDiagonal
