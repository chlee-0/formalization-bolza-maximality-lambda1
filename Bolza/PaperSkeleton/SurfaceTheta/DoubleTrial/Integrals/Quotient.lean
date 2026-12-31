/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.Integrals.Moments
public import Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.Integrals.Energy

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.Integrals.Quotient

open scoped NNReal
open Set MeasureTheory
open HyperbolicPants.Gluing HyperbolicPants.Area
open PaperSkeleton.Theta (Lengths Triple)
open ThetaFamily.OrbitSurface.ConcreteAtlas ThetaFamily.OrbitSurface.ClosedDouble
open ThetaFamily.OrbitSurface.DoubleArea
open LipschitzNativeH1.Admission
open DoubleTrial.Surface DoubleTrial.Descent Integrals.Moments Integrals.Energy

/-- The squared mass after subtracting the actual volume mean. -/
def centeredMass {α : Type*} [MeasurableSpace α] (μ : Measure α) (F : α → ℝ) : ℝ :=
  ∫ x, (F x - (∫ y, F y ∂μ) / μ.real univ) ^ 2 ∂μ

private theorem centeredMass_eq {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (F : α → ℝ) (hF : Integrable F μ) (hF2 : Integrable (fun x => F x ^ 2) μ)
    (hμ : μ.real univ ≠ 0) :
    centeredMass μ F = (∫ x, F x ^ 2 ∂μ) - (∫ x, F x ∂μ) ^ 2 / μ.real univ := by
  let m := ∫ x, F x ∂μ
  let a := m / μ.real univ
  have h : (fun x => (F x - a) ^ 2) = fun x => F x ^ 2 - (2 * a) * F x + a ^ 2 := by
    funext x
    ring
  change (∫ x, (F x - a) ^ 2 ∂μ) = _
  have hlin : Integrable (fun x => (2 * a) * F x) μ := hF.const_mul _
  have hsub : Integrable (fun x => F x ^ 2 - (2 * a) * F x) μ := hF2.sub hlin
  have hsum :
      (∫ x, F x ^ 2 - (2 * a) * F x + a ^ 2 ∂μ) =
        (∫ x, F x ^ 2 - (2 * a) * F x ∂μ) + ∫ _ : α, a ^ 2 ∂μ :=
    integral_add hsub (integrable_const (a ^ 2))
  rw [h, hsum, integral_sub hF2 hlin, integral_const_mul, integral_const, smul_eq_mul]
  change (∫ x, F x ^ 2 ∂μ) - 2 * a * m + μ.real univ * a ^ 2 =
    (∫ x, F x ^ 2 ∂μ) - m ^ 2 / μ.real univ
  dsimp only [a]
  field_simp [hμ]
  <;> ring

private theorem centeredMass_congr {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F G : α → ℝ} (h : F =ᵐ[μ] G) : centeredMass μ F = centeredMass μ G := by
  unfold centeredMass
  have hi := integral_congr_ae h
  simp only [hi]
  apply integral_congr_ae
  filter_upwards [h] with x hx
  rw [hx]

/-- The denominator used on one pants in the AI trial quotient. -/
def pantsVariance (l : Lengths) (f : Pants (thetaHexagon l) → ℝ) : ℝ :=
  (∫ p, f p ^ 2 ∂pantsArea (thetaHexagon l)) -
    (∫ p, f p ∂pantsArea (thetaHexagon l)) ^ 2 / (2 * Real.pi)

/-- The full area of 4π gives the exact doubled centered mass. -/
theorem surfaceTrial_centered_mass (l : Lengths) (t : Triple) (f : Pants (thetaHexagon l) → ℝ)
    (hc : CuffCompatible t f) {K : ℝ≥0} (hf : LipschitzWith K f) :
    centeredMass (PaperSkeleton.Model.volume (closedDoubleSurface l t)) (surfaceTrial l t f hc) =
      2 * pantsVariance l f := by
  letI := finiteVolume l t
  have ha : (PaperSkeleton.Model.volume (closedDoubleSurface l t)).real univ = 4 * Real.pi :=
    closedDouble_area l t
  have hn : (PaperSkeleton.Model.volume (closedDoubleSurface l t)).real univ ≠ 0 := by
    rw [ha]
    exact mul_ne_zero (by norm_num) Real.pi_ne_zero
  have hF := trial_integrable l t f hc hf id continuous_id
  have hF2 := trial_integrable l t f hc hf (fun z => z ^ 2) (continuous_id.pow 2)
  change Integrable (surfaceTrial l t f hc) (PaperSkeleton.Model.volume (closedDoubleSurface l t)) at hF
  change Integrable (fun x => surfaceTrial l t f hc x ^ 2)
    (PaperSkeleton.Model.volume (closedDoubleSurface l t)) at hF2
  obtain ⟨hm, hM⟩ := surfaceTrial_moments l t f hc hf
  rw [centeredMass_eq _ _ hF hF2 hn, hm, hM, ha, pantsVariance]
  field_simp [Real.pi_ne_zero]
  <;> ring

/-- The native Dirichlet quotient after subtracting the volume mean, in
the convention of the AI manuscript. -/
def trialQuotient (X : PaperSkeleton.Model.Surface) (u : SourceH1 X) : ℝ :=
  sourceDirichlet X u u / centeredMass (sourceVolume X) (sourceValue X u)

/-- An actual H¹ trial on the closed double has the exact AI quotient on
the pants whenever the centered pants mass is positive. -/
theorem surfaceTrial_quotient (l : Lengths) (t : Triple) (f : Pants (thetaHexagon l) → ℝ)
    (hc : CuffCompatible t f) {K : ℝ≥0} (hf : LipschitzWith K f) :
    let X := closedDoubleSurface l t
    ∃ u : SourceH1 X,
      (sourceValue X u =ᵐ[sourceVolume X] surfaceTrial l t f hc) ∧
      sourceDirichlet X u u = 2 * pantsEnergy f ∧
      centeredMass (sourceVolume X) (sourceValue X u) = 2 * pantsVariance l f ∧
      (0 < pantsVariance l f → trialQuotient X u = pantsEnergy f / pantsVariance l f) := by
  obtain ⟨u, hu, hE⟩ := surfaceTrial_dirichlet l t f hc hf
  have hmass : centeredMass (sourceVolume (closedDoubleSurface l t)) (surfaceTrial l t f hc) =
      2 * pantsVariance l f := by
    simpa only [volume_eq] using surfaceTrial_centered_mass l t f hc hf
  have hV := (centeredMass_congr hu).trans hmass
  refine ⟨u, hu, hE, hV, fun hpos => ?_⟩
  rw [trialQuotient, hE, hV]
  field_simp [ne_of_gt hpos]
  <;> ring

end Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.Integrals.Quotient
