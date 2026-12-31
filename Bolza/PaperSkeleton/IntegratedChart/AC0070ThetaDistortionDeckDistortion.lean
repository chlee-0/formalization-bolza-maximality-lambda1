/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.LengthTile
import Bolza.PaperSkeleton.ThetaChart.MarkingReplacement
import Bolza.SpectralTrace.NativeFundamentalDomain

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionDeckDistortion

open MeasureTheory Set Filter
open PaperSkeleton.Model (Surface)
open PaperSkeleton.ClosedGeodesicsLoops (projection_invariant)
open PaperSkeleton.Straightening.Simplicity (projection_eq_iff_deck)
open ThetaChart.MarkingReplacement (Fibres exists_deck)
open ThetaChart.ProjectiveDeckCovariance (coeff)
open ThinPartUniformizingAction (nativeSL2)
open ThinPartAmbientCharts (action)
open ThinPartIsometryAnalytic (groups_analytic)
open WPNativeQuadraticPullback (upperExpression)
open WPNativeBeltramiDifferential (realDet linearPart antiPart)
open LengthMap (moved moved_apply moved_chart EnergyOn)
open scoped UpperHalfPlane MatrixGroups

/-- A change of source deck representative changes the target by the
corresponding positive deck motion of the same lift. -/
theorem deck_equivariance {X Y : Surface} (U : ℍ ≃ₜ ℍ) (hU : Fibres X Y U) (g : X.group) :
    ∃ d : Y.group, ∀ z, (d : ℍ ≃ᵢ ℍ) (U z) = U ((g : ℍ ≃ᵢ ℍ) z) :=
  exists_deck Y U g fun z => (hU _ _).mpr (projection_invariant X g z).symm

/-- Deck transport preserves differentiability, positive determinant,
and the modulus of the Beltrami coefficient. -/
theorem deck_chart {X Y : Surface} (U : ℍ ≃ₜ ℍ) (hU : Fibres X Y U) (g : X.group) (z : ℍ)
    (hz : DifferentiableAt ℝ (upperExpression U) (z : ℂ)) :
    let w := (g : ℍ ≃ᵢ ℍ) z
    DifferentiableAt ℝ (upperExpression U) (w : ℂ) ∧
      (0 < realDet (fderiv ℝ (upperExpression U) (z : ℂ)) →
        0 < realDet (fderiv ℝ (upperExpression U) (w : ℂ))) ∧
      ‖coeff U (w : ℂ)‖ = ‖coeff U (z : ℂ)‖ := by
  dsimp only
  obtain ⟨d, hd⟩ := deck_equivariance U hU g
  obtain ⟨a, ha⟩ := X.orientation g
  obtain ⟨b, hb⟩ := Y.orientation d
  have hBack (v : ℍ) : nativeSL2 a⁻¹ ((g : ℍ ≃ᵢ ℍ) v) = v := by
    rw [← ha, nativeSL2.map_inv]
    exact (nativeSL2 a).symm_apply_apply v
  have hMove : moved a⁻¹ b U = U := by
    ext1 v
    rw [moved_apply, hb, hd, ← ha, nativeSL2.map_inv]
    exact congrArg U ((nativeSL2 a).apply_symm_apply v)
  have h := moved_chart a⁻¹ b U ((g : ℍ ≃ᵢ ℍ) z) (by rwa [hBack])
  rwa [hBack, hMove] at h

private theorem coefficient_zero_of_nondifferentiable (U : ℍ ≃ₜ ℍ) (z : ℍ)
    (h : ¬ DifferentiableAt ℝ (upperExpression U) (z : ℂ)) : coeff U (z : ℂ) = 0 := by
  have hp : 0 < (z : ℂ).im := z.im_pos
  rw [coeff, if_pos hp, fderiv_zero_of_not_differentiableAt h]
  simp [antiPart, linearPart]

/-- Distortion is constant on every fibre of a native lift. In the
nondifferentiable case the library derivative is zero at both lifts. -/
theorem distortion_eq_on_fibres {X Y : Surface} (U : ℍ ≃ₜ ℍ) (hU : Fibres X Y U) {z w : ℍ}
    (h : X.projection z = X.projection w) :
    CalibrationSum.distortion (coeff U) z = CalibrationSum.distortion (coeff U) w := by
  obtain ⟨g, rfl⟩ := (projection_eq_iff_deck X z w).mp h
  by_cases hd : DifferentiableAt ℝ (upperExpression U) (z : ℂ)
  · simp only [CalibrationSum.distortion, (deck_chart U hU g z hd).2.2]
  · have hd' : ¬ DifferentiableAt ℝ (upperExpression U) ((g : ℍ ≃ᵢ ℍ) z : ℂ) := by
      intro h'
      apply hd
      have hBack := (deck_chart U hU g⁻¹ ((g : ℍ ≃ᵢ ℍ) z) h').1
      change DifferentiableAt ℝ (upperExpression U)
        (((g : ℍ ≃ᵢ ℍ).symm ((g : ℍ ≃ᵢ ℍ) z)) : ℂ) at hBack
      rwa [IsometryEquiv.symm_apply_apply] at hBack
    simp only [CalibrationSum.distortion, coefficient_zero_of_nondifferentiable U z hd,
      coefficient_zero_of_nondifferentiable U _ hd']

/-- Propagate the energy witness's differential bounds on a fundamental
domain to the whole cover without selecting a different length lift. -/
theorem ae_regular_of_energyOn {X Y : Surface} (U : ℍ ≃ₜ ℍ) (hU : Fibres X Y U)
    {A : Set ℍ} (hMeas : MeasurableSet A)
    (hA : letI := action X.group; IsFundamentalDomain X.group A (volume : Measure ℍ))
    {k q : ℝ} (hEnergy : EnergyOn k q U A) :
    ∀ᵐ z : ℍ, DifferentiableAt ℝ (upperExpression U) (z : ℂ) ∧
      0 < realDet (fderiv ℝ (upperExpression U) (z : ℂ)) ∧ ‖coeff U (z : ℂ)‖ ≤ k := by
  letI := action X.group
  letI : Countable X.group := SpectralTrace.NativeFundamentalDomain.countable X.group X.disjoint
  let P (z : ℍ) := DifferentiableAt ℝ (upperExpression U) (z : ℂ) ∧
    0 < realDet (fderiv ℝ (upperExpression U) (z : ℂ)) ∧ ‖coeff U (z : ℂ)‖ ≤ k
  have hOn : ∀ᵐ z : ℍ, z ∈ A → P z := (ae_restrict_iff' hMeas).mp hEnergy.1
  have hDeck : ∀ᵐ z : ℍ, ∀ g : X.group, (g : ℍ ≃ᵢ ℍ) z ∈ A → P ((g : ℍ ≃ᵢ ℍ) z) :=
    ae_all_iff.mpr fun g => (SpectralTrace.NativeDeckVolume.measurePreserving X.group X.disjoint
      (groups_analytic X.group) g).quasiMeasurePreserving.ae hOn
  filter_upwards [hDeck, hA.ae_covers] with z hz hzA
  obtain ⟨g, hg⟩ := hzA
  have hGood := hz g hg
  obtain ⟨hr, hp, hn⟩ := deck_chart U hU g⁻¹ ((g : ℍ ≃ᵢ ℍ) z) hGood.1
  have hBack : (g⁻¹ : X.group) • ((g : ℍ ≃ᵢ ℍ) z) = z := inv_smul_smul g z
  change ((g⁻¹ : X.group) : ℍ ≃ᵢ ℍ) ((g : ℍ ≃ᵢ ℍ) z) = z at hBack
  rw [hBack] at hr hp hn
  exact ⟨hr, hp hGood.2.1, hn.trans_le hGood.2.2⟩

end Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionDeckDistortion
