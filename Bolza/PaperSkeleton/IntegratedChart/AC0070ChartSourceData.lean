/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.AC0070ChartDomain
import Bolza.PaperSkeleton.ThetaChart.MarkingReplacement
import Bolza.WPNativeUpperPlanarLInfinity

/-! Change the source of one lift while retaining the clauses of the chart
criterion. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.AC0070ChartSourceData

open Model MeasureTheory WPNativeBeltramiDifferential
open ThetaChart.MarkingReplacement (Fibres)
open ThetaChart.ProjectiveDeckCovariance (coeff)
open CalibrationSum (distortion)
open LengthMap (moved moved_apply moved_chart motion_measurePreserving)
open ThinPartNativeDirichlet (cell)
open ThinPartUniformizingAction (nativeSL2)
open WPNativeQuadraticPullback (upperExpression upperExpression_apply)
open WPNativeUpperPlanarLInfinity (ae_from_upper)
open scoped UpperHalfPlane Topology MatrixGroups

private theorem moved_back (a b : SL(2, ℝ)) (U : ℍ ≃ₜ ℍ) : moved a⁻¹ b⁻¹ (moved a b U) = U := by
  have inv (c : SL(2, ℝ)) (z : ℍ) : nativeSL2 c⁻¹ (nativeSL2 c z) = z := by rw [map_inv]; exact (nativeSL2 c).symm_apply_apply z
  have inv' (c : SL(2, ℝ)) (z : ℍ) : nativeSL2 c (nativeSL2 c⁻¹ z) = z := by rw [map_inv]; exact (nativeSL2 c).apply_symm_apply z
  ext1 z
  rw [moved_apply, moved_apply, inv, inv']

/-- The norm of the coefficient after two motions, at **every** point; differentiability of `U` is not a premise. -/
theorem norm_coeff_moved (a b : SL(2, ℝ)) (U : ℍ ≃ₜ ℍ) (z : ℍ) :
    ‖coeff (moved a b U) (z : ℂ)‖ = ‖coeff U (nativeSL2 a z : ℍ)‖ := by
  by_cases h : DifferentiableAt ℝ (upperExpression U) (nativeSL2 a z : ℍ)
  · exact (moved_chart a b U z h).2.2
  have h' : ¬ DifferentiableAt ℝ (upperExpression (moved a b U)) (z : ℂ) := by
    intro d
    have e : nativeSL2 a⁻¹ (nativeSL2 a z) = z := by rw [map_inv]; exact (nativeSL2 a).symm_apply_apply z
    have := (moved_chart a⁻¹ b⁻¹ (moved a b U) (nativeSL2 a z) (by rw [e]; exact d)).1
    rw [moved_back] at this
    exact h this
  have c (V : ℍ ≃ₜ ℍ) (w : ℍ) (hw : ¬ DifferentiableAt ℝ (upperExpression V) (w : ℂ)) : coeff V (w : ℂ) = 0 := by
    rw [coeff, fderiv_zero_of_not_differentiableAt hw]
    simp [antiPart]
  rw [c _ _ h, c _ _ h']

/-- The energy on a preimage. No premise on `U` or on the set. -/
theorem integral_moved (a b : SL(2, ℝ)) (U : ℍ ≃ₜ ℍ) (A : Set ℍ) :
    ∫ z in nativeSL2 a ⁻¹' A, distortion (coeff (moved a b U)) z = ∫ z in A, distortion (coeff U) z := by
  have e : distortion (coeff (moved a b U)) = fun z => distortion (coeff U) (nativeSL2 a z) := by
    funext z
    rw [distortion, distortion, norm_coeff_moved]
  rw [e]
  exact (motion_measurePreserving a).setIntegral_preimage_emb (nativeSL2 a).toHomeomorph.measurableEmbedding _ A

/-- The expression of a motion has a Lipschitz bound near each point. -/
theorem motion_lipschitz (a : SL(2, ℝ)) (z : ℍ) : ∃ C, ∃ s ∈ 𝓝 (z : ℂ), LipschitzOnWith C (upperExpression (nativeSL2 a)) s := by
  let m := Matrix.SpecialLinearGroup.mapGL ℝ a
  have hm : 0 < m.val.det := by simp [m]
  exact (UpperHalfPlane.hasStrictDerivAt_smul hm z).hasStrictFDerivAt.exists_lipschitzOnWith

/-- The local Lipschitz bound after a motion of the source. -/
theorem lipschitz_moved (a : SL(2, ℝ)) {U : ℍ ≃ₜ ℍ}
    (h : ∀ z : ℍ, ∃ C, ∃ s ∈ 𝓝 (z : ℂ), LipschitzOnWith C (upperExpression U) s) (z : ℍ) :
    ∃ C, ∃ s ∈ 𝓝 (z : ℂ), LipschitzOnWith C (upperExpression (moved a 1 U)) s := by
  obtain ⟨C, s, hs, k⟩ := motion_lipschitz a z
  obtain ⟨D, t, ht, l⟩ := h (nativeSL2 a z)
  have c : ContinuousAt (upperExpression (nativeSL2 a)) (z : ℂ) := k.continuousOn.continuousAt hs
  rw [← upperExpression_apply (nativeSL2 a) z] at ht
  refine ⟨D * C, (s ∩ upperExpression (nativeSL2 a) ⁻¹' t) ∩ {w | 0 < w.im},
    Filter.inter_mem (Filter.inter_mem hs (c ht)) (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds z.im_pos), ?_⟩
  have e : ∀ w ∈ (s ∩ upperExpression (nativeSL2 a) ⁻¹' t) ∩ {w : ℂ | 0 < w.im},
      upperExpression (moved a 1 U) w = (upperExpression U ∘ upperExpression (nativeSL2 a)) w := by
    rintro w ⟨-, hw⟩
    let u : ℍ := ⟨w, hw⟩
    change upperExpression (moved a 1 U) (u : ℂ) = upperExpression U (upperExpression (nativeSL2 a) (u : ℂ))
    rw [upperExpression_apply, upperExpression_apply, upperExpression_apply, moved_apply, map_one]
    rfl
  have q : LipschitzOnWith (D * C) (upperExpression U ∘ upperExpression (nativeSL2 a)) ((s ∩ upperExpression (nativeSL2 a) ⁻¹' t) ∩ {w | 0 < w.im}) :=
    l.comp (k.mono fun _ hx => hx.1.1) fun _ hx => hx.1.2
  intro x hx y hy
  rw [e x hx, e y hy]
  exact q hx hy

/-- Transport all chart conditions for the same lift. The source marking
identifies the projection fibres, and the energy bound uses the image center. -/
theorem source_data {X Y Z : Surface} (a : SL(2, ℝ)) (e : X.carrier ≃ₜ Y.carrier)
    (he : ∀ z : ℍ, Y.projection (nativeSL2 a z) = e (X.projection z))
    (o : ℍ) {U : ℍ ≃ₜ ℍ} {k c : ℝ} (hU : Fibres Y Z U)
    (hLip : ∀ z : ℍ, ∃ C, ∃ s ∈ 𝓝 (z : ℂ), LipschitzOnWith C (upperExpression U) s)
    (hk : 0 < k)
    (hae : ∀ᵐ z : ℍ, DifferentiableAt ℝ (upperExpression U) (z : ℂ) ∧
      0 < realDet (fderiv ℝ (upperExpression U) (z : ℂ)) ∧ ‖coeff U (z : ℂ)‖ ≤ k)
    (hE : (∫ z in cell Y.group (nativeSL2 a o), distortion (coeff U) z) < c) :
    Fibres X Z (moved a 1 U) ∧
      (∀ z : ℍ, ∃ C, ∃ s ∈ 𝓝 (z : ℂ), LipschitzOnWith C (upperExpression (moved a 1 U)) s) ∧
      (∀ᵐ z : ℂ, 0 < z.im → 0 < realDet (fderiv ℝ (upperExpression (moved a 1 U)) z)) ∧
      (∀ᵐ z : ℂ, ‖coeff (moved a 1 U) z‖ ≤ k) ∧
      (∫ z in cell X.group o, distortion (coeff (moved a 1 U)) z) < c := by
  have hMoved := (motion_measurePreserving a).quasiMeasurePreserving.ae hae
  have hOutside (z : ℂ) (hz : z ∉ Set.range UpperHalfPlane.coe) : ¬0 < z.im :=
    fun hi => hz ⟨⟨z, hi⟩, rfl⟩
  refine ⟨fun z w => ?_, lipschitz_moved a hLip, ae_from_upper ?_ ?_,
    ae_from_upper ?_ ?_, ?_⟩
  · have hm (v : ℍ) : moved a 1 U v = U (nativeSL2 a v) := by
      rw [moved_apply, map_one]
      rfl
    rw [hm, hm, hU, he, he, e.injective.eq_iff]
  · filter_upwards [hMoved] with z hz _
    exact (moved_chart a 1 U z hz.1).2.1 hz.2.1
  · exact fun z hz hi => False.elim (hOutside z hz hi)
  · filter_upwards [hMoved] with z hz
    rw [norm_coeff_moved]
    exact hz.2.2
  · intro z hz
    rw [coeff, if_neg (hOutside z hz), norm_zero]
    exact hk.le
  · have hp := AC0070ChartDomain.image_cell (nativeSL2 a) e he o
    have hPreimage : nativeSL2 a ⁻¹' cell Y.group (nativeSL2 a o) = cell X.group o := by
      rw [← hp, Set.preimage_image_eq _ (nativeSL2 a).injective]
    rw [← hPreimage, integral_moved]
    exact hE

end Bolza.PaperSkeleton.IntegratedChart.AC0070ChartSourceData

#print axioms Bolza.PaperSkeleton.IntegratedChart.AC0070ChartSourceData.norm_coeff_moved
#print axioms Bolza.PaperSkeleton.IntegratedChart.AC0070ChartSourceData.integral_moved
#print axioms Bolza.PaperSkeleton.IntegratedChart.AC0070ChartSourceData.lipschitz_moved
#print axioms Bolza.PaperSkeleton.IntegratedChart.AC0070ChartSourceData.source_data
