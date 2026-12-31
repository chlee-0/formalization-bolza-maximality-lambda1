/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionPantsMeasure
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionHalfFermi

/-! A collar in the placed double is the disjoint union of two open
pants half-bands. Define its reflection sheet by sheet, without a
global signed cylinder on the intermediate surface. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionSewnReflection

open MeasureTheory Set
open HyperbolicPolygons.Hexagon (RightAngledHexagon)
open HyperbolicPants.Area (pantsArea)
open HyperbolicPants.Gluing (Pants)
open ThetaFamily.Double (Double incl)
open ThetaFamily.DoubleTopology (incl_closedEmbedding incl_continuous)
open ThetaFamily.DoubleDecomposition.PantsInterior (pantsCuffs)
open ThetaFamily.DoubleDecomposition.SewnSides (sewnSide sewnSide_open incl_mem_sewnSide)
open ThetaFamily.Symmetry.PantsCongruence (seamReflection)
open ThetaFamily.OrbitSurface.DoubleVolumeData (sewnVolume)
open AC0070ThetaDistortionPantsMeasure
  (incl_measurePreserving_inside pants_reflection_measurePreserving)
open scoped ENNReal

/-- The two open halves form the portion of a collar used in the
energy estimate. -/
def sewnCollar (H : RightAngledHexagon) (t : Fin 3 → ℝ) (B : Set (Pants H)) :
    Set (Double H t) :=
  (incl H t false '' B) ∪ (incl H t true '' B)

/-- Area of the sewn collar is exactly twice the pants half-area. -/
theorem sewnCollar_area (H : RightAngledHexagon) (t : Fin 3 → ℝ)
    {B : Set (Pants H)} (hB : MeasurableSet B) (hInside : B ⊆ (pantsCuffs H)ᶜ) :
    sewnVolume H t (sewnCollar H t B) = pantsArea H B + pantsArea H B := by
  have hSide (j : Bool) : incl H t j '' B ⊆ sewnSide H t j := Set.image_mono hInside
  have hDisj : Disjoint (incl H t false '' B) (incl H t true '' B) :=
    (ThetaFamily.DoubleDecomposition.SewnSides.sewnSides_disjoint H t).mono
      (hSide false) (hSide true)
  have hM (j : Bool) : MeasurableSet (incl H t j '' B) :=
    (incl_closedEmbedding H t j).measurableEmbedding.measurableSet_image.mpr hB
  have hMass (j : Bool) : sewnVolume H t (incl H t j '' B) = pantsArea H B := by
    have h := congrArg (fun μ : Measure (Double H t) => μ univ)
      (incl_measurePreserving_inside H t j hB hInside).map_eq
    rw [Measure.map_apply (incl_continuous H t j).measurable MeasurableSet.univ,
      preimage_univ, Measure.restrict_apply_univ, Measure.restrict_apply_univ] at h
    exact h.symm
  rw [sewnCollar, measure_union hDisj (hM true), hMass false, hMass true]

/-- A pair of equal Fermi half-band measures gives the exact collar
area and the literal manuscript budget, on the sewn double. -/
theorem reference_sewnCollar_area_lt (H : RightAngledHexagon) (t : Fin 3 → ℝ)
    {B : Set (Pants H)} (hB : MeasurableSet B) (hInside : B ⊆ (pantsCuffs H)ᶜ)
    (hArea : pantsArea H B = ENNReal.ofReal (PaperSkeleton.WPLeaf.bolzaLength *
      Real.sinh (9 / 16))) :
    (sewnVolume H t).real (sewnCollar H t B) < 3.64 := by
  have hNonneg : 0 ≤ PaperSkeleton.WPLeaf.bolzaLength * Real.sinh (9 / 16) :=
    mul_nonneg PaperSkeleton.BolzaFN.length_pos.le (Real.sinh_nonneg_iff.mpr (by norm_num))
  rw [Measure.real_def, sewnCollar_area H t hB hInside, hArea,
    ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hNonneg]
  have h := PaperSkeleton.MetricPants.BolzaCollarArea.reference_area_lt
    PaperSkeleton.BolzaFN.length_pos.le le_rfl
  linarith

/-- The reflection acts on each pant separately. Its measurable
extension across the cuff is used only with the restricted collar
measure. -/
theorem exists_sewnCollar_reflection (H : RightAngledHexagon) (t : Fin 3 → ℝ)
    {B : Set (Pants H)} (hB : MeasurableSet B) (hInside : B ⊆ (pantsCuffs H)ᶜ)
    (hR : seamReflection H ⁻¹' B = B) :
    ∃ σ : Double H t → Double H t,
      MeasurePreserving σ ((sewnVolume H t).restrict (sewnCollar H t B))
        ((sewnVolume H t).restrict (sewnCollar H t B)) ∧
      ∀ j x, x ∈ B → σ (incl H t j x) = incl H t j (seamReflection H x) := by
  classical
  let F (j : Bool) : Double H t → Double H t :=
    Function.extend (incl H t j) (incl H t j ∘ seamReflection H) id
  let σ := (sewnSide H t false).piecewise (F false) (F true)
  have hF (j : Bool) : Measurable (F j) :=
    (incl_closedEmbedding H t j).measurableEmbedding.measurable_extend
      ((incl_continuous H t j).measurable.comp (seamReflection H).continuous.measurable)
      measurable_id
  have hσ : Measurable σ :=
    Measurable.piecewise (sewnSide_open H t false).measurableSet (hF false) (hF true)
  have hOn (j : Bool) (x : Pants H) (hx : x ∈ B) :
      σ (incl H t j x) = incl H t j (seamReflection H x) := by
    have hAt : F j (incl H t j x) = incl H t j (seamReflection H x) :=
      (incl_closedEmbedding H t j).injective.extend_apply _ _ x
    cases j
    · have hj : incl H t false x ∈ sewnSide H t false := ⟨x, hInside hx, rfl⟩
      exact (piecewise_eq_of_mem _ _ _ hj).trans hAt
    · have hj : incl H t true x ∉ sewnSide H t false := by
        intro hm
        cases ((incl_mem_sewnSide H t true false x).mp hm).1
      exact (piecewise_eq_of_notMem _ _ _ hj).trans hAt
  let μ (j : Bool) := (sewnVolume H t).restrict (incl H t j '' B)
  have hRest := (pants_reflection_measurePreserving H).restrict_preimage hB
  rw [hR] at hRest
  have hMap (j : Bool) : Measure.map σ (μ j) = μ j := by
    have hIncl := incl_measurePreserving_inside H t j hB hInside
    change MeasurePreserving (incl H t j) ((pantsArea H).restrict B) (μ j) at hIncl
    have hEq : σ ∘ incl H t j =ᵐ[(pantsArea H).restrict B] incl H t j ∘ seamReflection H := by
      filter_upwards [ae_restrict_mem hB] with x hx
      exact hOn j x hx
    calc
      Measure.map σ (μ j) = Measure.map (σ ∘ incl H t j) ((pantsArea H).restrict B) := by
        rw [← hIncl.map_eq, Measure.map_map hσ hIncl.measurable]
      _ = Measure.map (incl H t j ∘ seamReflection H) ((pantsArea H).restrict B) :=
        Measure.map_congr hEq
      _ = μ j := (hIncl.comp hRest).map_eq
  have hSide (j : Bool) : incl H t j '' B ⊆ sewnSide H t j := Set.image_mono hInside
  have hD : Disjoint (incl H t false '' B) (incl H t true '' B) :=
    (ThetaFamily.DoubleDecomposition.SewnSides.sewnSides_disjoint H t).mono
      (hSide false) (hSide true)
  have hM : MeasurableSet (incl H t true '' B) :=
    (incl_closedEmbedding H t true).measurableEmbedding.measurableSet_image.mpr hB
  refine ⟨σ, ⟨hσ, ?_⟩, hOn⟩
  rw [sewnCollar, Measure.restrict_union hD hM]
  change Measure.map σ (μ false + μ true) = μ false + μ true
  rw [Measure.map_add _ _ hσ, hMap false, hMap true]

end Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionSewnReflection
