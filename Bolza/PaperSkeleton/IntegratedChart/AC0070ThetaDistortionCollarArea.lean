/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.TwistCylinderArea
import Bolza.PaperSkeleton.MetricPants.SystolicTubeChart
import Bolza.ThinPartFermiVolume

/-! Transport the twist shear through the native measure of the two
embedded Fermi collars. Both collars have the same arclength period. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionCollarArea

open MeasureTheory Set
open PaperSkeleton.Model (Surface)
open PaperSkeleton.ClosedGeodesics (AxisData translationLength)
open PaperSkeleton.MetricPants.SystolicTubeChart (nativeMap)
open ThinPartCollarCylinder (Cylinder area)
open ThinPartFermiQuotient (cylinderHomeomorph cylinderHomeomorph_measurePreserving)
open ThinPartFermiMetricVolume (metricVolume_eq_area)
open ThinPartEmbeddedCollar (ambientMap strip)
open ThinPartUniformizingAction (nativeSL2)
open ThinPartConjugatedAction (conjugated quotientHomeomorph)
open scoped UpperHalfPlane

def collarStrip (w : ℝ) : Set Cylinder := Ioo (-w) w ×ˢ univ

/-- The shear in period-one angular coordinates preserves the weighted
hyperbolic measure restricted to the open collar. -/
theorem cylinder_shear_measurePreserving (ell w b : ℝ) :
    MeasurePreserving (TwistCylinder.shear 1 w (b / ell))
      ((area ell).restrict (collarStrip w)) ((area ell).restrict (collarStrip w)) := by
  let μ : Measure ℝ := ThinPartFermiVolume.radialArea ell
  letI : SFinite μ := by
    unfold μ ThinPartFermiVolume.radialArea
    infer_instance
  have h := TwistCylinderArea.shear_measurePreserving 1 w (b / ell) μ
    (volume : Measure UnitAddCircle)
  have hSet : MeasurableSet (collarStrip w) := measurableSet_Ioo.prod MeasurableSet.univ
  have hPre : (TwistCylinder.shear 1 w (b / ell)) ⁻¹' collarStrip w = collarStrip w := by
    ext p
    rfl
  have hr := h.restrict_preimage hSet
  rw [hPre] at hr
  rw [ThinPartFermiVolume.cylinder_area_product]
  exact hr

/-- The actual Fermi chart pushes forward one cylinder period to the
restricted volume of its embedded tube. -/
theorem nativeMap_measurePreserving {X : Surface} {g : X.group} (D : AxisData X g)
    {w : ℝ} (hWidth : 2 * w + translationLength X g / 2 <
      (PaperSkeleton.Model.systole X).toReal) :
    MeasurePreserving (nativeMap D) ((area (translationLength X g)).restrict (collarStrip w))
      ((PaperSkeleton.Model.volume X).restrict (nativeMap D '' collarStrip w)) := by
  let ell := translationLength X g
  letI : NeZero ell := ⟨D.positive.ne'⟩
  let E := nativeSL2 D.matrix
  let Δ := conjugated X.group E
  let F := X.quotient ∘ quotientHomeomorph X.group E ∘
    ambientMap ell Δ (PaperSkeleton.MetricPants.SystolicCuffVolume.period_le D)
  let e := cylinderHomeomorph ell D.positive.ne'
  have hPre : e ⁻¹' collarStrip w = strip ell w := by
    ext q
    change ((e q).1 ∈ Ioo (-w) w ∧ (e q).2 ∈ (univ : Set UnitAddCircle)) ↔
      -w < (e q).1 ∧ (e q).1 < w
    simp only [mem_univ, and_true, mem_Ioo]
  have he := (cylinderHomeomorph_measurePreserving ell D.positive).restrict_preimage
    (show MeasurableSet (collarStrip w) from measurableSet_Ioo.prod MeasurableSet.univ)
  rw [hPre, ← metricVolume_eq_area ell D.positive] at he
  have hF := PaperSkeleton.MetricPants.SystolicCuffVolume.native_measurePreserving D hWidth
  change MeasurePreserving F _ ((PaperSkeleton.Model.volume X).restrict (F '' strip ell w)) at hF
  have hMap : F ∘ e.symm = nativeMap D := rfl
  have hImage : e.symm '' collarStrip w = strip ell w := by
    rw [← hPre]
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      change e (e.symm p) ∈ collarStrip w
      rwa [e.apply_symm_apply]
    · intro hq
      exact ⟨e q, hq, e.symm_apply_apply q⟩
  have hRange : F '' strip ell w = nativeMap D '' collarStrip w := by
    rw [← hImage, ← Set.image_comp, hMap]
  rw [hRange] at hF
  exact hF.comp (he.symm e.toMeasurableEquiv)

/-- The same sewn twist preserves the restricted native volume on each
collar once its expression in the two actual Fermi charts is known. -/
theorem twist_measurePreserving_on_tube {X Y : Surface} {g : X.group} {g' : Y.group}
    (D : AxisData X g) (D' : AxisData Y g') {w b : ℝ}
    (hWidth : 2 * w + translationLength X g / 2 < (PaperSkeleton.Model.systole X).toReal)
    (hWidth' : 2 * w + translationLength Y g' / 2 < (PaperSkeleton.Model.systole Y).toReal)
    (hLength : translationLength Y g' = translationLength X g)
    (T : X.carrier ≃ₜ Y.carrier)
    (hT : ∀ q ∈ collarStrip w, T (nativeMap D q) =
      nativeMap D' (TwistCylinder.shear 1 w (b / translationLength X g) q)) :
    MeasurePreserving T
      ((PaperSkeleton.Model.volume X).restrict (nativeMap D '' collarStrip w))
      ((PaperSkeleton.Model.volume Y).restrict (nativeMap D' '' collarStrip w)) := by
  let ν := (area (translationLength X g)).restrict (collarStrip w)
  let S := TwistCylinder.shear 1 w (b / translationLength X g)
  have hD := nativeMap_measurePreserving D hWidth
  have hD' := nativeMap_measurePreserving D' hWidth'
  rw [hLength] at hD'
  have hS : MeasurePreserving S ν ν := cylinder_shear_measurePreserving _ _ _
  have hEq : T ∘ nativeMap D =ᵐ[ν] nativeMap D' ∘ S := by
    filter_upwards [ae_restrict_mem
      (show MeasurableSet (collarStrip w) from measurableSet_Ioo.prod MeasurableSet.univ)] with q hq
    exact hT q hq
  refine ⟨T.continuous.measurable, ?_⟩
  rw [← hD.map_eq, Measure.map_map T.continuous.measurable hD.measurable,
    Measure.map_congr hEq]
  exact (hD'.comp hS).map_eq

/-- Sum the three collar area identities and the complementary area
identity for one sewn homeomorphism. -/
theorem twist_measurePreserving_of_parts {X Y : Surface}
    (T : X.carrier ≃ₜ Y.carrier)
    {C : Fin 3 → Set X.carrier} {C' : Fin 3 → Set Y.carrier}
    (hC : ∀ i, MeasurableSet (C i)) (hC' : ∀ i, MeasurableSet (C' i))
    (hDisj : Pairwise fun i j => Disjoint (C i) (C j))
    (hDisj' : Pairwise fun i j => Disjoint (C' i) (C' j))
    (hTube : ∀ i, MeasurePreserving T ((PaperSkeleton.Model.volume X).restrict (C i))
      ((PaperSkeleton.Model.volume Y).restrict (C' i)))
    (hOff : MeasurePreserving T ((PaperSkeleton.Model.volume X).restrict (⋃ i, C i)ᶜ)
      ((PaperSkeleton.Model.volume Y).restrict (⋃ i, C' i)ᶜ)) :
    MeasurePreserving T (PaperSkeleton.Model.volume X) (PaperSkeleton.Model.volume Y) := by
  let μ := PaperSkeleton.Model.volume X
  let ν := PaperSkeleton.Model.volume Y
  have hT : Measurable T := T.continuous.measurable
  have hUnion (E : Set Y.carrier) (hE : MeasurableSet E) :
      μ.restrict (⋃ i, C i) (T ⁻¹' E) = ν.restrict (⋃ i, C' i) E := by
    rw [Measure.restrict_iUnion_apply hDisj hC (hT hE),
      Measure.restrict_iUnion_apply hDisj' hC' hE]
    refine tsum_congr fun i => ?_
    rw [← Measure.map_apply hT hE, (hTube i).map_eq]
  refine ⟨hT, Measure.ext fun E hE => ?_⟩
  have hs := congrArg (fun m : Measure X.carrier => m (T ⁻¹' E))
    (Measure.restrict_add_restrict_compl (μ := μ) (MeasurableSet.iUnion hC))
  have ht := congrArg (fun m : Measure Y.carrier => m E)
    (Measure.restrict_add_restrict_compl (μ := ν) (MeasurableSet.iUnion hC'))
  simp only [Measure.add_apply] at hs ht
  change Measure.map T μ E = ν E
  rw [Measure.map_apply hT hE, ← hs, ← ht, hUnion E hE,
    ← Measure.map_apply hT hE, hOff.map_eq]

end Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionCollarArea
