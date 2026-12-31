/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionProjectionArea

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionProjectionNull

open Set Filter Topology MeasureTheory
open PaperSkeleton.Model (Surface)
open PaperSkeleton.ClosedGeodesicsLoops (projection_covering projection_continuous)
open PaperSkeleton.MetricPants.LiftedSides (projection_open)
open AC0070ThetaDistortionProjectionArea (projection_measurePreserving_on_open)
open scoped UpperHalfPlane

private def branchTarget (X : Surface) (z : ℍ) : Set ℍ :=
  ((projection_covering X).isLocalHomeomorph.localInverseAt z).target

private theorem branchTarget_open (X : Surface) (z : ℍ) : IsOpen (branchTarget X z) :=
  ((projection_covering X).isLocalHomeomorph.localInverseAt z).open_target

private theorem branchTarget_cover (X : Surface) : ∃ I : Set ℍ, I.Countable ∧
    (⋃ z ∈ I, branchTarget X z) = univ := by
  obtain ⟨I, hI, h⟩ := TopologicalSpace.isOpen_iUnion_countable (branchTarget X) (branchTarget_open X)
  refine ⟨I, hI, h.trans (eq_univ_of_forall fun z => ?_)⟩
  exact mem_iUnion.mpr ⟨z, (projection_covering X).isLocalHomeomorph.self_mem_localInverseAt_target⟩

private theorem branchTarget_embedding (X : Surface) (z : ℍ) :
    IsOpenEmbedding (fun p : branchTarget X z => X.projection p.val) := by
  let e := (projection_covering X).isLocalHomeomorph.localInverseAt z
  have h := e.symm.isOpenEmbedding_restrict
  change IsOpenEmbedding (fun p : branchTarget X z => e.symm p.val) at h
  rw [(projection_covering X).isLocalHomeomorph.localInverseAt_symm z] at h
  exact h

private theorem branchTarget_preserving (X : Surface) (z : ℍ) :
    MeasurePreserving X.projection ((volume : Measure ℍ).restrict (branchTarget X z))
      ((PaperSkeleton.Model.volume X).restrict (X.projection '' branchTarget X z)) :=
  projection_measurePreserving_on_open X (branchTarget_open X z) fun x hx y hy he =>
    congrArg Subtype.val ((branchTarget_embedding X z).injective
      (show X.projection (⟨x, hx⟩ : branchTarget X z).val =
        X.projection (⟨y, hy⟩ : branchTarget X z).val from he))

private theorem branch_image_null (X : Surface) (z : ℍ) {N : Set ℍ}
    (hN : (volume : Measure ℍ) N = 0) :
    (PaperSkeleton.Model.volume X) (X.projection '' (N ∩ branchTarget X z)) = 0 := by
  let U := branchTarget X z
  let P := X.projection
  let ν := PaperSkeleton.Model.volume X
  let W := toMeasurable (volume : Measure ℍ) N ∩ U
  have hW₁ : MeasurableSet W := (measurableSet_toMeasurable _ _).inter (branchTarget_open X z).measurableSet
  have hW₂ : W ⊆ U := inter_subset_right
  have hnW : (volume : Measure ℍ) W = 0 :=
    measure_mono_null inter_subset_left ((measure_toMeasurable N).trans hN)
  have hImg : MeasurableSet (P '' W) := by
    let f : U → X.carrier := fun x => P x.val
    have hEq : f '' (Subtype.val ⁻¹' W : Set U) = P '' W := by
      ext v
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨q.val, hq, rfl⟩
      · rintro ⟨q, hq, rfl⟩
        exact ⟨⟨q, hW₂ hq⟩, hq, rfl⟩
    rw [← hEq]
    exact (branchTarget_embedding X z).measurableEmbedding.measurableSet_image.mpr
      (hW₁.preimage continuous_subtypeVal.measurable)
  have hPre : P ⁻¹' (P '' W) ∩ U = W := by
    ext q
    constructor
    · rintro ⟨⟨v, hv, he⟩, hq⟩
      have h : v = q := congrArg Subtype.val ((branchTarget_embedding X z).injective
        (show P (⟨v, hW₂ hv⟩ : U).val = P (⟨q, hq⟩ : U).val from he))
      exact h ▸ hv
    · exact fun hq => ⟨mem_image_of_mem _ hq, hW₂ hq⟩
  have hm := branchTarget_preserving X z
  have hVal := congrArg (fun μ : Measure X.carrier => μ (P '' W)) hm.map_eq
  change Measure.map P ((volume : Measure ℍ).restrict U) (P '' W) =
    (ν.restrict (P '' U)) (P '' W) at hVal
  rw [Measure.map_apply hm.measurable hImg, Measure.restrict_apply (hm.measurable hImg),
    hPre, Measure.restrict_apply hImg, inter_eq_left.mpr (image_mono hW₂), hnW] at hVal
  exact measure_mono_null (image_mono (inter_subset_inter_left _ (subset_toMeasurable _ _))) hVal.symm

/-- The image of a hyperbolic area-null set has zero native surface area,
including when the null set was specified by a nonmeasurable predicate. -/
theorem projection_image_null (X : Surface) {N : Set ℍ} (hN : (volume : Measure ℍ) N = 0) :
    (PaperSkeleton.Model.volume X) (X.projection '' N) = 0 := by
  obtain ⟨I, hI, hCover⟩ := branchTarget_cover X
  letI countableBranches : Countable I := hI.to_subtype
  apply measure_mono_null (t := ⋃ z : I, X.projection '' (N ∩ branchTarget X z.val)) _
    (measure_iUnion_null fun z => branch_image_null X z.val hN)
  rintro _ ⟨p, hp, rfl⟩
  have h : p ∈ ⋃ z ∈ I, branchTarget X z := hCover.symm ▸ mem_univ p
  obtain ⟨z, hzI, hz⟩ := mem_iUnion₂.mp h
  exact mem_iUnion.mpr ⟨⟨z, hzI⟩, p, ⟨hp, hz⟩, rfl⟩

/-- Global almost-everywhere native regularity upstairs holds for every lift
of almost every surface point. -/
theorem ae_all_lifts (X : Surface) {G : ℍ → Prop} (h : ∀ᵐ z ∂(volume : Measure ℍ), G z) :
    ∀ᵐ x ∂PaperSkeleton.Model.volume X, ∀ z, X.projection z = x → G z := by
  rw [ae_iff] at h ⊢
  apply measure_mono_null (t := X.projection '' {z | ¬ G z}) _ (projection_image_null X h)
  intro x hx
  change ¬ (∀ z, X.projection z = x → G z) at hx
  push Not at hx
  obtain ⟨z, he, hz⟩ := hx
  exact ⟨z, hz, he⟩

/-- A surface property holding almost everywhere pulls back to the full cover. -/
theorem ae_pull_projection (X : Surface) {G : X.carrier → Prop}
    (h : ∀ᵐ x ∂PaperSkeleton.Model.volume X, G x) :
    ∀ᵐ z ∂(volume : Measure ℍ), G (X.projection z) := by
  obtain ⟨I, hI, hCover⟩ := branchTarget_cover X
  letI : Countable I := hI.to_subtype
  have hc : (⋃ z : I, branchTarget X z.val) = univ := by
    rw [← hCover]
    ext p
    exact ⟨fun hp => by
      obtain ⟨z, hz⟩ := mem_iUnion.mp hp
      exact mem_iUnion₂.mpr ⟨z.val, z.property, hz⟩, fun hp => by
      obtain ⟨z, hzI, hz⟩ := mem_iUnion₂.mp hp
      exact mem_iUnion.mpr ⟨⟨z, hzI⟩, hz⟩⟩
  rw [← Measure.restrict_univ (μ := (volume : Measure ℍ)), ← hc, ae_restrict_iUnion_iff]
  intro z
  exact (branchTarget_preserving X z.val).quasiMeasurePreserving.ae (ae_restrict_of_ae h)

end Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionProjectionNull

#print axioms Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionProjectionNull.ae_pull_projection
