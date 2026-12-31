/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.BersDraft.PieceAreaNative
import Bolza.PaperSkeleton.MetricPants.LiftedSides

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionProjectionArea

open Set Topology MeasureTheory
open scoped UpperHalfPlane
open PaperSkeleton.Model (Surface)
open PaperSkeleton.BersDraft.PieceAreaNative (projection_patch_measurePreserving)
open PaperSkeleton.MetricPants.LiftedSides (projection_open)
open ThinPartAmbientCharts (branch projection_localHomeomorph)

/-- On an open part of a developed hexagon where the native projection is
injective, hyperbolic area projects to the corresponding native surface area. -/
theorem projection_measurePreserving_on_open (X : Surface) {U : Set ℍ}
    (hU : IsOpen U) (hInj : InjOn X.projection U) :
    MeasurePreserving X.projection ((volume : Measure ℍ).restrict U)
      ((PaperSkeleton.Model.volume X).restrict (X.projection '' U)) := by
  let V (z : ℍ) := U ∩ (branch X.group X.disjoint z).target
  have hV (z : ℍ) : IsOpen (V z) :=
    hU.inter (branch X.group X.disjoint z).open_target
  have hSub (z : ℍ) : V z ⊆ U := inter_subset_left
  have hFull : (⋃ z, V z) = U := by
    apply Subset.antisymm (iUnion_subset hSub)
    intro z hz
    exact mem_iUnion.mpr ⟨z, hz,
      (projection_localHomeomorph X.group X.disjoint).self_mem_localInverseAt_target⟩
  obtain ⟨I, hI, hCover⟩ := TopologicalSpace.isOpen_iUnion_countable V hV
  have hImage : (⋃ z ∈ I, X.projection '' V z) = X.projection '' U := by
    rw [← image_iUnion₂, hCover, hFull]
  let μ := Measure.map X.projection ((volume : Measure ℍ).restrict U)
  let ν := PaperSkeleton.Model.volume X
  have hMeas := (PaperSkeleton.ClosedGeodesicsLoops.projection_continuous X).measurable
  have hLocal (z : ℍ) :
      μ.restrict (X.projection '' V z) = (ν.restrict (X.projection '' U)).restrict
        (X.projection '' V z) := by
    have hPre : X.projection ⁻¹' (X.projection '' V z) ∩ U = V z := by
      ext x
      constructor
      · rintro ⟨⟨y, hy, he⟩, hx⟩
        exact (hInj (hSub z hy) hx he) ▸ hy
      · intro hx
        exact ⟨mem_image_of_mem _ hx, hSub z hx⟩
    calc
      _ = Measure.map X.projection ((volume : Measure ℍ).restrict (V z)) := by
        dsimp only [μ]
        rw [Measure.restrict_map hMeas ((projection_open X) _ (hV z)).measurableSet,
          Measure.restrict_restrict (hMeas ((projection_open X) _ (hV z)).measurableSet), hPre]
      _ = ν.restrict (X.projection '' V z) :=
        (projection_patch_measurePreserving X z (hV z) inter_subset_right).map_eq
      _ = _ := (Measure.restrict_restrict_of_subset (image_mono (hSub z))).symm
  have hRestr := (Measure.restrict_biUnion_congr (t := fun z => X.projection '' V z) hI).mpr
    (fun z _ => hLocal z)
  rw [hImage, Measure.restrict_restrict_of_subset (Subset.rfl)] at hRestr
  have hSupport : μ.restrict (X.projection '' U) = μ := by
    dsimp only [μ]
    rw [Measure.restrict_map hMeas ((projection_open X) _ hU).measurableSet,
      Measure.restrict_restrict (hMeas ((projection_open X) _ hU).measurableSet),
      inter_eq_right.mpr (subset_preimage_image X.projection U)]
  exact ⟨hMeas, hSupport.symm.trans hRestr⟩

end Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionProjectionArea
