/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.OrbitSurface.NativeTransport
public import Bolza.ThetaFamily.OrbitSurface.ReflectionVolume

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.PieceAreaNative

open scoped UpperHalfPlane MatrixGroups
open Set MeasureTheory
open PaperSkeleton.Model (Surface)
open ThetaFamily.OrbitSurface.NativeTransport (quotient_volume)
open ThetaFamily.DoubleAtlasBall (pieceOrientation)
open ThinPartAmbientCharts (branch)
open ThinPartEmbeddedCollar (ambientProjection ambientProjection_open)
open ThinPartUniformizingAction (nativeSL2)

/-- The native measure on an open projection patch is the pushforward of
hyperbolic area upstairs. Here the target measure is the actual surface volume. -/
theorem projection_patch_measurePreserving (X : Surface) (z : ℍ) {U : Set ℍ}
    (hU : IsOpen U) (hbranch : U ⊆ (branch X.group X.disjoint z).target) :
    MeasurePreserving X.projection ((volume : Measure ℍ).restrict U)
      ((Model.volume X).restrict (X.projection '' U)) := by
  have he : X.quotient ∘ ambientProjection X.group = X.projection :=
    funext X.projection_eq
  have himg : X.projection '' U = X.quotient '' (ambientProjection X.group '' U) := by
    rw [← he, image_comp]
  have hopen : IsOpen (X.projection '' U) := by
    rw [himg]
    exact X.quotient.isOpenMap _ (ambientProjection_open X.group U hU)
  have hpre : X.quotient ⁻¹' (X.projection '' U) = ambientProjection X.group '' U := by
    rw [himg, preimage_image_eq _ X.quotient.injective]
  have h := ThinPartConjugatedGeometry.projection_open_measurePreserving X.group X.disjoint
    (ThinPartIsometryAnalytic.groups_analytic X.group) z U hU hbranch
  have hq := quotient_volume X
  have heq := Measure.restrict_map hq.measurable hopen.measurableSet
    (μ := ThinPartAmbientVolume.metricVolume X.group X.disjoint)
  rw [hq.map_eq, hpre] at heq
  refine ⟨?_, ?_⟩
  · rw [← he]
    exact hq.measurable.comp h.measurable
  · calc
      _ = Measure.map X.quotient
          (Measure.map (ambientProjection X.group) ((volume : Measure ℍ).restrict U)) := by
        rw [Measure.map_map hq.measurable h.measurable, he]
      _ = _ := by rw [h.map_eq, heq]

/-- Both signs of the Möbius coordinate transition preserve hyperbolic area on
the corresponding open domains. -/
theorem motion_patch_measurePreserving (a : SL(2, ℝ)) (reverse : Bool) {U : Set ℍ}
    (hU : IsOpen U) :
    MeasurePreserving (nativeSL2 a * pieceOrientation reverse : ℍ ≃ᵢ ℍ)
      ((volume : Measure ℍ).restrict U)
      ((volume : Measure ℍ).restrict ((nativeSL2 a * pieceOrientation reverse) '' U)) := by
  let m := nativeSL2 a * pieceOrientation reverse
  have hm : MeasurePreserving m (volume : Measure ℍ) volume :=
    ThetaFamily.OrbitSurface.ReflectionVolume.pieceMotion_measurePreserving reverse a
  have himg : m '' (univ : Set ℍ) = univ := by
    rw [image_univ, m.surjective.range_eq]
  exact ThinPartCollarVolume.restrict_injective_image m volume volume univ U univ
    hm.measurable m.injective.injOn himg
    (by simpa only [Measure.restrict_univ] using hm) (subset_univ _)
    (m.toHomeomorph.isOpenMap _ hU).measurableSet

end Bolza.PaperSkeleton.BersDraft.PieceAreaNative
