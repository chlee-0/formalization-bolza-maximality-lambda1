/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.OrbitSurface.QuotientIdentification
public import Bolza.ThinPartConjugatedGeometry
public import Bolza.ThinPartIsometryAnalytic

@[expose] public section
noncomputable section

namespace Bolza.ThetaFamily.OrbitSurface.PatchVolume

open scoped UpperHalfPlane
open MeasureTheory Set Topology
open ThetaFamily.MobiusAtlas
open ThetaFamily.Developing.DevelopedCover
open ThetaFamily.OrbitSurface.QuotientIdentification
open ThinPartEmbeddedCollar
open ThinPartAmbientCharts (branch)
open ThinPartAmbientVolume (metricVolume)
open ThinPartIsometryAnalytic (groups_analytic)

universe u v
variable {X : Type u} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
variable {A : MobiusAtlas.{u, v} X}

/-- The pushforward of the native quotient volume on an injective developed
patch is the pushforward of upper-half-plane volume on its native domain. -/
theorem developed_patch_volume (D : DevelopedCover X A) (z : ℍ) {U : Set ℍ}
    (ho : IsOpen U) (hsub : U ⊆ (branch D.G D.localDisjoint z).target) :
    Measure.map D.pr ((volume : Measure ℍ).restrict U) =
      (Measure.map (orbitHomeomorph D) (metricVolume D.G D.localDisjoint)).restrict
        (D.pr '' U) := by
  let q := ambientProjection D.G
  let e := orbitHomeomorph D
  have hEq : e ∘ q = D.pr := funext (orbitHomeomorph_projection D)
  have hV : IsOpen (D.pr '' U) := D.covering.isOpenMap _ ho
  have hpre : e ⁻¹' (D.pr '' U) = q '' U := by
    rw [← hEq, image_comp]
    exact preimage_image_eq _ e.injective
  have hm := ThinPartConjugatedGeometry.projection_open_measurePreserving
    D.G D.localDisjoint (groups_analytic D.G) z U ho hsub
  calc
    _ = Measure.map e (Measure.map q ((volume : Measure ℍ).restrict U)) := by
      rw [Measure.map_map e.continuous.measurable (ambientProjection_continuous D.G).measurable,
        hEq]
    _ = _ := by
      rw [hm.map_eq, Measure.restrict_map e.continuous.measurable hV.measurableSet, hpre]

end Bolza.ThetaFamily.OrbitSurface.PatchVolume
