/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.NativeKleinPatch

/-! Open test patches with a closed rectangle inside the native Klein chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.NativeKleinTestRectangle

open GluedCurve Set
open scoped UpperHalfPlane
open ThinPartFermi (Plane)
open WPNativeBolzaEvaluation (Geometry)
open NativeKleinPatch (chart inverse_eq coordinates_mem_disk upperPoint_coordinates)
open KleinOctagonMirrors (coordinates)

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

theorem center_mem_target (G : Geometry) (I : ℍ ≃ᵢ ℍ) (z : ℍ) :
    coordinates z ∈ (chart G I z).target := by
  change (coordinates z ∈ NativeKleinPatch.disk ∧ coordinates z ∈ Set.univ) ∧
    I (NativeKleinMetric.upperPoint (coordinates z)) ∈ (G.localDiffeo (I z)).localInverse.target
  rw [upperPoint_coordinates]
  exact ⟨⟨coordinates_mem_disk z, mem_univ _⟩, (G.localDiffeo (I z)).localInverse_mem_target⟩

theorem inverse_center (G : Geometry) (I : ℍ ≃ᵢ ℍ) (z : ℍ) :
    (chart G I z).symm (coordinates z) = G.projection (I z) := by
  rw [inverse_eq G I z (center_mem_target G I z)]
  change G.projection (I (NativeKleinMetric.upperPoint (coordinates z))) = _
  rw [upperPoint_coordinates]

/-- A local shape lying in the chart target gives an open native test patch at
its center. This applies to both ordinary and affinely aligned rectangles. -/
theorem open_test_image (G : Geometry) (I : ℍ ≃ᵢ ℍ) (z : ℍ)
    {U : Set Plane} (hU : IsOpen U) (hsub : U ⊆ (chart G I z).target)
    (hz : coordinates z ∈ U) :
    IsOpen ((chart G I z).symm '' U) ∧ G.projection (I z) ∈ (chart G I z).symm '' U :=
  ⟨(chart G I z).symm.isOpen_image_of_subset_source hU hsub,
    ⟨coordinates z, hz, inverse_center G I z⟩⟩

/-- A closed rectangle centered at the chart coordinate fits in any prescribed
open coordinate neighborhood of the lift. -/
theorem exists_test_rectangle (G : Geometry) (I : ℍ ≃ᵢ ℍ) (z : ℍ)
    {U : Set Plane} (hU : IsOpen U) (hz : coordinates z ∈ U) :
    let p := coordinates z
    let C := chart G I z
    ∃ r : ℝ, 0 < r ∧
      Icc ((p.1-r,p.2-r) : Plane) (p.1+r,p.2+r) ⊆ C.target ∩ U ∧
      IsOpen (C.symm '' (Ioo (p.1-r) (p.1+r) ×ˢ Ioo (p.2-r) (p.2+r))) ∧
      G.projection (I z) ∈ C.symm '' (Ioo (p.1-r) (p.1+r) ×ˢ Ioo (p.2-r) (p.2+r)) := by
  intro p C
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    ((C.open_target.inter hU).mem_nhds ⟨center_mem_target G I z, hz⟩)
  let r := δ / 2
  have hr : 0 < r := half_pos hδ
  have hsub : Icc ((p.1-r,p.2-r) : Plane) (p.1+r,p.2+r) ⊆ C.target ∩ U := by
    intro q hq
    apply hball
    rw [Metric.mem_ball, Prod.dist_eq]
    change max (dist q.1 p.1) (dist q.2 p.2) < δ
    simp only [Real.dist_eq, max_lt_iff]
    have h₁ : |q.1 - p.1| ≤ r :=
      abs_le.mpr ⟨by linarith only [hq.1.1], by linarith only [hq.2.1]⟩
    have h₂ : |q.2 - p.2| ≤ r :=
      abs_le.mpr ⟨by linarith only [hq.1.2], by linarith only [hq.2.2]⟩
    have hlt : r < δ := half_lt_self hδ
    exact ⟨h₁.trans_lt hlt, h₂.trans_lt hlt⟩
  refine ⟨r, hr, hsub, open_test_image G I z (isOpen_Ioo.prod isOpen_Ioo) ?_ ?_⟩
  · intro q hq
    exact (hsub ⟨⟨hq.1.1.le, hq.2.1.le⟩, ⟨hq.1.2.le, hq.2.2.le⟩⟩).1
  · change p ∈ Ioo (p.1-r) (p.1+r) ×ˢ Ioo (p.2-r) (p.2+r)
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

end Bolza.KYBall.NativeKleinTestRectangle

#print axioms Bolza.KYBall.NativeKleinTestRectangle.center_mem_target
#print axioms Bolza.KYBall.NativeKleinTestRectangle.inverse_center
#print axioms Bolza.KYBall.NativeKleinTestRectangle.exists_test_rectangle
