/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

import all Bolza.ThinBalancedCut.SurfaceArea
public import Bolza.ThinBalancedCut.SurfaceArea

public section
set_option autoImplicit false

namespace Bolza.ThinBalancedCut.SurfaceArea.NullTrace

open MeasureTheory Set
open PaperSkeleton.Model (Surface)
open ThinPartAmbientCharts (branch)
open ThinPartFermi (Plane)
open scoped MatrixGroups UpperHalfPlane

/-- A countable cover of the half-plane by injective projection branches. -/
theorem countable_branches (X : Surface) :
    ∃ z : ℕ → ℍ, (⋃ n, (branch X.group X.disjoint (z n)).target) = univ :=
  Bolza.ThinBalancedCut.SurfaceArea.countable_branches X

private theorem zero_radius_area_null (ell : ℝ) :
    ThinPartFermiVolume.area ell ({0} ×ˢ (univ : Set ℝ)) = 0 := by
  have h : (MeasureTheory.volume : Measure Plane) ({0} ×ˢ (univ : Set ℝ)) = 0 := by
    change ((MeasureTheory.volume : Measure ℝ).prod (MeasureTheory.volume : Measure ℝ))
      ({0} ×ˢ (univ : Set ℝ)) = 0
    rw [Measure.prod_prod]
    simp
  unfold ThinPartFermiVolume.area
  exact (withDensity_absolutelyContinuous (MeasureTheory.volume : Measure Plane) _) h

private theorem normal_patch_null (X : Surface) (ell : ℝ) (m : SL(2, ℝ)) (hell : 0 < ell)
    (z : ℍ) (A : Set Plane) (hA : MeasurableSet A)
    (hsub : normalLift ell m '' A ⊆ (branch X.group X.disjoint z).target)
    (hnull : ThinPartFermiVolume.area ell A = 0) :
    PaperSkeleton.Model.volume X (normalMap X ell m '' A) = 0 := by
  have hmap := normal_patch_map X ell m hell z A hA hsub
  rw [Measure.restrict_eq_zero.mpr hnull, Measure.map_zero] at hmap
  exact Measure.restrict_eq_zero.mp hmap.symm

/-- The projection of a Fermi chart's zero-radius line has zero native surface area. -/
theorem normalMap_zero_radius_null (X : Surface) (ell : ℝ) (m : SL(2, ℝ)) (hell : 0 < ell) :
    PaperSkeleton.Model.volume X (normalMap X ell m '' ({0} ×ˢ (univ : Set ℝ))) = 0 := by
  obtain ⟨z, hz⟩ := countable_branches X
  let A (n : ℕ) : Set Plane :=
    ({0} ×ˢ (univ : Set ℝ)) ∩ normalLift ell m ⁻¹' (branch X.group X.disjoint (z n)).target
  have hzero : MeasurableSet (({0} : Set ℝ) ×ˢ (univ : Set ℝ)) :=
    (measurableSet_singleton 0).prod MeasurableSet.univ
  have hlift := (normalLift_preserving ell m hell).measurable
  have hnull (n : ℕ) : PaperSkeleton.Model.volume X (normalMap X ell m '' A n) = 0 := by
    refine normal_patch_null X ell m hell (z n) (A n)
      (hzero.inter (hlift (branch X.group X.disjoint (z n)).open_target.measurableSet))
      ?_ (measure_mono_null inter_subset_left (zero_radius_area_null ell))
    rintro _ ⟨p, hp, rfl⟩
    exact hp.2
  apply measure_mono_null _ (measure_iUnion_null hnull)
  rintro _ ⟨p, hp, rfl⟩
  have hcover : normalLift ell m p ∈ ⋃ n, (branch X.group X.disjoint (z n)).target := by
    rw [hz]
    exact mem_univ _
  obtain ⟨n, hn⟩ := mem_iUnion.mp hcover
  exact mem_iUnion.mpr ⟨n, p, ⟨hp, hn⟩, rfl⟩

end Bolza.ThinBalancedCut.SurfaceArea.NullTrace
