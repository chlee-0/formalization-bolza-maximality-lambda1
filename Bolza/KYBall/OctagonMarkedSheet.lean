/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.OctagonMarkedInterior
import Bolza.NativeChamberFirstSheet

/-! A sign anchor selects the marked chamber. Its lift lies in one of the
two literal first-copy charts over the entire connected interior. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.OctagonMarkedSheet

open Set Topology GluedCurve
open scoped UpperHalfPlane
open R2EOctagonBelyiSide.Action (pOct)
open R2EOctagonBelyiSide.Points (center midpoint)
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2FMetricTransport.Base (BiholomorphicComparison)
open WPNativeBolzaEvaluation (Geometry)
open OctagonMarkedInterior (point point_continuous interior_off_walls)
open OctagonTriangleInteriors (reflectedRegion reflectedRegion_preconnected)
open NativeChamberFirstSheet (firstInclusion firstInclusion_openEmbedding piF preimage_chamber)
open ThinPartPromotedSheets (charts charts_coverage charts_disjoint)

local notation "coord" => SphereGeneratorAction.coordinates
local notation "S" => ThinPartCoordinateChambers.sourceChamber coord
local notation "T" => ThinPartRealModel.coordinates '' ThinPartChamberTopology.domain

variable (G : Geometry) {N : Normalization} (F : BiholomorphicComparison (octagonQuotient N))

private theorem mapsTo_positive_of_one {X : Type*} [TopologicalSpace X] {U : Set X}
    (hU : IsPreconnected U) {f : X → ℝ} (hf : Continuous f)
    (hzero : ∀ x ∈ U, f x ≠ 0) {a : X} (ha : a ∈ U) (hfa : 0 < f a) :
    ∀ x ∈ U, 0 < f x := by
  have hcover : U ⊆ {x | f x < 0} ∪ {x | 0 < f x} := fun x hx =>
    lt_or_gt_of_ne (hzero x hx)
  have hdisj : Disjoint {x | f x < 0} {x | 0 < f x} :=
    Set.disjoint_left.mpr fun x hneg hpos => by
      exact (lt_asymm (show f x < 0 from hneg)) (show 0 < f x from hpos)
  rcases hU.subset_or_subset (isOpen_lt hf continuous_const) (isOpen_lt continuous_const hf)
    hdisj hcover with hneg | hpos
  · exact ((lt_asymm (show f a < 0 from hneg ha)) hfa).elim
  · exact hpos

/-- The one signed interior point fixes all three inequalities throughout
the reflected arithmetic interior. -/
theorem mapsTo_marked_chamber
    (hc : BranchProjection.branch (F.homeomorph (pOct center)) = ((0 : ℂ) : OnePoint ℂ))
    (hm : BranchProjection.branch (F.homeomorph (pOct midpoint)) = ((1 : ℂ) : OnePoint ℂ))
    {a : ℍ} (ha : a ∈ reflectedRegion)
    (hmark : point G F a ∈ S) : MapsTo (point G F) reflectedRegion S := by
  let v (j : Fin 3) (z : ℍ) := coord (point G F z) j
  have hcont (j : Fin 3) : Continuous (v j) :=
    (VectorTrial.coordinate_continuous j).comp (point_continuous G F)
  have hwall (z : ℍ) (hz : z ∈ reflectedRegion) :
      v 2 z ≠ 0 ∧ v 1 z ≠ v 2 z ∧ v 0 z ≠ v 1 z := interior_off_walls G F hc hm hz
  have hmark' : 0 < v 2 a ∧ v 2 a < v 1 a ∧ v 1 a < v 0 a :=
    (ThinPartCoordinateChambers.chamber_iff _).mp hmark
  have hy := mapsTo_positive_of_one reflectedRegion_preconnected (hcont 2) (fun z hz => (hwall z hz).1) ha hmark'.1
  have hxy := mapsTo_positive_of_one reflectedRegion_preconnected ((hcont 1).sub (hcont 2))
    (fun z hz => sub_ne_zero.mpr (hwall z hz).2.1) ha (sub_pos.mpr hmark'.2.1)
  have hzx := mapsTo_positive_of_one reflectedRegion_preconnected ((hcont 0).sub (hcont 1))
    (fun z hz => sub_ne_zero.mpr (hwall z hz).2.2) ha (sub_pos.mpr hmark'.2.2)
  intro z hz
  exact (ThinPartCoordinateChambers.chamber_iff _).mpr
    ⟨hy z hz, sub_pos.mp (hxy z hz), sub_pos.mp (hzx z hz)⟩

/-- Connectedness chooses a single literal sheet over the native chamber
for the whole developed interior. -/
theorem mapsTo_one_sheet
    (hmap : MapsTo (point G F) reflectedRegion S) :
    ∃ j : Fin 2, MapsTo (point G F) reflectedRegion
      (charts firstInclusion firstInclusion_openEmbedding j).source := by
  let C := charts firstInclusion firstInclusion_openEmbedding
  have hcover : point G F '' reflectedRegion ⊆ (C 0).source ∪ (C 1).source := by
    rintro _ ⟨z, hz, rfl⟩
    have hch : piF (point G F z) ∈ T := by
      have ht : point G F z ∈ piF ⁻¹' T := by
        rw [preimage_chamber]
        exact hmap hz
      exact ht
    obtain ⟨j, hj⟩ := charts_coverage firstInclusion firstInclusion_openEmbedding piF
      NativeChamberFirstSheet.piF_sheet NativeChamberFirstSheet.piF_range _ hch
    fin_cases j
    · exact Or.inl hj
    · exact Or.inr hj
  have hdisj : Disjoint (C 0).source (C 1).source :=
    charts_disjoint firstInclusion firstInclusion_openEmbedding (by decide)
  rcases (reflectedRegion_preconnected.image _ (point_continuous G F).continuousOn).subset_or_subset
    (C 0).open_source (C 1).open_source hdisj hcover with h₀ | h₁
  · exact ⟨0, fun _ hz => h₀ (mem_image_of_mem _ hz)⟩
  · exact ⟨1, fun _ hz => h₁ (mem_image_of_mem _ hz)⟩

/-- A first-sheet anchor specifies the index on the entire interior. -/
theorem mapsTo_first_sheet
    (hmap : MapsTo (point G F) reflectedRegion S) {a : ℍ} (ha : a ∈ reflectedRegion)
    (hfirst : point G F a ∈ (charts firstInclusion firstInclusion_openEmbedding 0).source) :
    MapsTo (point G F) reflectedRegion
      (charts firstInclusion firstInclusion_openEmbedding 0).source := by
  obtain ⟨j, hj⟩ := mapsTo_one_sheet G F hmap
  fin_cases j
  · exact hj
  · exact (Set.disjoint_left.mp
      (charts_disjoint firstInclusion firstInclusion_openEmbedding
        (show (0 : Fin 2) ≠ 1 by decide)) hfirst (hj ha)).elim

end Bolza.KYBall.OctagonMarkedSheet

#print axioms Bolza.KYBall.OctagonMarkedSheet.mapsTo_marked_chamber
#print axioms Bolza.KYBall.OctagonMarkedSheet.mapsTo_one_sheet
#print axioms Bolza.KYBall.OctagonMarkedSheet.mapsTo_first_sheet
