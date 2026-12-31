/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshExistIndexedSignedCover
public import Bolza.PaperSkeleton.BersDraft.CutMeshExistIndexedBankGerm
public import Bolza.PaperSkeleton.BersDraft.CutMeshExistIndexedAffineBank

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshExistIndexedBankStar

open Set Filter Topology Metric Model Geodesics
open CutTopologyCellRegions CutMeshEqualityPantsNativeRefinement
open CutMeshExistIndexedSignedLift CutMeshExistIndexedDevelopedGraph
open CutMeshExistIndexedSignedCover CutMeshExistIndexedBankGerm
open CutMeshExistIndexedAffineBank CutMeshExistNativeStarRegion
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutMarkedClipping TorusTwoHoledCutClippedRefinement
open TorusTwoHoledCutClosedPolygon TorusTwoHoledCutCompressionFormula
open ThinPartJunctionStars
open scoped UpperHalfPlane

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {o : ℍ} {A : Collars c}
variable {F : Compression A} {P : MarkedClipping c o} {d : ℕ}

/-- The finite signed native star contains exactly the developed closed
leaves incident to the specified point of the compact cut. -/
def indexedBankStar (G : ∀ R : regions P.axes o, ClosedPolygon F P R)
    (b : Fin n × Bool) (z : indexedSignedDomain A b) : Set (RefinedFace P d × X.group) :=
  {p | (z.val, indexedSignedChart A b z) ∈ indexedGraph G p.1 p.2}

theorem indexedBankStar_finite (G : ∀ R : regions P.axes o, ClosedPolygon F P R)
    (b : Fin n × Bool) (z : indexedSignedDomain A b) : (indexedBankStar G b z (d := d)).Finite := by
  letI finiteLeaves := refinedFace_finite P d
  refine ((Set.finite_univ : (univ : Set (RefinedFace P d)).Finite).prod
    (star_finite X.group X.disjoint o z.val)).subset ?_
  intro p hp
  obtain ⟨w, hw⟩ := hp
  exact ⟨mem_univ _, w.val, indexedLeaf_in_cell P p.1 w.property, congrArg Prod.fst hw⟩

/-- Near a lifted signed cuff point the finite star of the actual closed
leaf maps fills precisely that weak signed bank. -/
theorem exists_indexedBankStar_cover (G : ∀ R : regions P.axes o, ClosedPolygon F P R)
    (b : Fin n × Bool) (z : indexedSignedDomain A b)
    (hz : X.projection z.val ∈ range (c b.1).path) :
    ∃ r > 0, ∀ u ∈ ball z.val r,
      (∃ p : indexedBankStar G b z (d := d), u ∈ (p.val.2 : ℍ ≃ᵢ ℍ) '' p.val.1.2.val.region) ↔
        u ∈ indexedSignedDomain A b := by
  let I := indexedBankStar G b z (d := d)
  letI starsFinite : Finite I := (indexedBankStar_finite G b z (d := d)).to_subtype
  have hnear : ∀ᶠ u in 𝓝 z.val, ∀ p : I, u ∈ (p.val.2 : ℍ ≃ᵢ ℍ) '' p.val.1.2.val.region →
      u ∈ indexedSignedDomain A b :=
    Filter.eventually_all.mpr fun p => indexedGraph_signed_germ G p.val.1 p.val.2 b z hz p.property
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnear
  obtain ⟨δ, hδ, hcover⟩ := exists_indexedSigned_developed_cover P d G b z
  refine ⟨min r δ, lt_min hr hδ, fun u hu => ?_⟩
  constructor
  · rintro ⟨p, hp⟩
    exact hball (ball_subset_ball (min_le_left r δ) hu) p hp
  · intro h
    obtain ⟨q, g, hcenter, hlocal⟩ := hcover ⟨u, h⟩ (ball_subset_ball (min_le_right r δ) hu)
    obtain ⟨w, hw⟩ := hlocal
    exact ⟨⟨(q, g), hcenter⟩, w.val, w.property, congrArg Prod.fst hw⟩

/-- The indexed signed star gives exactly the local affine half-plane
of the native angle theorem. The finite occurrence type still uses the
literal closed leaf graphs, prior to reading the mesh's corner labels. -/
theorem exists_indexedBankStar_halfPlane_cover (G : ∀ R : regions P.axes o, ClosedPolygon F P R)
    (b : Fin n × Bool) (z : indexedSignedDomain A b)
    (hz : X.projection z.val ∈ range (c b.1).path) :
    ∃ (θ : Real.Angle) (r : ℝ), 0 < r ∧ ∀ u ∈ ball z.val r,
      (∃ p : indexedBankStar G b z (d := d), u ∈ (p.val.2 : ℍ ≃ᵢ ℍ) '' p.val.1.2.val.region) ↔
        u ∈ starRegion z.val (some θ) := by
  obtain ⟨r₀, h₀, hcover⟩ := exists_indexedBankStar_cover G b z (d := d) hz
  obtain ⟨θ, r₁, h₁, hreg⟩ := indexedSignedDomain_eq_starRegion_near A b z hz
  refine ⟨θ, min r₀ r₁, lt_min h₀ h₁, fun u hu => ?_⟩
  exact (hcover u (ball_subset_ball (min_le_left _ _) hu)).trans
    (hreg u (ball_subset_ball (min_le_right _ _) hu))

end Bolza.PaperSkeleton.BersDraft.CutMeshExistIndexedBankStar
