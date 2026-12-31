/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.OctagonMarkedSheet
import Bolza.KYBall.OctagonReflectedClosure
import Bolza.KYBall.OctagonInnerHalfTurn
import Bolza.SpectralTrace.BolzaTriangleGeometryHyperelliptic

/-! A choice of the central deck translate gives the whole first affine
sheet, once the marked sphere chamber has been selected. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.OctagonFirstSheetImage

open Set Topology GluedCurve
open scoped UpperHalfPlane
open R2EOctagonBelyiSide.Action (octagonGroup pOct)
open R2EOctagonBelyiSide.Points (midpoint)
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2FMetricTransport.Base (BiholomorphicComparison)
open WPNativeBolzaEvaluation (Geometry)
open OctagonMarkedInterior (point point_continuous coordinates_injOn_reflected)
open OctagonMarkedDeveloping (comparisonIsometry projection_comparisonIsometry)
open OctagonTriangleInteriors (reflectedRegion)
open OctagonReflectedClosure (reflectedRegion_open closure_compact wall_of_mem_closure)
open NativeChamberFirstSheet (firstInclusion firstInclusion_openEmbedding piF preimage_chamber)
open ThinPartPromotedSheets (charts charts_projection charts_swap charts_target)

local notation "rotation" => R2EOctagonBelyiSide.Action.rotation
local notation "center" => R2EOctagonBelyiSide.Points.center
local notation "coord" => SphereGeneratorAction.coordinates
local notation "S" => ThinPartCoordinateChambers.sourceChamber coord
local notation "T" => ThinPartRealModel.coordinates '' ThinPartChamberTopology.domain
local notation "C" => charts firstInclusion firstInclusion_openEmbedding
local notation "branch" => BranchProjection.branch
local notation "H" => GlobalReciprocal.hyperelliptic

variable (G : Geometry) {N : Normalization} (F : BiholomorphicComparison (octagonQuotient N))

private theorem point_open : IsOpenMap (point G F) := by
  have h : point G F = F.homeomorph ∘ pOct :=
    funext (projection_comparisonIsometry G F)
  rw [h]
  exact F.homeomorph.isOpenMap.comp (ThinPartEmbeddedCollar.ambientProjection_open octagonGroup)

theorem point_rotation (z : ℍ) : point G F ((rotation ^ 4) z) = H (point G F z) := by
  change G.projection (comparisonIsometry G F ((rotation ^ 4) z)) =
    H (G.projection (comparisonIsometry G F z))
  simp only [projection_comparisonIsometry]
  exact SpectralTrace.BolzaTriangleGeometryHyperelliptic.fourth_rotation_projects
    N F.homeomorph F.beta_comp z

private theorem coord_hyperelliptic (p : Space) : coord (H p) = coord p := by
  have hb : branch p = branch (H p) :=
    (SpectralTrace.BolzaTriangleGeometryInvariantDegree.branch_eq_iff_orbit p (H p)).2 (Or.inr rfl)
  rw [← SpectralTrace.NativeOctahedralRowsCoordinates.sphereCoords_branch,
    ← SpectralTrace.NativeOctahedralRowsCoordinates.sphereCoords_branch, ← hb]

/-- The developed point is ordinary on the inner sector once the centre
is excluded. -/
theorem point_ne_hyperelliptic {z : ℍ}
    (hz : z ∈ R2EOctagonBelyiSide.TriangleSector.doubledSector)
    (hcap : R2EOctagonBelyiSide.CompactBisectors.modulusSq z <
      R2AOctagonGenerators.MatrixBase.u ^ 2) (hcenter : z ≠ center) :
    H (point G F z) ≠ point G F z := by
  intro h
  rw [← point_rotation] at h
  change G.projection (comparisonIsometry G F ((rotation ^ 4) z)) =
    G.projection (comparisonIsometry G F z) at h
  simp only [projection_comparisonIsometry] at h
  exact OctagonInnerHalfTurn.central_translate_ne hz hcap hcenter (F.homeomorph.injective h)

private theorem second_to_first {p : Space} (hp : p ∈ (C 1).source) : H p ∈ (C 0).source := by
  let w := C 1 p
  have hw : w ∈ T := by
    rw [← charts_target firstInclusion firstInclusion_openEmbedding 1]
    exact (C 1).map_source hp
  have hs := charts_swap firstInclusion firstInclusion_openEmbedding H
    NativeChamberFirstSheet.first_flip w hw
  have he : H ((C 0).symm w) = p := hs.trans ((C 1).left_inv hp)
  rw [← he, HyperellipticQuotient.involution]
  apply (C 0).map_target
  rwa [charts_target firstInclusion firstInclusion_openEmbedding 0]

private theorem first_subset_marked : (C 0).source ⊆ S := by
  intro p hp
  have ht : C 0 p ∈ T := by
    rw [← charts_target firstInclusion firstInclusion_openEmbedding 0]
    exact (C 0).map_source hp
  rw [← preimage_chamber]
  change piF p ∈ T
  rw [charts_projection firstInclusion firstInclusion_openEmbedding piF
    NativeChamberFirstSheet.piF_sheet 0 p hp]
  exact ht

private theorem first_preconnected : IsPreconnected (C 0).source := by
  have hT : IsPreconnected T :=
    ThinPartChamberTopology.domain_convex.isPreconnected.image _
      ThinPartRealModel.coordinates.continuous.continuousOn
  have ht : IsPreconnected (C 0).target := by
    rwa [charts_target firstInclusion firstInclusion_openEmbedding 0]
  have he : (C 0).symm '' (C 0).target = (C 0).source := by
    ext p
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact (C 0).map_target hw
    · intro hp
      exact ⟨C 0 p, (C 0).map_source hp, (C 0).left_inv hp⟩
  rw [← he]
  exact ht.image _ (C 0).continuousOn_symm

private theorem boundary_excluded
    (hc : branch (F.homeomorph (pOct center)) = ((0 : ℂ) : OnePoint ℂ))
    (hm : branch (F.homeomorph (pOct midpoint)) = ((1 : ℂ) : OnePoint ℂ))
    {z : ℍ} (hz : z ∈ closure reflectedRegion) (ho : z ∉ reflectedRegion) :
    point G F z ∉ S := by
  intro hp
  have h := (ThinPartCoordinateChambers.chamber_iff (coord (point G F z))).mp hp
  rcases wall_of_mem_closure hz ho with hy | hxy | hzx
  · exact h.1.ne' (OctagonMarkedMirrorFaces.y_zero G F hm hy)
  · exact h.2.1.ne' (OctagonMarkedMirrorFaces.x_eq_y G F hm hxy)
  · exact h.2.2.ne' (OctagonMarkedMirrorFaces.z_eq_x G F hc hm hzx)

/-- On the same cover, either the identity or the fourth centre rotation
lands in chart zero over the entire reflected interior. -/
theorem exists_lift_to_first
    (hmap : MapsTo (point G F) reflectedRegion S) :
    ∃ e : ℍ ≃ᵢ ℍ, (e = 1 ∨ e = rotation ^ 4) ∧
      (∀ z, coord (point G F (e z)) = coord (point G F z)) ∧
      MapsTo (point G F ∘ e) reflectedRegion (C 0).source := by
  obtain ⟨j, hj⟩ := OctagonMarkedSheet.mapsTo_one_sheet G F hmap
  fin_cases j
  · exact ⟨1, Or.inl rfl, fun _ => rfl, hj⟩
  · refine ⟨rotation ^ 4, Or.inr rfl, ?_, ?_⟩
    · intro z
      rw [point_rotation, coord_hyperelliptic]
    · intro z hz
      change point G F ((rotation ^ 4) z) ∈ _
      rw [point_rotation]
      exact second_to_first (hj hz)

/-- The selected development fills the first sheet. Compactness rules out
a missing interior limit, since the arithmetic boundary maps to the
marked walls. -/
theorem exists_first_sheet_bijOn
    (hc : branch (F.homeomorph (pOct center)) = ((0 : ℂ) : OnePoint ℂ))
    (hm : branch (F.homeomorph (pOct midpoint)) = ((1 : ℂ) : OnePoint ℂ))
    {a : ℍ} (ha : a ∈ reflectedRegion) (hmark : point G F a ∈ S) :
    ∃ e : ℍ ≃ᵢ ℍ, (e = 1 ∨ e = rotation ^ 4) ∧
      (∀ z, coord (point G F (e z)) = coord (point G F z)) ∧
      BijOn (point G F ∘ e) reflectedRegion (C 0).source := by
  letI : T2Space Space := CurveAtlas.topology_model.2.1
  obtain ⟨e, he, hcoord, hmap⟩ :=
    exists_lift_to_first G F (OctagonMarkedSheet.mapsTo_marked_chamber G F hc hm ha hmark)
  let f := point G F ∘ e
  let I := f '' reflectedRegion
  let K := f '' closure reflectedRegion
  have hK : IsClosed K :=
    (closure_compact.image ((point_continuous G F).comp e.continuous)).isClosed
  have hI : IsOpen I :=
    ((point_open G F).comp e.toHomeomorph.isOpenMap) _ reflectedRegion_open
  have hIK : I ⊆ K := image_mono subset_closure
  have heq : I = K ∩ (C 0).source := by
    apply subset_antisymm
    · exact subset_inter hIK (image_subset_iff.mpr hmap)
    · rintro _ ⟨⟨z, hz, rfl⟩, hp⟩
      have hch := (ThinPartCoordinateChambers.chamber_iff (coord (f z))).mp (first_subset_marked hp)
      change 0 < coord (point G F (e z)) 2 ∧
        coord (point G F (e z)) 2 < coord (point G F (e z)) 1 ∧
        coord (point G F (e z)) 1 < coord (point G F (e z)) 0 at hch
      rw [hcoord] at hch
      have hp' : point G F z ∈ S := (ThinPartCoordinateChambers.chamber_iff _).mpr hch
      have ho : z ∈ reflectedRegion := by
        by_contra hn
        exact boundary_excluded G F hc hm hz hn hp'
      exact mem_image_of_mem f ho
  have hcover : (C 0).source ⊆ I ∪ Kᶜ := by
    intro p hp
    by_cases hk : p ∈ K
    · left
      rw [heq]
      exact ⟨hk, hp⟩
    · exact Or.inr hk
  have hd : Disjoint I Kᶜ := Set.disjoint_left.mpr fun _ hi hk => hk (hIK hi)
  refine ⟨e, he, hcoord, hmap, ?_, ?_⟩
  · intro z hz w hw hzw
    apply coordinates_injOn_reflected G F hz hw
    change coord (point G F z) = coord (point G F w)
    rw [← hcoord z, ← hcoord w]
    exact congrArg coord hzw
  · have hva : f a ∈ I := mem_image_of_mem _ ha
    rcases first_preconnected.subset_or_subset hI hK.isOpen_compl hd hcover with h | h
    · exact h
    · exact ((h (hmap ha)) (hIK hva)).elim

/-- The bijective restriction is a homeomorphism onto the literal
first-sheet source. Its forward map is the original development
precomposed by the selected isometry. -/
def firstSheetHomeomorph (e : ℍ ≃ᵢ ℍ)
    (he : BijOn (point G F ∘ e) reflectedRegion (C 0).source) :
    reflectedRegion ≃ₜ (C 0).source :=
  (Set.BijOn.equiv (point G F ∘ e) he).toHomeomorphOfContinuousOpen
    (((point_continuous G F).comp e.continuous).continuousOn.mapsToRestrict he.mapsTo)
    ((((point_open G F).comp e.toHomeomorph.isOpenMap).comp
      reflectedRegion_open.isOpenMap_subtypeVal).subtype_mk fun z => he.mapsTo z.property)

theorem firstSheetHomeomorph_apply (e : ℍ ≃ᵢ ℍ)
    (he : BijOn (point G F ∘ e) reflectedRegion (C 0).source) (z : reflectedRegion) :
    (firstSheetHomeomorph G F e he z : Space) = point G F (e z) := rfl

end Bolza.KYBall.OctagonFirstSheetImage

#print axioms Bolza.KYBall.OctagonFirstSheetImage.point_ne_hyperelliptic
#print axioms Bolza.KYBall.OctagonFirstSheetImage.exists_lift_to_first
#print axioms Bolza.KYBall.OctagonFirstSheetImage.exists_first_sheet_bijOn

#print axioms Bolza.KYBall.OctagonFirstSheetImage.firstSheetHomeomorph_apply
