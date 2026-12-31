/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.OctagonMarkedInterior
import Bolza.KYBall.OctagonReflectedClosure
import Bolza.NativeChamberLabels
import Batteries.Tactic.OpenPrivate
import Mathlib.Topology.LocallyFinite
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.Convex.Sides

/-!
The arithmetic triangle group acts on the marked coordinates by literal signed
permutations. Its fundamental double gives two locally finite families of
isometric images of the closed reflected triangle.
-/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.NativeMarkedTrialTessellation

open Set Topology
open scoped UpperHalfPlane MatrixGroups Pointwise
open TauCeti.UpperHalfPlane
open WPNativeBolzaEvaluation (Geometry)
open R2EOctagonBelyiSide.Action (pOct)
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2EOctagonBelyiSide.Points (center midpoint)
open R2EOctagonBelyiSide.SectorReflection (mirror mirror_mirror)
open R2FMetricTransport.Base (BiholomorphicComparison)
open ThinPartCoordinateChambers (Label V motion motion_apply sign)
open NativeChamberLabels (LQ LR motion_LQ motion_LR mul motion_mul perm)
open SpectralTrace.BolzaTriangleGeometry
  (nativeProjective nativeProjective_apply triangleGroup_map_eq orientedFundamentalPolygon)
open SpectralTrace.BolzaTriangleGeometryBase (edgeMotion)
open SpectralTrace.BolzaTriangleGeometryMirrors (polygon)
open SpectralTrace.BolzaTriangleGeometryNormalizer (orientedGroup)
open SpectralTrace.BolzaTriangleGeometrySignature
  (double_tessellation double_covers orientedFundamentalPolygon_eq_union)
open OctagonTriangleInteriors (reflectedRegion)

open private sideReflection_apply from Bolza.KYBall.OctagonTriangleInteriors
open private mirror_eq from Bolza.KYBall.OctagonReflectedClosure

local notation "branch" => BranchProjection.branch
local notation "sideReflection" => geodesicReflection (polygon.sideGeodesic 0)
local notation "nativeRotation" => R2EOctagonBelyiSide.Action.rotation

/-- The literal inverse of an existing signed permutation label. -/
def inverseLabel (l : Label) : Label := (l.1.symm, fun i => l.2 (l.1.symm i))

private theorem motion_inverseLabel (l : Label) (v : V) :
    motion (inverseLabel l) v = (motion l).symm v := rfl

section Marking

variable (G : Geometry) {N : Normalization} (F : BiholomorphicComparison (octagonQuotient N))

def coordinates (z : ℍ) : V :=
  SphereGeneratorAction.coordinates (OctagonMarkedInterior.point G F z)

local notation "c" => coordinates G F

private theorem coordinates_inverse (e : ℍ ≃ᵢ ℍ) (l : Label)
    (h : ∀ z, c (e z) = motion l (c z)) (z : ℍ) :
    c (e⁻¹ z) = motion (inverseLabel l) (c z) := by
  rw [motion_inverseLabel]
  apply (motion l).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, ← h, IsometryEquiv.apply_inv_self]

theorem coordinates_rotation (z : ℍ) : c (nativeRotation z) = motion LQ (c z) := by
  have h := OctagonQuarterMarking.rotation_projects F z
  change F.homeomorph (pOct (nativeRotation z)) =
    GlobalQuarter.homeomorph (F.homeomorph (pOct z)) at h
  rw [motion_LQ]
  simp only [coordinates, OctagonMarkedInterior.point,
    OctagonMarkedDeveloping.projection_comparisonIsometry, h]
  exact GlobalQuarter.coordinate_law _

theorem coordinates_axis
    (hm : branch (F.homeomorph (pOct midpoint)) = ((1 : ℂ) : OnePoint ℂ)) (z : ℍ) :
    c (imaginaryAxisReflection z) = motion LR (c z) := by
  rw [← mirror_eq, motion_LR]
  exact OctagonMarkedMirrorFaces.coordinates_axis G F hm z

theorem coordinates_edgeMotion
    (hc : branch (F.homeomorph (pOct center)) = ((0 : ℂ) : OnePoint ℂ))
    (hm : branch (F.homeomorph (pOct midpoint)) = ((1 : ℂ) : OnePoint ℂ)) (z : ℍ) :
    c (edgeMotion z) = motion (mul (perm (Equiv.swap (0 : Fin 3) 1)) LR) (c z) := by
  have hAxis : c (mirror z) = ![c z 0, c z 1, -c z 2] :=
    OctagonMarkedMirrorFaces.coordinates_axis G F hm z
  have hCircle : c (KleinCircularMirror.mirror (mirror z)) =
      ![c (mirror z) 1, c (mirror z) 0, c (mirror z) 2] :=
    OctagonMarkedMirrorFaces.coordinates_circle_mirror G F hc hm (mirror z)
  rw [OctagonMarkedMirrorFaces.circle_mirror_eq_edge_axis, mirror_mirror] at hCircle
  rw [hCircle, hAxis, motion_mul, motion_LR]
  funext i
  fin_cases i <;> simp [motion_apply, perm, sign, Equiv.swap_apply_def]

private def HasLabel (e : ℍ ≃ᵢ ℍ) : Prop :=
  ∃ l : Label, ∀ z : ℍ, c (e z) = motion l (c z)

private theorem hasLabel_one : HasLabel G F 1 := by
  refine ⟨perm 1, fun z => ?_⟩
  funext i
  simp [motion_apply, perm, sign]

private theorem hasLabel_mul {e f : ℍ ≃ᵢ ℍ}
    (he : HasLabel G F e) (hf : HasLabel G F f) : HasLabel G F (e * f) := by
  obtain ⟨l, hl⟩ := he
  obtain ⟨k, hk⟩ := hf
  exact ⟨mul l k, fun z => by rw [IsometryEquiv.mul_apply, motion_mul, hl, hk]⟩

private theorem hasLabel_inv {e : ℍ ≃ᵢ ℍ} (he : HasLabel G F e) : HasLabel G F e⁻¹ := by
  obtain ⟨l, hl⟩ := he
  exact ⟨inverseLabel l, coordinates_inverse G F e l hl⟩

private def labeledMotions : Subgroup (ℍ ≃ᵢ ℍ) where
  carrier := {e | HasLabel G F e}
  one_mem' := hasLabel_one G F
  mul_mem' := fun he hf => hasLabel_mul G F he hf
  inv_mem' := fun he => hasLabel_inv G F he

/-- One label acts on the coordinates of every point for the fixed marked comparison. -/
theorem coordinates_orientedGroup
    (hc : branch (F.homeomorph (pOct center)) = ((0 : ℂ) : OnePoint ℂ))
    (hm : branch (F.homeomorph (pOct midpoint)) = ((1 : ℂ) : OnePoint ℂ)) (g : orientedGroup) :
    ∃ l : Label, ∀ z : ℍ, c ((g : ℍ ≃ᵢ ℍ) z) = motion l (c z) := by
  have hle : orientedGroup ≤ labeledMotions G F := by
    rw [orientedGroup, Subgroup.closure_le]
    intro e he
    change HasLabel G F e
    simp only [mem_insert_iff, mem_singleton_iff] at he
    rcases he with rfl | rfl
    · exact ⟨_, coordinates_edgeMotion G F hc hm⟩
    · exact ⟨LQ, coordinates_rotation G F⟩
  exact hle g.property

theorem coordinates_triangleGroup
    (hc : branch (F.homeomorph (pOct center)) = ((0 : ℂ) : OnePoint ℂ))
    (hm : branch (F.homeomorph (pOct midpoint)) = ((1 : ℂ) : OnePoint ℂ))
    (g : polygon.triangleGroup) :
    ∃ l : Label, ∀ z : ℍ, c ((g : PSL(2, ℝ)) • z) = motion l (c z) := by
  have hg : nativeProjective (g : PSL(2, ℝ)) ∈ orientedGroup := by
    rw [← triangleGroup_map_eq]
    exact ⟨(g : PSL(2, ℝ)), g.property, rfl⟩
  obtain ⟨l, hl⟩ := coordinates_orientedGroup G F hc hm ⟨_, hg⟩
  exact ⟨l, fun z => (congrArg c (nativeProjective_apply (g : PSL(2, ℝ)) z)).symm.trans (hl z)⟩

end Marking

/-- The side-zero reflection is the inverse center turn after the axis reflection. -/
theorem sideReflection_eq (z : ℍ) :
    sideReflection z = nativeRotation⁻¹ (imaginaryAxisReflection z) := by
  have hr : (R2EOctagonBelyiSide.Action.r : ℍ ≃ᵢ ℍ) = nativeRotation := rfl
  have h := sideReflection_apply z
  rw [mirror_eq, Subgroup.coe_inv, hr] at h
  exact h

theorem reflectedClosure_eq :
    closure reflectedRegion = imaginaryAxisReflection '' polygon.carrier := by
  have h : reflectedRegion = imaginaryAxisReflection '' interior polygon.carrier := by
    unfold reflectedRegion
    rw [KleinOctagonMirrorInterior.region_eq_interior, ←
      SpectralTrace.BolzaTriangleGeometryChamber.chamber.carrier_toConvexPolygon]
    exact congrArg (fun f : ℍ → ℍ => f '' interior polygon.carrier) (funext mirror_eq)
  rw [h]
  calc
    _ = imaginaryAxisReflection '' closure (interior polygon.carrier) :=
      (imaginaryAxisReflection.toHomeomorph.image_closure _).symm
    _ = _ := by rw [polygon.closure_interior_carrier]

abbrev TileIndex := polygon.triangleGroup ⊕ polygon.triangleGroup

/-- The two motions from the reflected triangle to the two halves of each translate. -/
def tileIsometry : TileIndex → (ℍ ≃ᵢ ℍ) :=
  Sum.elim (fun g => nativeProjective (g : PSL(2, ℝ)) * imaginaryAxisReflection)
    (fun g => nativeProjective (g : PSL(2, ℝ)) * nativeRotation⁻¹)

def tile (i : TileIndex) : Set ℍ := tileIsometry i '' closure reflectedRegion

theorem tile_closed (i : TileIndex) : IsClosed (tile i) :=
  (OctagonReflectedClosure.closure_compact.image (tileIsometry i).continuous).isClosed

private theorem nativeProjective_image (g : PSL(2, ℝ)) (s : Set ℍ) :
    nativeProjective g '' s = g • s := by
  rw [show (nativeProjective g : ℍ → ℍ) = (fun z => g • z) from funext (nativeProjective_apply g),
    Set.image_smul]

theorem tile_inl (g : polygon.triangleGroup) :
    tile (.inl g) = (g : PSL(2, ℝ)) • polygon.carrier := by
  change (fun z => nativeProjective (g : PSL(2, ℝ)) (imaginaryAxisReflection z)) ''
    closure reflectedRegion = _
  rw [← Set.image_image (⇑(nativeProjective (g : PSL(2, ℝ)))) (⇑imaginaryAxisReflection),
    reflectedClosure_eq,
    Set.image_image (⇑imaginaryAxisReflection) (⇑imaginaryAxisReflection)]
  simp only [imaginaryAxisReflection_imaginaryAxisReflection, Set.image_id', nativeProjective_image]

theorem tile_inr (g : polygon.triangleGroup) :
    tile (.inr g) = (g : PSL(2, ℝ)) • (sideReflection '' polygon.carrier) := by
  change (fun z => nativeProjective (g : PSL(2, ℝ)) (nativeRotation⁻¹ z)) ''
    closure reflectedRegion = _
  rw [← Set.image_image (⇑(nativeProjective (g : PSL(2, ℝ)))) (⇑(nativeRotation⁻¹)),
    reflectedClosure_eq, Set.image_image (⇑(nativeRotation⁻¹)) (⇑imaginaryAxisReflection)]
  simp only [← sideReflection_eq, nativeProjective_image]

/-- The open tiles in the two halves have the same indexing as the
closed tiles of the cover. -/
theorem openTile_inl (g : polygon.triangleGroup) :
    tileIsometry (.inl g) '' reflectedRegion =
      (g : PSL(2, ℝ)) • OctagonTriangleInteriors.openHalf false := by
  change (fun z => nativeProjective (g : PSL(2, ℝ)) (imaginaryAxisReflection z)) ''
    reflectedRegion = (g : PSL(2, ℝ)) • KleinOctagonMirrors.region
  rw [← Set.image_image (⇑(nativeProjective (g : PSL(2, ℝ)))) (⇑imaginaryAxisReflection)]
  have h : reflectedRegion = imaginaryAxisReflection '' KleinOctagonMirrors.region :=
    congrArg (fun f : ℍ → ℍ => f '' KleinOctagonMirrors.region) (funext mirror_eq)
  rw [h, Set.image_image (⇑imaginaryAxisReflection) (⇑imaginaryAxisReflection)]
  simp only [imaginaryAxisReflection_imaginaryAxisReflection, Set.image_id', nativeProjective_image]

theorem openTile_inr (g : polygon.triangleGroup) :
    tileIsometry (.inr g) '' reflectedRegion =
      (g : PSL(2, ℝ)) • OctagonTriangleInteriors.openHalf true := by
  change (fun z => nativeProjective (g : PSL(2, ℝ)) (nativeRotation⁻¹ z)) ''
    reflectedRegion = (g : PSL(2, ℝ)) • (sideReflection '' KleinOctagonMirrors.region)
  rw [← Set.image_image (⇑(nativeProjective (g : PSL(2, ℝ)))) (⇑(nativeRotation⁻¹))]
  have h : reflectedRegion = imaginaryAxisReflection '' KleinOctagonMirrors.region :=
    congrArg (fun f : ℍ → ℍ => f '' KleinOctagonMirrors.region) (funext mirror_eq)
  rw [h, Set.image_image (⇑(nativeRotation⁻¹)) (⇑imaginaryAxisReflection)]
  simp only [← sideReflection_eq, nativeProjective_image]

/-- Distinct actual tiles have disjoint open reference images. -/
theorem disjoint_openTiles {i j : TileIndex} (hne : i ≠ j) :
    Disjoint (tileIsometry i '' reflectedRegion) (tileIsometry j '' reflectedRegion) := by
  cases i with
  | inl g =>
    cases j with
    | inl k =>
      rw [openTile_inl, openTile_inl]
      exact OctagonTriangleInteriors.disjoint_translated_openHalf
        (Or.inl fun h => hne (congrArg Sum.inl h))
    | inr k =>
      rw [openTile_inl, openTile_inr]
      exact OctagonTriangleInteriors.disjoint_translated_openHalf (Or.inr (by decide))
  | inr g =>
    cases j with
    | inl k =>
      rw [openTile_inr, openTile_inl]
      exact OctagonTriangleInteriors.disjoint_translated_openHalf (Or.inr (by decide))
    | inr k =>
      rw [openTile_inr, openTile_inr]
      exact OctagonTriangleInteriors.disjoint_translated_openHalf
        (Or.inl fun h => hne (congrArg Sum.inr h))

private theorem tile_union (g : polygon.triangleGroup) :
    (g : PSL(2, ℝ)) • orientedFundamentalPolygon = tile (.inl g) ∪ tile (.inr g) := by
  rw [orientedFundamentalPolygon_eq_union, Set.smul_set_union, tile_inl, tile_inr]

theorem tiles_locallyFinite : LocallyFinite tile := by
  have h : LocallyFinite fun g : polygon.triangleGroup =>
      (g : PSL(2, ℝ)) • orientedFundamentalPolygon := double_tessellation.1
  refine locallyFinite_sum.mpr ⟨h.subset ?_, h.subset ?_⟩
  · intro g
    rw [tile_union]
    exact subset_union_left
  · intro g
    rw [tile_union]
    exact subset_union_right

theorem tiles_cover : (⋃ i : TileIndex, tile i) = (univ : Set ℍ) := by
  have h : (⋃ g : polygon.triangleGroup, (g : PSL(2, ℝ)) • orientedFundamentalPolygon) = univ :=
    double_covers
  apply eq_univ_of_forall
  intro z
  have hz : z ∈ ⋃ g : polygon.triangleGroup,
      (g : PSL(2, ℝ)) • orientedFundamentalPolygon := by
    exact h.symm ▸ mem_univ z
  obtain ⟨g, hg⟩ := mem_iUnion.mp hz
  rw [tile_union] at hg
  rcases hg with hl | hr
  · exact mem_iUnion.mpr ⟨Sum.inl g, hl⟩
  · exact mem_iUnion.mpr ⟨Sum.inr g, hr⟩

/-- Both tile laws use the same projective label, composed with the
corresponding motion from the reflected reference triangle. -/
theorem coordinates_tile_families (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N))
    (hc : branch (F.homeomorph (pOct center)) = ((0 : ℂ) : OnePoint ℂ))
    (hm : branch (F.homeomorph (pOct midpoint)) = ((1 : ℂ) : OnePoint ℂ))
    (g : polygon.triangleGroup) :
    ∃ l : Label, (∀ z : ℍ, coordinates G F ((g : PSL(2, ℝ)) • z) =
      motion l (coordinates G F z)) ∧
      (∀ z : ℍ, coordinates G F (tileIsometry (.inl g) z) =
        motion (mul l LR) (coordinates G F z)) ∧
      (∀ z : ℍ, coordinates G F (tileIsometry (.inr g) z) =
        motion (mul l (inverseLabel LQ)) (coordinates G F z)) := by
  obtain ⟨l, hl⟩ := coordinates_triangleGroup G F hc hm g
  refine ⟨l, hl, fun z => ?_, fun z => ?_⟩
  · change coordinates G F (nativeProjective (g : PSL(2, ℝ)) (imaginaryAxisReflection z)) = _
    rw [nativeProjective_apply, hl, coordinates_axis G F hm, motion_mul]
  · change coordinates G F (nativeProjective (g : PSL(2, ℝ)) (nativeRotation⁻¹ z)) = _
    rw [nativeProjective_apply, hl,
      coordinates_inverse G F nativeRotation LQ (coordinates_rotation G F), motion_mul]

end Bolza.KYBall.NativeMarkedTrialTessellation

#print axioms Bolza.KYBall.NativeMarkedTrialTessellation.openTile_inl
#print axioms Bolza.KYBall.NativeMarkedTrialTessellation.openTile_inr
#print axioms Bolza.KYBall.NativeMarkedTrialTessellation.disjoint_openTiles
