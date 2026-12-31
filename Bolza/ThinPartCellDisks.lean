/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartCellGluing

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartCellDisks
open Topology Set Metric
open scoped UpperHalfPlane
open ThinPartFermi (Plane)
open ThinPartEmbeddedCollar ThinPartAmbientCharts ThinPartNativeDirichlet
open ThinPartNativeHalfspaces ThinPartCellRadial ThinPartCellGluing ThinPartJunctionStars

/-- The already derived gauge homeomorphism for the actual native cell. -/
def gaugeModel (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) : Plane ≃ₜ Plane :=
  Classical.choose (cell_ball_homeomorph Γ h x)

theorem gaugeModel_images (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) :
    gaugeModel Γ h x '' coordinateCell Γ x=closedBall 0 1 ∧
    gaugeModel Γ h x '' interior (coordinateCell Γ x)=ball 0 1 ∧
    gaugeModel Γ h x '' (coordinates '' frontier (cell Γ x))=sphere 0 1 :=
  Classical.choose_spec (cell_ball_homeomorph Γ h x)

/-- The actual closed disk and the actual closed cell, retaining the literal coordinate map. -/
def closedDiskHomeomorph (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) : cell Γ x ≃ₜ closedBall (0 : Plane) 1 :=
  ((IsEmbedding.subtypeVal.comp coordinateHomeomorph.isEmbedding).homeomorphImage (cell Γ x)).trans
    (((gaugeModel Γ h x).image (coordinateCell Γ x)).trans
      (Homeomorph.setCongr (gaugeModel_images Γ h x).1))

theorem closedDiskHomeomorph_value (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) (p : cell Γ x) :
    (closedDiskHomeomorph Γ h x p).val=gaugeModel Γ h x (coordinates p.val) := rfl

theorem closedDiskHomeomorph_interior (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) (p : cell Γ x) :
    (closedDiskHomeomorph Γ h x p).val∈ball 0 1 ↔ p.val∈interior (cell Γ x) := by
  rw [closedDiskHomeomorph_value,← (gaugeModel_images Γ h x).2.1]
  constructor
  · rintro ⟨v,hv,he⟩
    have he' := (gaugeModel Γ h x).injective he
    exact (coordinates_mem_interior Γ x p.val).mp (he' ▸ hv)
  · intro hp
    exact ⟨coordinates p.val,(coordinates_mem_interior Γ x p.val).mpr hp,rfl⟩

theorem closedDiskHomeomorph_frontier (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) (p : cell Γ x) :
    (closedDiskHomeomorph Γ h x p).val∈sphere 0 1 ↔ p.val∈frontier (cell Γ x) := by
  rw [closedDiskHomeomorph_value,← (gaugeModel_images Γ h x).2.2]
  constructor
  · rintro ⟨v,⟨z,hz,hez⟩,he⟩
    have he' := coordinates_injective (hez.trans ((gaugeModel Γ h x).injective he))
    exact he' ▸ hz
  · intro hp
    exact ⟨coordinates p.val,⟨p.val,hp,rfl⟩,rfl⟩

/-- A total extension of the actual inverse closed disk map; only its closed-disk values matter. -/
def diskPoint (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) (v : Plane) : ℍ := by
  classical
  exact if hv : v∈closedBall 0 1 then ((closedDiskHomeomorph Γ h x).symm ⟨v,hv⟩).val else x

theorem diskPoint_closed (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) (v : closedBall (0 : Plane) 1) :
    diskPoint Γ h x v.val=((closedDiskHomeomorph Γ h x).symm v).val := by
  simp only [diskPoint,dif_pos v.property]

theorem diskPoint_continuousOn (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) : ContinuousOn (diskPoint Γ h x) (closedBall 0 1) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  have he : (closedBall (0 : Plane) 1).domRestrict (diskPoint Γ h x)=
      fun v => ((closedDiskHomeomorph Γ h x).symm v).val := funext (diskPoint_closed Γ h x)
  rw [he]
  exact continuous_subtypeVal.comp (closedDiskHomeomorph Γ h x).symm.continuous

theorem diskPoint_cell (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) (v : Plane) (hv : v∈closedBall 0 1) :
    diskPoint Γ h x v∈cell Γ x := by
  rw [diskPoint_closed Γ h x ⟨v,hv⟩]
  exact ((closedDiskHomeomorph Γ h x).symm ⟨v,hv⟩).property

theorem diskPoint_model (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) (v : Plane) (hv : v∈closedBall 0 1) :
    closedDiskHomeomorph Γ h x ⟨diskPoint Γ h x v,diskPoint_cell Γ h x v hv⟩=⟨v,hv⟩ := by
  rw [show (⟨diskPoint Γ h x v,diskPoint_cell Γ h x v hv⟩ : cell Γ x)=
    (closedDiskHomeomorph Γ h x).symm ⟨v,hv⟩ from Subtype.ext (diskPoint_closed Γ h x ⟨v,hv⟩)]
  exact (closedDiskHomeomorph Γ h x).apply_symm_apply _

theorem diskPoint_image_closed (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) : diskPoint Γ h x '' closedBall 0 1=cell Γ x := by
  ext p
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact diskPoint_cell Γ h x v hv
  · intro hp
    let v := closedDiskHomeomorph Γ h x ⟨p,hp⟩
    exact ⟨v.val,v.property,(diskPoint_closed Γ h x v).trans
      (congrArg Subtype.val ((closedDiskHomeomorph Γ h x).symm_apply_apply ⟨p,hp⟩))⟩

theorem diskPoint_interior (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) (v : Plane) (hv : v∈closedBall 0 1) :
    diskPoint Γ h x v∈interior (cell Γ x) ↔ v∈ball 0 1 := by
  rw [← closedDiskHomeomorph_interior Γ h x ⟨diskPoint Γ h x v,diskPoint_cell Γ h x v hv⟩,
    diskPoint_model Γ h x v hv]

theorem diskPoint_frontier (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) (v : Plane) (hv : v∈closedBall 0 1) :
    diskPoint Γ h x v∈frontier (cell Γ x) ↔ v∈sphere 0 1 := by
  rw [← closedDiskHomeomorph_frontier Γ h x ⟨diskPoint Γ h x v,diskPoint_cell Γ h x v hv⟩,
    diskPoint_model Γ h x v hv]

theorem diskPoint_image_ball (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) : diskPoint Γ h x '' ball 0 1=interior (cell Γ x) := by
  ext p
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact (diskPoint_interior Γ h x v (ball_subset_closedBall hv)).mpr hv
  · intro hp
    obtain ⟨v,hv,he⟩ := (diskPoint_image_closed Γ h x).symm ▸ interior_subset hp
    exact ⟨v,(diskPoint_interior Γ h x v hv).mp (he.symm ▸ hp),he⟩

theorem diskPoint_image_sphere (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) : diskPoint Γ h x '' sphere 0 1=frontier (cell Γ x) := by
  ext p
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact (diskPoint_frontier Γ h x v (sphere_subset_closedBall hv)).mpr hv
  · intro hp
    have hpC : p∈cell Γ x := by
      have hh := frontier_subset_closure hp
      rwa [(cell_closed Γ x).closure_eq] at hh
    obtain ⟨v,hv,he⟩ := (diskPoint_image_closed Γ h x).symm ▸ hpC
    exact ⟨v,(diskPoint_frontier Γ h x v hv).mp (he.symm ▸ hp),he⟩

/-- A genuine open-disk parametrization of the actual upstairs cell interior. -/
def openDiskHomeomorph (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) : ball (0 : Plane) 1 ≃ₜ interior (cell Γ x) where
  toFun v := ⟨diskPoint Γ h x v.val,(diskPoint_interior Γ h x v.val (ball_subset_closedBall v.property)).mpr v.property⟩
  invFun p := ⟨(closedDiskHomeomorph Γ h x ⟨p.val,interior_subset p.property⟩).val,
    (closedDiskHomeomorph_interior Γ h x _).mpr p.property⟩
  left_inv v := by
    apply Subtype.ext
    change (closedDiskHomeomorph Γ h x ⟨diskPoint Γ h x v.val,_⟩).val=v.val
    exact congrArg Subtype.val (diskPoint_model Γ h x v.val (ball_subset_closedBall v.property))
  right_inv p := by
    apply Subtype.ext
    change diskPoint Γ h x (closedDiskHomeomorph Γ h x ⟨p.val,interior_subset p.property⟩).val=p.val
    rw [diskPoint_closed Γ h x (closedDiskHomeomorph Γ h x ⟨p.val,interior_subset p.property⟩)]
    exact congrArg Subtype.val ((closedDiskHomeomorph Γ h x).symm_apply_apply _)
  continuous_toFun := (((diskPoint_continuousOn Γ h x).mono ball_subset_closedBall).domRestrict).subtype_mk _
  continuous_invFun := (continuous_subtypeVal.comp ((closedDiskHomeomorph Γ h x).continuous.comp
    (continuous_subtypeVal.subtype_mk _))).subtype_mk _

/-- The actual two-cell characteristic function on the closed disk. -/
def diskProjection (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) : Plane → Ambient Γ := ambientProjection Γ ∘ diskPoint Γ h x

theorem diskProjection_continuousOn (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) : ContinuousOn (diskProjection Γ h x) (closedBall 0 1) :=
  (ambientProjection_continuous Γ).comp_continuousOn (diskPoint_continuousOn Γ h x)

theorem diskProjection_image_closed (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) : diskProjection Γ h x '' closedBall 0 1=univ := by
  rw [diskProjection,Set.image_comp,diskPoint_image_closed]
  ext Q
  simp only [mem_univ,iff_true]
  obtain ⟨p,hp⟩ := cellProjection_surjective Γ h x Q
  exact ⟨p.val,p.property,hp⟩

theorem diskProjection_image_ball (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) :
    diskProjection Γ h x '' ball 0 1=ambientProjection Γ '' interior (cell Γ x) := by
  rw [diskProjection,Set.image_comp,diskPoint_image_ball]

theorem diskProjection_image_sphere (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) :
    diskProjection Γ h x '' sphere 0 1=ambientProjection Γ '' frontier (cell Γ x) := by
  rw [diskProjection,Set.image_comp,diskPoint_image_sphere]

/-- The installed projection identifies the actual open cell with its actual image. -/
def interiorQuotientHomeomorph (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (x : ℍ) :
    interior (cell Γ x) ≃ₜ ambientProjection Γ '' interior (cell Γ x) :=
  (interiorProjection_openEmbedding Γ h x).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (by
      ext Q
      constructor
      · rintro ⟨p,rfl⟩
        exact ⟨p.val,p.property,rfl⟩
      · rintro ⟨p,hp,rfl⟩
        exact ⟨⟨p,hp⟩,rfl⟩))

/-- The actual open quotient two-cell has an open disk model. -/
def quotientOpenDiskHomeomorph (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) :
    ball (0 : Plane) 1 ≃ₜ ambientProjection Γ '' interior (cell Γ x) :=
  (openDiskHomeomorph Γ h x).trans (interiorQuotientHomeomorph Γ h x)

theorem quotientOpenDiskHomeomorph_value (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) (v : ball (0 : Plane) 1) :
    (quotientOpenDiskHomeomorph Γ h x v).val=diskProjection Γ h x v.val := rfl

/-- Actual inverse coordinates on the projected interior, with irrelevant values elsewhere. -/
def diskInverse (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) (Q : Ambient Γ) : Plane := by
  classical
  exact if hQ : Q∈ambientProjection Γ '' interior (cell Γ x) then
    ((quotientOpenDiskHomeomorph Γ h x).symm ⟨Q,hQ⟩).val else 0

theorem diskInverse_on (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) (Q : ambientProjection Γ '' interior (cell Γ x)) :
    diskInverse Γ h x Q.val=((quotientOpenDiskHomeomorph Γ h x).symm Q).val := by
  simp only [diskInverse,dif_pos Q.property]

/-- A literal characteristic partial equivalence: the closed-disk extension is the actual projection. -/
def diskPartialEquiv (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) : PartialEquiv Plane (Ambient Γ) where
  toFun := diskProjection Γ h x
  invFun := diskInverse Γ h x
  source := ball 0 1
  target := ambientProjection Γ '' interior (cell Γ x)
  map_source' {v} hv := by
    exact (diskProjection_image_ball Γ h x) ▸ mem_image_of_mem _ hv
  map_target' {Q} hQ := by
    rw [diskInverse_on Γ h x ⟨_,hQ⟩]
    exact ((quotientOpenDiskHomeomorph Γ h x).symm ⟨_,hQ⟩).property
  left_inv' {v} hv := by
    have hQ : diskProjection Γ h x v∈ambientProjection Γ '' interior (cell Γ x) :=
      (diskProjection_image_ball Γ h x) ▸ mem_image_of_mem _ hv
    rw [diskInverse_on Γ h x ⟨_,hQ⟩]
    have he : (⟨diskProjection Γ h x v,hQ⟩ : ambientProjection Γ '' interior (cell Γ x))=
      quotientOpenDiskHomeomorph Γ h x ⟨v,hv⟩ := Subtype.ext rfl
    rw [he,(quotientOpenDiskHomeomorph Γ h x).symm_apply_apply]
  right_inv' {Q} hQ := by
    rw [diskInverse_on Γ h x ⟨Q,hQ⟩]
    exact (quotientOpenDiskHomeomorph_value Γ h x _).symm.trans
      (congrArg Subtype.val ((quotientOpenDiskHomeomorph Γ h x).apply_symm_apply ⟨Q,hQ⟩))

theorem diskPartialEquiv_source (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) : (diskPartialEquiv Γ h x).source=ball 0 1 := rfl

theorem diskPartialEquiv_target (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) :
    (diskPartialEquiv Γ h x).target=ambientProjection Γ '' interior (cell Γ x) := rfl

theorem diskPartialEquiv_continuousOn (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) :
    ContinuousOn (diskPartialEquiv Γ h x) (closedBall 0 1) := diskProjection_continuousOn Γ h x

theorem diskPartialEquiv_inverse_continuousOn (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) :
    ContinuousOn (diskPartialEquiv Γ h x).symm (diskPartialEquiv Γ h x).target := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  change Continuous ((ambientProjection Γ '' interior (cell Γ x)).domRestrict (diskInverse Γ h x))
  have he : (ambientProjection Γ '' interior (cell Γ x)).domRestrict (diskInverse Γ h x)=
    fun Q => ((quotientOpenDiskHomeomorph Γ h x).symm Q).val := funext (diskInverse_on Γ h x)
  rw [he]
  exact continuous_subtypeVal.comp (quotientOpenDiskHomeomorph Γ h x).symm.continuous

/-- The complete actual projected frontier is the union of its genuine lower cells. -/
theorem projected_frontier_lower (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) :
    ambientProjection Γ '' frontier (cell Γ x)=quotientJunctions Γ x ∪ ⋃ E : edges Γ x,E.val := by
  ext Q
  constructor
  · intro hQ
    by_cases hv : Q∈quotientJunctions Γ x
    · exact Or.inl hv
    · exact Or.inr ((projected_boundary_edges Γ h x) ▸ (show Q∈ambientProjection Γ '' frontier (cell Γ x) \ quotientJunctions Γ x from ⟨hQ,hv⟩))
  · rintro (hv | he)
    · exact quotient_vertices_frontier Γ h x hv
    · have hh : Q∈ambientProjection Γ '' frontier (cell Γ x) \ quotientJunctions Γ x :=
        (projected_boundary_edges Γ h x).symm ▸ he
      exact hh.1

theorem diskPartialEquiv_boundary_image (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) :
    diskPartialEquiv Γ h x '' sphere 0 1=quotientJunctions Γ x ∪ ⋃ E : edges Γ x,E.val := by
  change diskProjection Γ h x '' sphere 0 1=_
  rw [diskProjection_image_sphere,projected_frontier_lower Γ h x]

/-- This is exactly the finite-function sup-norm model required by the pinned CW constructor. -/
def twoCoordinates : (Fin 2 → ℝ) ≃ᵢ Plane := IsometryEquiv.piFinTwo (fun _ : Fin 2 => ℝ)

theorem twoCoordinates_zero : twoCoordinates 0=0 := rfl

/-- The actual characteristic map in the pinned constructor's two-dimensional source. -/
def characteristicTwo (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) : PartialEquiv (Fin 2 → ℝ) (Ambient Γ) :=
  twoCoordinates.toEquiv.transPartialEquiv (diskPartialEquiv Γ h x)

theorem characteristicTwo_value (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) (v : Fin 2 → ℝ) :
    characteristicTwo Γ h x v=ambientProjection Γ (diskPoint Γ h x (twoCoordinates v)) := rfl

theorem characteristicTwo_source (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) : (characteristicTwo Γ h x).source=ball 0 1 := by
  change twoCoordinates ⁻¹' ball 0 1=ball 0 1
  rw [twoCoordinates.preimage_ball]
  rfl

theorem characteristicTwo_target (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) :
    (characteristicTwo Γ h x).target=ambientProjection Γ '' interior (cell Γ x) := rfl

theorem characteristicTwo_continuousOn (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) :
    ContinuousOn (characteristicTwo Γ h x) (closedBall 0 1) := by
  change ContinuousOn (diskProjection Γ h x ∘ twoCoordinates) (closedBall 0 1)
  apply (diskProjection_continuousOn Γ h x).comp twoCoordinates.continuous.continuousOn
  intro v hv
  have he := twoCoordinates.image_closedBall 0 1
  rw [twoCoordinates_zero] at he
  exact he ▸ mem_image_of_mem twoCoordinates hv

theorem characteristicTwo_inverse_continuousOn (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) :
    ContinuousOn (characteristicTwo Γ h x).symm (characteristicTwo Γ h x).target :=
  twoCoordinates.symm.continuous.comp_continuousOn (diskPartialEquiv_inverse_continuousOn Γ h x)

theorem characteristicTwo_image_closed (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) : characteristicTwo Γ h x '' closedBall 0 1=univ := by
  change (diskProjection Γ h x ∘ twoCoordinates) '' closedBall 0 1=_
  rw [Set.image_comp,twoCoordinates.image_closedBall,twoCoordinates_zero,diskProjection_image_closed]

theorem characteristicTwo_image_ball (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) :
    characteristicTwo Γ h x '' ball 0 1=ambientProjection Γ '' interior (cell Γ x) := by
  change (diskProjection Γ h x ∘ twoCoordinates) '' ball 0 1=_
  rw [Set.image_comp,twoCoordinates.image_ball,twoCoordinates_zero,diskProjection_image_ball]

theorem characteristicTwo_boundary_image (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) :
    characteristicTwo Γ h x '' sphere 0 1=quotientJunctions Γ x ∪ ⋃ E : edges Γ x,E.val := by
  change (diskPartialEquiv Γ h x ∘ twoCoordinates) '' sphere 0 1=_
  rw [Set.image_comp,twoCoordinates.image_sphere,twoCoordinates_zero,diskPartialEquiv_boundary_image]

end Bolza.ThinPartCellDisks
