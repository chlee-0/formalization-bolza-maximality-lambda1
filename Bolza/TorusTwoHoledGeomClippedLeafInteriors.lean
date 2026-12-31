/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutClippedRefinement
import Bolza.TorusTwoHoledGeomClippedBaseInteriors
import Bolza.PaperSkeleton.BersDraft.CutMeshExistRefinementPartition
import Bolza.ThinPartCellGluing

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledGeomClippedLeafInteriors

open Set Topology PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeRefinement
open PaperSkeleton.BersDraft.CutMeshExistRefinementPartition (descendant_interiors_disjoint)
open ThinPartCellGluing ThinPartNativeDirichlet ThinPartEmbeddedCollar
open TorusTwoHoledCutMarkedClipping TorusTwoHoledCutClippedTriangles
open TorusTwoHoledCutClippedRefinement TorusTwoHoledGeomClippedBaseInteriors
open scoped UpperHalfPlane

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {o : ℍ}

private theorem parent_region_subset_cell (P : MarkedClipping c o) (q : Face P) :
    (nativeTriangle P q).region ⊆ cell X.group o := by
  rw [← triangles_cover_cell P]
  exact subset_iUnion (fun r => (nativeTriangle P r).region) q

private theorem native_leaf_interiors_disjoint (P : MarkedClipping c o) (d : ℕ) :
    Pairwise (fun q r : RefinedFace P d => Disjoint (interior q.2.val.region) (interior r.2.val.region)) := by
  rintro ⟨q, u⟩ ⟨r, v⟩ hne
  apply disjoint_left.mpr
  intro z hz hw
  have hqr : q = r := clipped_face_eq_of_interior_contact P
    (interior_mono (NativeTriangle.descendant_region_subset u.property) hz)
    (NativeTriangle.descendant_region_subset v.property (interior_subset hw))
  subst r
  have huv : u.val ≠ v.val := fun he => hne (congrArg (Sigma.mk q) (Subtype.ext he))
  exact disjoint_left.mp (descendant_interiors_disjoint d (nativeTriangle P q)
    (triangle_nondegenerate P q) u.property v.property huv) hz hw

/-- The refined open faces remain disjoint after projection. An interior
point of the Dirichlet cell has only one representative in that cell. -/
theorem projected_clipped_leaf_interiors_disjoint (P : MarkedClipping c o) (d : ℕ) :
    Pairwise (fun q r : RefinedFace P d =>
      Disjoint (X.projection '' interior q.2.val.region) (X.projection '' interior r.2.val.region)) := by
  intro q r hne
  apply disjoint_left.mpr
  rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, he⟩
  have hcell (s : RefinedFace P d) : s.2.val.region ⊆ cell X.group o :=
    (NativeTriangle.descendant_region_subset s.2.property).trans (parent_region_subset_cell P s.1)
  have ha : ambientProjection X.group u = ambientProjection X.group v :=
    X.quotient.injective ((X.projection_eq u).trans (he.symm.trans (X.projection_eq v).symm))
  have huv : v = u := interior_fiber_unique X.group X.disjoint o u v
    (interior_mono (hcell q) hu) (hcell r (interior_subset hv)) ha
  exact disjoint_left.mp (native_leaf_interiors_disjoint P d hne) hu (huv ▸ hv)

end Bolza.TorusTwoHoledGeomClippedLeafInteriors
