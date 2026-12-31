/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutFanInteriorContact
public import Bolza.TorusTwoHoledCutClippedRefinement
import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsRefinedCWStrata
import Bolza.ThinPartCellGluing
import Bolza.ThinPartCellRadial

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledCutRefinedInteriorContact

open Set Topology PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft
open CutMeshEqualityPantsNativeRefinement CutMeshEqualityPantsRefinedCWStrata
open ThinPartNativeDirichlet ThinPartCellGluing ThinPartCellRadial ThinPartEmbeddedCollar
open TorusTwoHoledCutMarkedClipping TorusTwoHoledCutClippedTriangles
open TorusTwoHoledCutClippedRefinement TorusTwoHoledCutFanInteriorContact
open scoped UpperHalfPlane

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {o : ℍ} {P : MarkedClipping c o} {d : ℕ}

theorem leaf_subset_cell (q : RefinedFace P d) : q.2.val.region ⊆ cell X.group o := by
  rw [← refined_triangles_cover_cell P d]
  exact subset_iUnion (fun q : RefinedFace P d => q.2.val.region) q

/-- An interior leaf point and any closed leaf point with the same
projection have the same native lift and refinement label. -/
theorem leaf_eq_of_projected_interior_contact {q r : RefinedFace P d} {u v : ℍ}
    (hu : u ∈ interior q.2.val.region) (hv : v ∈ r.2.val.region)
    (hproj : X.projection u = X.projection v) : q = r ∧ u = v := by
  have ha : ambientProjection X.group u = ambientProjection X.group v :=
    X.quotient.injective ((X.projection_eq u).trans (hproj.trans (X.projection_eq v).symm))
  have huv : u = v :=
    (interior_fiber_unique X.group X.disjoint o u v
      (interior_mono (leaf_subset_cell q) hu) (leaf_subset_cell r hv) ha).symm
  subst v
  have he := parent_eq_of_interior_contact (q := q.1) (r := r.1)
    (interior_mono (NativeTriangle.descendant_region_subset q.2.property) hu)
    (NativeTriangle.descendant_region_subset r.2.property hv)
  rcases q with ⟨q, s⟩
  rcases r with ⟨r, t⟩
  change q = r at he
  subst r
  have hst := descendants_eq_of_interior_contact d
    (triangle_nondegenerate P q) s.property t.property hu hv
  exact ⟨congrArg (Sigma.mk q) (Subtype.ext hst), rfl⟩

end Bolza.TorusTwoHoledCutRefinedInteriorContact
