/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutTopologyPolygonClosedIncidence
public import Bolza.PaperSkeleton.BersDraft.CutTopologyCellRegions

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutTopologyClosedPolygonFamily

open Set Topology Model Geodesics
open CutTopologyCuffAxes CutTopologyCuffCylinder CutTopologyCutCore CutTopologyCellRegions
open CutTopologyPolygonBoundary CutTopologyPolygonClosedMap CutTopologyPolygonClosedIncidence
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}

/-- A single compatible compact core carries the closed maps from all
realized polygons of the cell, with one component label for each polygon. -/
theorem exists_closedPolygonFamily (A : CuffAxes c) (D : CuffCollars c) (x : ℍ) :
    ∃ C : CutCore D, HasClosedHalfFormula C ∧
      ∃ z : regions A x → centers A x,
        (∀ R, weakRegion A x (z R).val = R.val) ∧
        ∃ (F : ∀ R, ClosedMap (A := A) C (z R).property.1) (k : regions A x → Fin C.count),
          ∀ R, range (F R).map ⊆ C.piece (k R) := by
  classical
  obtain ⟨C, hC⟩ := exists_compatible_cutCore D
  let z (R : regions A x) : centers A x := R.property.choose
  have hz (R : regions A x) : weakRegion A x (z R).val = R.val := R.property.choose_spec
  let F (R : regions A x) : ClosedMap (A := A) C (z R).property.1 :=
    (exists_closedMap (A := A) C hC (z R).property.1 (z R).property.2).some
  choose k hk using fun R : regions A x => closedMap_range_subset_piece (F R) (z R).property.2
  exact ⟨C, hC, z, hz, F, k, hk⟩

end Bolza.PaperSkeleton.BersDraft.CutTopologyClosedPolygonFamily
