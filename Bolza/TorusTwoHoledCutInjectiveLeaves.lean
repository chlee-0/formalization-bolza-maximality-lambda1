/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutClosedLeaf
public import Bolza.TorusTwoHoledCutPolygonFibres
import all Bolza.PaperSkeleton.BersDraft.CutTopologyTriangleProjection
import Bolza.ThinPartNativeHalfspaces

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledCutInjectiveLeaves

open Set Topology PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft
open CutMeshCellRealization CutTopologyTriangleProjection CutMeshEqualityPantsNativeRefinement
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutMarkedClipping TorusTwoHoledCutClippedRefinement
open TorusTwoHoledCutCompatibleCore TorusTwoHoledCutClosedPolygon TorusTwoHoledCutClosedLeaf
open TorusTwoHoledCutPolygonFibres TorusTwoHoledCutClippedSidePatches
open ThinPartNativeHalfspaces (coordinates)
open scoped UpperHalfPlane

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {A : Collars c}
variable {o : ℍ} {P : MarkedClipping c o} {d : ℕ}

/-- A refined leaf in a native branch embeds as a closed simplex.
At a bank, equality of compressed values still forces equality of
the original projected points. -/
theorem simplexMap_injective (C : CompatibleCore A) (q : RefinedFace P d)
    (G : ClosedPolygon C.compression P q.1.1) (k : Fin C.core.count)
    (hside : ∀ u : ℍ, coordinates u ∈ interior q.1.1.val → X.projection u ∈ C.core.side k)
    (patch : TrianglePatch X) (hx : patch.x = q.2.val.x) (hy : patch.p = q.2.val.y) (hz : patch.q = q.2.val.z) :
    Function.Injective (simplexMap C q G k hside) := by
  intro s t he
  have h := polygonProjection_eq_of_closed_eq G G (polygonPoint q s) (polygonPoint q t)
    (congrArg Subtype.val he)
  rw [project_polygonPoint q s, project_polygonPoint q t] at h
  have hbranch : q.2.val.region ⊆ (ThinPartAmbientCharts.branch X.group X.disjoint patch.center).target := by
    simpa only [NativeTriangle.region, hx, hy, hz] using patch.inBranch
  apply (leafChart q).injective
  exact Subtype.ext (patch_injective X patch.center (hbranch (leafChart q s).property)
    (hbranch (leafChart q t).property) h)

end Bolza.TorusTwoHoledCutInjectiveLeaves
