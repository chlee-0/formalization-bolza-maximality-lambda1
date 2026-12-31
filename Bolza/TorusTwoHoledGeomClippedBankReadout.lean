/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutNumberedInteriorCount
public import Bolza.TorusTwoHoledGeomClippedFanCompletion

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledGeomClippedBankReadout

open Set Topology PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft.CutMeshCellRealization
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutMarkedClipping TorusTwoHoledCutClippedRefinement
open TorusTwoHoledCutCompatibleCore TorusTwoHoledCutClosedLeaf TorusTwoHoledCutPolygonFibres
open TorusTwoHoledCutInjectiveLeaves TorusTwoHoledCutClippedSidePatches
open TorusTwoHoledCutLabelledFan TorusTwoHoledCutCoherentFaces TorusTwoHoledCutNumberedInteriorCount
open TorusTwoHoledGeomClippedFaceSelection TorusTwoHoledGeomClippedFanCompletion
open scoped UpperHalfPlane

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {A : Collars c}
variable {o : ℍ} {C : CompatibleCore A} {M : MarkedClipping c o} {d f : ℕ}

/-- Keep the chosen clipped polygons, leaves, and native patches in the
closed-face presentation used to count bank slots. -/
def bankClosedFaces (S : ClippedFaceSelection C M d) : ClosedFaces C M d where
  label q := S.label q.1.1
  map q := simplexMap C q (S.polygon q.1.1) (S.label q.1.1) (S.side q.1.1)
  patch := S.patch
  injective q := simplexMap_injective C q (S.polygon q.1.1) (S.label q.1.1) (S.side q.1.1)
    (S.patch q) (S.ordered q).1 (S.ordered q).2.1 (S.ordered q).2.2
  trace q := simplexMap_patch_trace C q (S.polygon q.1.1) (S.label q.1.1) (S.side q.1.1)
    (S.patch q) (S.ordered q).1 (S.ordered q).2.1 (S.ordered q).2.2
  cover := clipped_patches_cover M d S.patch S.ordered

theorem bankClosedFaces_coherent (S : ClippedFaceSelection C M d) :
    Coherence (bankClosedFaces S) := by
  refine ⟨S.ordered, ?_, ?_⟩
  · intro q t ht
    exact simplexMap_open_formula C q (S.polygon q.1.1) (S.label q.1.1) (S.side q.1.1) t ht
  · intro q r s t h
    have hp := polygonProjection_eq_of_closed_eq (S.polygon q.1.1) (S.polygon r.1.1)
      (polygonPoint q s) (polygonPoint r t) h
    rwa [project_polygonPoint q s, project_polygonPoint r t] at hp

/-- Restricting the same maps to their numbered component keeps every
closed point, including the attaching maps at the signed banks. -/
theorem numbered_bank_readout_eq (S : ClippedFaceSelection C M d) {k : Fin C.core.count}
    (E : Fin f ≃ SideLeaf S k) :
    numberedFaceMap (L := bankClosedFaces S) E = numberedLeafMap S E := by
  funext j
  apply ContinuousMap.ext
  intro t
  apply Subtype.ext
  change (sideMap (bankClosedFaces S) k (E j) t).val = ((bankClosedFaces S).map (E j).val t).val
  exact sideMap_val (bankClosedFaces S) k (E j) t

end Bolza.TorusTwoHoledGeomClippedBankReadout
