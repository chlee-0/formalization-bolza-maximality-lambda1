/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutCoherentFaces
import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsTriangleCoordinates

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledCutCoherentPresentation

open Set Topology PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshEqualityPantsTriangleCoordinates (positiveWeights_dense)
open PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeRefinement
open PaperSkeleton.BersDraft.CutTopologyCellRegions
open ThinPartNativeHalfspaces (coordinates)
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutIndexedBands TorusTwoHoledCutCompatibleCore
open TorusTwoHoledCutMarkedClipping TorusTwoHoledCutClippedRefinement TorusTwoHoledCutClippedSidePatches
open TorusTwoHoledCutClosedPolygon TorusTwoHoledCutClosedLeaf TorusTwoHoledCutCompressionFormula
open TorusTwoHoledCutLabelledFan TorusTwoHoledCutCoherentFaces
open scoped UpperHalfPlane

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {A : Collars c}
variable {o : ℍ} {P : MarkedClipping c o} {d : ℕ} {C : CompatibleCore A}
variable {L : ClosedFaces C P d}

private theorem compress_val_eq {i j : Fin C.core.count} {x : X.carrier}
    (hi : x ∈ C.core.side i) (hj : x ∈ C.core.side j) :
    (C.core.compress i ⟨x, hi⟩).val = (C.core.compress j ⟨x, hj⟩).val := by
  have h : x ∈ clearAt A 0 := by
    rw [clearAt_zero, ← C.core.cover]
    exact mem_iUnion.mpr ⟨i, hi⟩
  exact (C.restriction i ⟨x, hi⟩ h).trans (C.restriction j ⟨x, hj⟩ h).symm

/-- Recover the polygon graph and its parent-component labels on the
same closed faces. The developed-star supplier can use this graph
without changing the refinement depth or the corner labels. -/
theorem exists_polygon_presentation (H : Coherence L) :
    ∃ (G : ∀ R : regions P.axes o, ClosedPolygon C.compression P R)
      (label : regions P.axes o → Fin C.core.count),
      (∀ R u, coordinates u ∈ interior R.val → X.projection u ∈ C.core.side (label R)) ∧
      ∀ q : RefinedFace P d, L.label q = label q.1.1 ∧
        ∀ t, (L.map q t).val = (G q.1.1).map (polygonPoint q t) := by
  classical
  choose label hside using exists_polygon_side C.core P
  let G (R : regions P.axes o) := Classical.choice (exists_closed_polygon C.compression P R)
  refine ⟨G, label, hside, fun q => ?_⟩
  let g := simplexMap C q (G q.1.1) (label q.1.1) (hside q.1.1)
  have hpos (t : FaceDomain) (ht : t ∈ positiveWeights) :
      (L.map q t).val = (g t).val := by
    obtain ⟨h, he⟩ := H.compression q t ht
    obtain ⟨h', he'⟩ := simplexMap_open_formula C q (G q.1.1) (label q.1.1) (hside q.1.1) t ht
    exact he.trans ((compress_val_eq (C := C) h h').trans he'.symm)
  constructor
  · obtain ⟨t, ht⟩ := positiveWeights_dense.nonempty
    obtain ⟨h, _⟩ := H.compression q t ht
    obtain ⟨h', _⟩ := simplexMap_open_formula C q (G q.1.1) (label q.1.1) (hside q.1.1) t ht
    by_contra hn
    exact disjoint_left.mp (C.core.sideDisjoint hn) h h'
  · intro t
    have he : (fun u => (L.map q u).val) = fun u => (g u).val :=
      Continuous.ext_on positiveWeights_dense (continuous_subtype_val.comp (L.map q).continuous)
        (continuous_subtype_val.comp g.continuous) hpos
    exact congrFun he t

end Bolza.TorusTwoHoledCutCoherentPresentation
