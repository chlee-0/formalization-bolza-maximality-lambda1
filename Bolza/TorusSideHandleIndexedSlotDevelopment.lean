/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusSideHandleAffineSlots
public import Bolza.TorusSideHandleClosedIncidence
public import Bolza.TorusSideHandleSlotDevelopment
import all Bolza.TorusSideHandleLiftedAttaching
import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsEdgeInterval
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusSideHandleIndexedSlotDevelopment

open Set Topology Convexity PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshTriangleBoundary (openSpoke)
open PaperSkeleton.BersDraft.CutTopologyTriangleProjection
open PaperSkeleton.BersDraft.CutMeshEqualityPantsEdgeInterval (edge_homeomorph_vertex)
open TorusTwoHoledCutIndexedCore
open TorusSideHandleAffineCompression TorusSideHandleClosedCorners TorusSideHandleClosedReadout
open TorusSideHandleAffineSlots TorusSideHandleClosedLabels TorusSideHandleClosedIncidence
open TorusSideHandleSlotDevelopment TorusSideHandleLiftedAttaching TorusSideHandleFaceRamps
open scoped UpperHalfPlane

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {A : Collars c} {D : Core A}
variable {k : Fin D.count} {f : ℕ}

def liftedEdge (G : Fin f → C(FaceDomain, D.piece k)) (P : Fin f → TrianglePatch X)
    (a : Fin (Nat.card (EdgeLabel G))) : C(EdgeDomain, ℍ) :=
  nativeSlot (P (edgeRepresentative G a).1) (edgeRepresentative G a).2

/-- The representative slot gives a common lifted edge for all of its
incident slots. The developments use the actual closed attaching maps
and preserve the parameter at every point of the side. -/
theorem exists_indexed_slot_developments (G : Fin f → C(FaceDomain, D.piece k))
    (hi : ∀ q, Function.Injective (G q))
    (P : Fin f → TrianglePatch X) (F : C((D.piece k), X.carrier))
    (hF : ExtendsInverseCompression D k F) (hface : ∀ q, AffineFaceCompression D k (P q) (G q))
    (a : Fin (Nat.card (EdgeLabel G))) :
    let B := liftedEdge G P a
    (∀ t, X.projection (B t) = F (edgeMap G a t)) ∧
    (∀ t ∈ positiveWeights, B t ∈ openSpoke (B (StdSimplex.single 0)) (B (StdSimplex.single 1))) ∧
    ∀ p : Fin f × Fin 3, p ∈ edgeSlots (faceEdge G) a →
      ∃ S : SlotDevelopment X (edgeParameter G hi p.1 p.2)
        (patchCorner (P p.1)) p.2 (B (StdSimplex.single 0)) (B (StdSimplex.single 1)),
        ∀ t, (S.motion : ℍ ≃ᵢ ℍ) (nativeSlot (P p.1) p.2 t) = B (edgeParameter G hi p.1 p.2 t) := by
  let r := edgeRepresentative G a
  let B := liftedEdge G P a
  have hB (t : EdgeDomain) : X.projection (B t) = F (edgeMap G a t) :=
    (readout_eq_projection_patchParam (P r.1) (G r.1) (hface r.1) F hF
      (StdSimplex.map (sideCorner r.2) t)).symm
  refine ⟨hB, fun t ht => nativeSlot_openSpoke (P r.1) r.2 ht, fun p hp => ?_⟩
  let L := nativeSlot (P p.1) p.2
  let E := edgeParameter G hi p.1 p.2
  have ha := (mem_edgeSlots _ _ _).mp hp
  have hproj (t : EdgeDomain) : X.projection (L t) = X.projection (B (E t)) := by
    have hP := (readout_eq_projection_patchParam (P p.1) (G p.1) (hface p.1) F hF
      (StdSimplex.map (sideCorner p.2) t)).symm
    have hside := faceSide G hi p.1 p.2 t
    rw [ha] at hside
    exact hP.trans ((congrArg (fun x : D.piece k => F x) hside).trans (hB (E t)).symm)
  obtain ⟨g, hg⟩ := exists_deck_align_edge_lifts X E L B hproj
  refine ⟨⟨g, fun j => ?_⟩, hg⟩
  rw [← nativeSlot_single (P p.1) p.2 j]
  change (g : ℍ ≃ᵢ ℍ) (L (StdSimplex.single j)) = _
  rw [hg]
  change B (E (StdSimplex.single j)) =
    if endpointNumber E j = 0 then B (StdSimplex.single 0) else B (StdSimplex.single 1)
  obtain ⟨l, hl⟩ := edge_homeomorph_vertex E j
  fin_cases l
  · simp [endpointNumber, hl]
  · simp [endpointNumber, hl, single_one_ne_zero]

end Bolza.TorusSideHandleIndexedSlotDevelopment
