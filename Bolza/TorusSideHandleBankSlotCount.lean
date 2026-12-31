/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusSideHandleIndexedSlotSeparation
public import Bolza.PaperSkeleton.BersDraft.CutMeshExistSlotHeight
import Bolza.TorusSideHandleDevelopedFaceLocal
import Bolza.TorusSideHandleDevelopedSlotCounts
import Bolza.ThinPartTriangleDirections
import Bolza.PaperSkeleton.ClosedGeodesicsLoops
import Mathlib.Order.Filter.Finite

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusSideHandleBankSlotCount

open Set Filter Topology Convexity PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.ClosedGeodesicsLoops (projection_invariant)
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutTopologyTriangleProjection
open PaperSkeleton.BersDraft.CutMeshExistSlotHeight PaperSkeleton.BersDraft.CutMeshExistSlotHalves
open ThinPartFanTriangles ThinPartTriangleSquare ThinPartNativeHalfspaces
open ThinPartTriangleDirections (determinant_vertices)
open TorusTwoHoledCutIndexedCore
open TorusSideHandleAffineCompression TorusSideHandleClosedReadout TorusSideHandleClosedCorners
open TorusSideHandleAffineSlots TorusSideHandleClosedLabels TorusSideHandleClosedIncidence
open TorusSideHandleSlotDevelopment TorusSideHandleIndexedSlotDevelopment
open TorusSideHandleIndexedSlotSeparation TorusSideHandleClosedTriangleDevelopment
open TorusSideHandleDevelopedFaceLocal TorusSideHandleDevelopedSlotCounts
open scoped UpperHalfPlane

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {A : Collars c} {D : Core A}
variable {k : Fin D.count} {f : ℕ}

/-- The bank count follows from a single inward-side germ for the cut
readout at the marked edge point. The cut neighborhood is shared by
the incident faces, which develop along the actual representative edge. -/
theorem indexed_bank_slot_count (G : Fin f → C(FaceDomain, D.piece k))
    (hi : ∀ q, Function.Injective (G q)) (P : Fin f → TrianglePatch X)
    (F : C((D.piece k), X.carrier)) (hF : ExtendsInverseCompression D k F)
    (hface : ∀ q, AffineFaceCompression D k (P q) (G q))
    (hff : Pairwise fun q r => Disjoint (G q '' positiveWeights) (G r '' positiveWeights))
    (a : Fin (Nat.card (EdgeLabel G))) {s : EdgeDomain} (hs : s ∈ positiveWeights)
    {V : Set (D.piece k)} (hV : IsOpen V) (hm : edgeMap G a s ∈ V) (b : Bool)
    (hside : ∀ᶠ u in 𝓝 (liftedEdge G P a s), ∀ z ∈ V, F z = X.projection u →
      u ∈ closedHalf (edgeHeight (liftedEdge G P a (StdSimplex.single 0))
        (liftedEdge G P a (StdSimplex.single 1)) ∘ coordinates) b) :
    Nat.card (↥(edgeSlots (faceEdge G) a)) = 1 := by
  classical
  let B := liftedEdge G P a
  obtain ⟨_, hopen, hdevelop⟩ := exists_indexed_slot_developments G hi P F hF hface a
  let I := ↥(edgeSlots (faceEdge G) a)
  choose S hS using fun i : I => hdevelop i.val i.property
  let x := B (StdSimplex.single 0)
  let y := B (StdSimplex.single 1)
  let w := B s
  let r := edgeRepresentative G a
  have hr := (mem_edgeSlots_iff_openSlot G a r).mpr (openSlot_edgeRepresentative G a)
  letI slotNonempty : Nonempty I := ⟨⟨r, hr⟩⟩
  have hdet (i : I) : determinant x y (S i).apex ≠ 0 :=
    ((S i).sign_from_edge (patchCorner_nondegenerate (P i.val.1))).1
  have hne : x ≠ y := (determinant_vertices _ _ _ (hdet ⟨r, hr⟩)).1
  have hdis : Pairwise fun i j : I =>
      Disjoint (interior (triangle x y (S i).apex)) (interior (triangle x y (S j).apex)) :=
    fun i j hn => disjoint_indexed_slot_interiors P (disjoint_patches_of_open_faces G P hface hff)
      (p := i.val) (q := j.val) (fun he => hn (Subtype.ext he)) (S i) (S j)
  have hnear (i : I) : ∀ᶠ u in 𝓝 w, u ∈ triangle x y (S i).apex →
      ∃ t, G i.val.1 t ∈ V ∧ (S i).motion.val (patchParam (P i.val.1) t) = u := by
    let p := i.val
    let E := edgeParameter G hi p.1 p.2
    let t := E.symm s
    have ha : faceEdge G p.1 p.2 = a := (mem_edgeSlots _ _ _).mp i.property
    have hmap : G p.1 (StdSimplex.map (sideCorner p.2) t) = edgeMap G a s := by
      have he := faceSide G hi p.1 p.2 t
      change _ = edgeMap G (faceEdge G p.1 p.2) (E t) at he
      rwa [ha, E.apply_symm_apply s] at he
    have hmark : (S i).motion.val (patchParam (P p.1) (StdSimplex.map (sideCorner p.2) t)) = w :=
      (hS i t).trans (congrArg (fun u : EdgeDomain => B u) (E.apply_symm_apply s))
    have H := eventually_developed_face_parameter_near (P p.1) (G p.1) (S i).motion.val
      (StdSimplex.map (sideCorner p.2) t) hV (hmap.symm ▸ hm)
    rw [hmark] at H
    filter_upwards [H] with u h hu
    apply h
    rw [← triangle_patchCorners (P p.1), slot_closed_triangle_eq (S i) (patchCorner_nondegenerate (P p.1))]
    exact hu
  apply developed_bank_slot_count hne (hopen s hs) (fun i : I => (S i).apex) hdet hdis b
  filter_upwards [hside, Filter.eventually_all.mpr hnear] with u hu hlocal i hiu
  obtain ⟨t, ht, he⟩ := hlocal i hiu
  apply hu _ ht
  exact (readout_eq_projection_patchParam (P i.val.1) (G i.val.1) (hface i.val.1) F hF t).trans
    ((projection_invariant X (S i).motion (patchParam (P i.val.1) t)).symm.trans (congrArg X.projection he))

end Bolza.TorusSideHandleBankSlotCount
