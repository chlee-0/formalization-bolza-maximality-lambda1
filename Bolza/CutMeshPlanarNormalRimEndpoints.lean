/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalEndpoint
public import Bolza.CutMeshPlanarNormalBridgeRim
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsRoundRim
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsTreeMarks

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalRimEndpoints

open Set Metric Topology Convexity
open ThinPartFermi (Plane)
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshDualTree
open PaperSkeleton.BersDraft.CutMeshEqualityPantsDisk PaperSkeleton.BersDraft.CutMeshEqualityPantsArcAttachment
open PaperSkeleton.BersDraft.CutMeshEqualityPantsEdgeInterval
open PaperSkeleton.BersDraft.CutMeshEqualityPantsMarkedTransport
open PaperSkeleton.BersDraft.CutMeshEqualityPantsRoundRim
open PaperSkeleton.BersDraft.CutMeshEqualityPantsTreeMarks
open CutMeshPlanarNormalRim CutMeshPlanarNormalEndpoint CutMeshPlanarNormalBridgeRim

variable {Y : Type} [TopologicalSpace Y] {v e f b : ℕ}
variable {K : CWComplex (univ : Set Y)} {M : SurfaceMesh v e f b} {removed : Finset (Fin e)}

/-- Contact with a rim endpoint can occur only at an endpoint of the receiving slot. -/
theorem slot_meeting_rim_end (R : CellRealization K M) (x : RimEnd M removed)
    (p : RetainedSlot M removed) (t : EdgeDomain) (h : cutSide R removed p.val t = endPoint R x) :
    ∃ j : Fin 2, t = StdSimplex.single j := by
  have hv := congrArg (cutPoint R removed) h
  rw [cutPoint_cutSide, endPoint_value] at hv
  exact parameter_is_endpoint_of_vertex R hv

/-- A retained side occurrence with values in the marked disk rim. -/
def rimSlot (R : CellRealization K M) (E : TreeCut R removed ≃ₜ Disk)
    (hE : ∀ x : TreeCut R removed, (E x).val ∈ sphere (0 : Plane) 1 ↔ x ∈ retainedRim R removed)
    (p : RetainedSlot M removed) (t : EdgeDomain) : Rim :=
  ⟨(E (cutSide R removed p.val t)).val, (hE _).mpr ⟨p.val, p.property, t, rfl⟩⟩

theorem rimSlot_continuous (R : CellRealization K M) (E : TreeCut R removed ≃ₜ Disk)
    (hE : ∀ x : TreeCut R removed, (E x).val ∈ sphere (0 : Plane) 1 ↔ x ∈ retainedRim R removed)
    (p : RetainedSlot M removed) : Continuous (rimSlot R E hE p) := by
  have h : Continuous (fun t : EdgeDomain => (E (cutSide R removed p.val t)).val) :=
    continuous_subtypeVal.comp (E.continuous.comp (cutSide_continuous R removed p.val))
  exact h.subtype_mk _

theorem rimSlot_injective (R : CellRealization K M) (D : DualTree M Finset.univ removed)
    (E : TreeCut R removed ≃ₜ Disk)
    (hE : ∀ x : TreeCut R removed, (E x).val ∈ sphere (0 : Plane) 1 ↔ x ∈ retainedRim R removed)
    (p : RetainedSlot M removed) : Function.Injective (rimSlot R E hE p) := by
  intro u t h
  exact (cutSide_closedEmbedding R D p.val).isEmbedding.injective
    (E.injective (Subtype.ext (congrArg (fun z : Rim => z.val) h)))

/-- The complement of a slot's open arc is the second closed arc between
its endpoint occurrences. Both arcs retain those endpoints. -/
theorem exists_complementary_slot_arc (R : CellRealization K M) (D : DualTree M Finset.univ removed)
    (E : TreeCut R removed ≃ₜ Disk)
    (hE : ∀ x : TreeCut R removed, (E x).val ∈ sphere (0 : Plane) 1 ↔ x ∈ retainedRim R removed)
    (p : RetainedSlot M removed) :
    ∃ r : Path (rimSlot R E hE p (StdSimplex.single 0)) (rimSlot R E hE p (StdSimplex.single 1)),
      Function.Injective r ∧ range (rimSlot R E hE p) ∪ range r = univ ∧
        range (rimSlot R E hE p) ∩ range r =
          {rimSlot R E hE p (StdSimplex.single 0), rimSlot R E hE p (StdSimplex.single 1)} := by
  let f := rimSlot R E hE p
  let a : Path (f (StdSimplex.single 0)) (f (StdSimplex.single 1)) := {
    toFun := fun t => f (edgeInterval.symm t)
    continuous_toFun := (rimSlot_continuous R E hE p).comp edgeInterval.symm.continuous
    source' := by
      change f (edgeInterval.symm 0) = f (StdSimplex.single 0)
      rw [← edgeInterval_single_zero, edgeInterval.symm_apply_apply]
    target' := by
      change f (edgeInterval.symm 1) = f (StdSimplex.single 1)
      rw [← edgeInterval_single_one, edgeInterval.symm_apply_apply] }
  have ha : Function.Injective a := (rimSlot_injective R D E hE p).comp edgeInterval.symm.injective
  have hr : range (a : unitInterval → Rim) = range f := by
    ext z
    constructor
    · rintro ⟨t, h⟩
      exact ⟨edgeInterval.symm t, h⟩
    · rintro ⟨t, h⟩
      refine ⟨edgeInterval t, ?_⟩
      change f (edgeInterval.symm (edgeInterval t)) = z
      rw [edgeInterval.symm_apply_apply]
      exact h
  obtain ⟨r, hi, hc, hm⟩ := exists_complementary_rim_arc a ha
  rw [hr] at hc hm
  exact ⟨r, hi, hc, hm⟩

end Bolza.CutMeshPlanarNormalRimEndpoints
