/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4AnnulusTreeCutHalfSlots

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AnnulusTreeCutGapReadout

open Set Topology Convexity
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshDualTree
open PaperSkeleton.BersDraft.CutMeshEqualityPantsDisk PaperSkeleton.BersDraft.CutMeshEqualityPantsEdgeInterval
open PaperSkeleton.BersDraft.CutMeshEqualityPantsTreeMarks
open CutMeshPlanarNormalBridgeParameters CutMeshPlanarNormalEndpoint
open CutMeshPlanarNormalRim CutMeshPlanarNormalRimEndpoints
open G4AnnulusTreeCutHalfSlots

variable {Y : Type} [TopologicalSpace Y] {v e f b : ℕ}
variable {K : CWComplex (univ : Set Y)} {M : SurfaceMesh v e f b} {removed : Finset (Fin e)}
variable {R : CellRealization K M}

private theorem flag_of_halfSlot_endPoint {x y : RimEnd M removed}
    (h : endPoint R y ∈ halfSlot R x) : endPoint R x = endPoint R y := by
  obtain ⟨u, hu, he⟩ := h
  obtain ⟨j, hj⟩ := slot_meeting_rim_end R y x.1 (edgeInterval.symm u) he
  have hparam : u = edgeInterval (StdSimplex.single j) :=
    (edgeInterval.apply_symm_apply u).symm.trans (congrArg edgeInterval hj)
  have hflag : j = x.2 := flag_eq_of_halfParameter (hparam ▸ hu)
  subst j
  have he' := (congrArg (cutSide R removed x.1.val) hj).symm.trans he
  exact he'

/-- Away from the retained midpoints, overlapping half-slots name
the same point of the original tree cut. -/
theorem halfSlot_overlap_off_midpoints (D : DualTree M Finset.univ removed)
    {x y : RimEnd M removed} {z : TreeCut R removed}
    (hx : z ∈ halfSlot R x) (hy : z ∈ halfSlot R y) (hz : z ∉ slotMidpoints R removed) :
    endPoint R x = endPoint R y := by
  have hy' := hy
  obtain ⟨u, hu, hzu⟩ := hx
  obtain ⟨w, hw, hzw⟩ := hy
  change cutSide R removed x.1.val (edgeInterval.symm u) = z at hzu
  change cutSide R removed y.1.val (edgeInterval.symm w) = z at hzw
  have hEnd (u₀ : unitInterval) (j : Fin 2) (he : u₀ = edgeInterval (StdSimplex.single j))
      (hm : u₀ ∈ halfParameter x.2)
      (hz₀ : cutSide R removed x.1.val (edgeInterval.symm u₀) = z) : endPoint R x = z := by
    have hj : j = x.2 := flag_eq_of_halfParameter (he ▸ hm)
    subst j
    rw [he, edgeInterval.symm_apply_apply] at hz₀
    exact hz₀
  by_cases h₀ : u = 0
  · have h := hEnd u 0 (h₀.trans edgeInterval_single_zero.symm) hu hzu
    exact (flag_of_halfSlot_endPoint (x := y) (y := x) (h.symm ▸ hy')).symm
  by_cases h₁ : u = 1
  · have h := hEnd u 1 (h₁.trans edgeInterval_single_one.symm) hu hzu
    exact (flag_of_halfSlot_endPoint (x := y) (y := x) (h.symm ▸ hy')).symm
  have hp : x.1 = y.1 := Subtype.ext
    (cutSide_open_disjoint R x.1.property h₀ h₁ (edgeInterval.symm w) (hzu.trans hzw.symm))
  have hw' : cutSide R removed x.1.val (edgeInterval.symm w) = z := by rw [hp]; exact hzw
  have huw : u = w := edgeInterval.symm.injective
    ((cutSide_closedEmbedding R D x.1.val).injective (hzu.trans hw'.symm))
  have hm : u ≠ edgeInterval midpoint := by
    intro hm
    rw [hm, edgeInterval.symm_apply_apply] at hzu
    exact hz ⟨x.1, hzu⟩
  have hj := flag_eq_of_shared_halfParameter hu (huw.symm ▸ hw) hm
  exact congrArg (endPoint R) (Prod.ext hp hj)

/-- A preconnected piece of the original cut rim avoiding all slot
midpoints can carry only one original endpoint class. -/
theorem treeCut_endpoint_of_preconnected_gap [T2Space (TreeCut R removed)]
    (D : DualTree M Finset.univ removed) {P : Set (TreeCut R removed)}
    (hP : IsPreconnected P) (hRim : P ⊆ retainedRim R removed)
    (hOff : ∀ z ∈ P, z ∉ slotMidpoints R removed)
    {x y : RimEnd M removed} {s t : TreeCut R removed}
    (hs : s ∈ P) (ht : t ∈ P) (hsx : s ∈ halfSlot R x) (hty : t ∈ halfSlot R y) :
    endPoint R x = endPoint R y := by
  classical
  let U := ⋃ k : {k : RimEnd M removed // endPoint R x = endPoint R k}, halfSlot R k.val
  let V := ⋃ k : {k : RimEnd M removed // endPoint R x ≠ endPoint R k}, halfSlot R k.val
  have hsU : s ∈ U := mem_iUnion.mpr ⟨⟨x, rfl⟩, hsx⟩
  have hcover : P ⊆ U ∪ V := by
    intro z hz
    obtain ⟨k, hk⟩ := mem_iUnion.mp (retainedRim_subset_halfSlots R (hRim hz))
    by_cases he : endPoint R x = endPoint R k
    · exact Or.inl (mem_iUnion.mpr ⟨⟨k, he⟩, hk⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨k, he⟩, hk⟩)
  have hdis : P ∩ (U ∩ V) = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro z ⟨hz, hu, hv⟩
    obtain ⟨k, hk⟩ := mem_iUnion.mp hu
    obtain ⟨l, hl⟩ := mem_iUnion.mp hv
    exact l.property (k.property.trans (halfSlot_overlap_off_midpoints D hk hl (hOff z hz)))
  have hU : IsClosed U := isClosed_iUnion_of_finite (fun k => halfSlot_closed R k.val)
  have hV : IsClosed V := isClosed_iUnion_of_finite (fun k => halfSlot_closed R k.val)
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hP U V hU hV hcover hdis with h | h
  · obtain ⟨k, hk⟩ := mem_iUnion.mp (h ht)
    exact k.property.trans (halfSlot_overlap_off_midpoints D hk hty (hOff t ht))
  · have he : s ∈ P ∩ (U ∩ V) := ⟨hs, hsU, h hs⟩
    rw [hdis] at he
    exact (notMem_empty _ he).elim

end Bolza.G4AnnulusTreeCutGapReadout
