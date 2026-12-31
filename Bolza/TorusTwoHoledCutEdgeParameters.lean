/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsEdgeInterval
import Bolza.PaperSkeleton.BersDraft.CutMeshExistSlotReparametrization
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledCutEdgeParameters

open Set Topology Convexity
open PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshEqualityPantsEdgeInterval (edge_homeomorph_vertex)
open PaperSkeleton.BersDraft.CutMeshExistSlotReparametrization (edgePositive_dense)

variable {Y : Type} [TopologicalSpace Y]

theorem closed_edge_range [T2Space Y] (a : C(EdgeDomain, Y)) :
    closure (a '' positiveWeights) = range a := by
  refine le_antisymm (closure_minimal (image_subset_range _ _) (isCompact_range a.continuous).isClosed) ?_
  rintro _ ⟨s, rfl⟩
  exact image_closure_subset_closure_image a.continuous ⟨s, edgePositive_dense s, rfl⟩

private def rangeChart [T2Space Y] (a : C(EdgeDomain, Y)) (ha : Function.Injective a) :
    EdgeDomain ≃ₜ range a :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofInjective a ha) (a.continuous.subtype_mk _)

private theorem rangeChart_val [T2Space Y] (a : C(EdgeDomain, Y)) (ha : Function.Injective a)
    (s : EdgeDomain) : (rangeChart a ha s).val = a s := rfl

/-- If two embedded slots have the same open image, they have one closed
edge and their original interval parameters differ by a homeomorphism. -/
theorem exists_edge_parameter [T2Space Y] (a b : C(EdgeDomain, Y))
    (ha : Function.Injective a) (hb : Function.Injective b)
    (he : a '' positiveWeights = b '' positiveWeights) :
    ∃ E : EdgeDomain ≃ₜ EdgeDomain, ∀ s, a s = b (E s) := by
  have hr : range a = range b := by rw [← closed_edge_range a, ← closed_edge_range b, he]
  let T := (rangeChart a ha).trans (Homeomorph.setCongr hr)
  let E := T.trans (rangeChart b hb).symm
  refine ⟨E, fun s => ?_⟩
  have hs := congrArg Subtype.val ((rangeChart b hb).apply_symm_apply (T s))
  change (rangeChart b hb (E s)).val = (rangeChart a ha s).val at hs
  exact ((rangeChart_val b hb _).symm.trans (hs.trans (rangeChart_val a ha s))).symm

private theorem endpoint_image_subset (a b : C(EdgeDomain, Y)) (E : EdgeDomain ≃ₜ EdgeDomain)
    (h : ∀ t, a t = b (E t)) :
    ({a (StdSimplex.single 0), a (StdSimplex.single 1)} : Set Y) ⊆
      {b (StdSimplex.single 0), b (StdSimplex.single 1)} := by
  intro y hy
  obtain ⟨i, rfl⟩ : ∃ i : Fin 2, a (StdSimplex.single i) = y := by
    rcases mem_insert_iff.mp hy with he | he
    · exact ⟨0, he.symm⟩
    · exact ⟨1, (mem_singleton_iff.mp he).symm⟩
  obtain ⟨j, hj⟩ := edge_homeomorph_vertex E i
  rw [h (StdSimplex.single i), hj]
  fin_cases j <;> simp

theorem endpoints_eq_of_parameter (a b : C(EdgeDomain, Y)) (E : EdgeDomain ≃ₜ EdgeDomain)
    (h : ∀ t, a t = b (E t)) :
    s(a (StdSimplex.single 0), a (StdSimplex.single 1)) =
      s(b (StdSimplex.single 0), b (StdSimplex.single 1)) := by
  apply Sym2.eq_iff.mpr
  apply Set.pair_eq_pair_iff.mp
  refine le_antisymm (endpoint_image_subset a b E h) (endpoint_image_subset b a E.symm ?_)
  intro t
  rw [h (E.symm t), E.apply_symm_apply]

end Bolza.TorusTwoHoledCutEdgeParameters
