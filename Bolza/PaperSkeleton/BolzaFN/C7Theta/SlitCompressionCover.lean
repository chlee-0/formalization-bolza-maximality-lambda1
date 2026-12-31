/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitBankClosure
import Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitCapInterior
import Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitSideTruncation
import Mathlib.Tactic.NormNum

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitCompressionCover

open Set Topology
open GluedCurve (Space)
open BranchMarks (quotientMap)
open SlitSideSets (Trivialization uncutPreimage side side_open)
open SlitCapComplement (capComplement capComplement_subset_uncut)
open SlitSphericalCaps (height cap caps_disjoint cap_closed)
open SlitIndexedCap (lifted)
open SlitBankClosure (capSide outerLevel innerLevel trimmedCap)
open SlitSideTruncation (truncatedSide)

def core (E : Trivialization) (b : Bool) : Set Space :=
  closure (side E b) ∩ quotientMap ⁻¹' capComplement outerLevel

def source (E : Trivialization) (b : Bool) : Option (Fin 3) → Set Space
  | none => core E b
  | some i => capSide E b outerLevel i

def target (E : Trivialization) (b : Bool) : Option (Fin 3) → Set Space
  | none => core E b
  | some i => trimmedCap E b i

private theorem outer_lt_one : outerLevel < 1 := by norm_num
private theorem inner_lt_one : innerLevel < 1 := by norm_num
private theorem levels_le : outerLevel ≤ innerLevel := by norm_num

private theorem capComplement_levels {d : ℝ} (hd : 3 / 4 ≤ d) (h₁ : d < 1) (x : Space) :
    quotientMap x ∈ capComplement d ↔ ∀ i, height i (quotientMap x) ≤ d := by
  simp only [capComplement, mem_compl_iff, mem_iUnion, not_exists,
    SlitCapInterior.mem_interior_iff hd h₁, not_lt]

private theorem mem_side_of_mem_capComplement (E : Trivialization)
    (hE : ∀ p : uncutPreimage, (E p).1.val = quotientMap p.val)
    (b : Bool) {d : ℝ} (hd : d < 1) {x : Space}
    (hcl : x ∈ closure (side E b)) (hx : quotientMap x ∈ capComplement d) : x ∈ side E b := by
  by_contra hs
  have hf : x ∈ frontier (side E b) :=
    (congrArg (fun s : Set Space => x ∈ s) (side_open E b).frontier_eq).mpr ⟨hcl, hs⟩
  rw [SlitFrontiers.side_frontier E hE b] at hf
  obtain ⟨i, hi⟩ := mem_iUnion.mp hf
  exact (capComplement_subset_uncut hd hx) (mem_iUnion.mpr ⟨i, hi⟩)

theorem core_height {E : Trivialization} {b : Bool} {x : Space}
    (hx : x ∈ core E b) (i : Fin 3) : height i (quotientMap x) ≤ outerLevel :=
  (capComplement_levels le_rfl outer_lt_one x).mp hx.2 i

theorem source_subset (E : Trivialization) (b : Bool) (j : Option (Fin 3)) :
    source E b j ⊆ closure (side E b) := by
  cases j
  · exact fun _ hx => hx.1
  · exact fun _ hx => hx.1

theorem source_covers (E : Trivialization) (b : Bool)
    (x : closure (side E b)) : ∃ j, x.val ∈ source E b j := by
  classical
  by_cases hx : quotientMap x.val ∈ capComplement outerLevel
  · exact ⟨none, x.property, hx⟩
  · have hi : quotientMap x.val ∈ ⋃ i, interior (cap outerLevel i) := not_not.mp hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hi
    have hcap : quotientMap x.val ∈ cap outerLevel i := interior_subset hi
    have hlift : x.val ∈ lifted outerLevel i := hcap
    exact ⟨some i, x.property, hlift⟩

private theorem trimmed_mem_complement {E : Trivialization} {b : Bool} {i : Fin 3}
    {x : Space} (hx : x ∈ trimmedCap E b i) : quotientMap x ∈ capComplement innerLevel := by
  apply (capComplement_levels levels_le inner_lt_one x).mpr
  intro j
  by_cases he : i = j
  · subst j
    exact hx.2
  · apply le_of_not_gt
    intro hj
    exact disjoint_left.mp (caps_disjoint (le_rfl : 3 / 4 ≤ outerLevel) he) hx.1.2
      (levels_le.trans hj.le)

theorem target_subset (E : Trivialization)
    (hE : ∀ p : uncutPreimage, (E p).1.val = quotientMap p.val)
    (b : Bool) (j : Option (Fin 3)) : target E b j ⊆ truncatedSide E b innerLevel := by
  cases j with
  | none =>
    intro x hx
    have hcore : x ∈ core E b := hx
    have hq := (capComplement_levels levels_le inner_lt_one x).mpr
      (fun i => (core_height hcore i).trans levels_le)
    exact ⟨mem_side_of_mem_capComplement E hE b inner_lt_one hcore.1 hq, hq⟩
  | some i =>
    intro x hx
    have htrim : x ∈ trimmedCap E b i := hx
    have hq := trimmed_mem_complement htrim
    exact ⟨mem_side_of_mem_capComplement E hE b inner_lt_one htrim.1.1 hq, hq⟩

theorem target_covers (E : Trivialization) (b : Bool)
    (x : truncatedSide E b innerLevel) : ∃ j, x.val ∈ target E b j := by
  have hcl : x.val ∈ closure (side E b) := subset_closure x.property.1
  obtain ⟨j, hj⟩ := source_covers E b ⟨x.val, hcl⟩
  cases j with
  | none => exact ⟨none, hj⟩
  | some i =>
    exact ⟨some i, hj, (capComplement_levels levels_le inner_lt_one x.val).mp x.property.2 i⟩

private theorem core_closed (E : Trivialization) (b : Bool) : IsClosed (core E b) := by
  have ho : IsOpen (⋃ i : Fin 3, interior (cap outerLevel i)) :=
    isOpen_iUnion (fun _ => isOpen_interior)
  have hQ : Continuous (quotientMap : Space → SphereMarking.Sphere) :=
    SphereMarking.surface_continuous
  exact isClosed_closure.inter (ho.isClosed_compl.preimage hQ)

private theorem sideCap_closed (E : Trivialization) (b : Bool) (i : Fin 3) :
    IsClosed (capSide E b outerLevel i) :=
  isClosed_closure.inter ((cap_closed outerLevel i).preimage SphereMarking.surface_continuous)

theorem source_closed (E : Trivialization) (b : Bool) (j : Option (Fin 3)) :
    IsClosed (source E b j) := by
  cases j with
  | none => exact core_closed E b
  | some i => exact sideCap_closed E b i

theorem target_closed (E : Trivialization) (b : Bool) (j : Option (Fin 3)) :
    IsClosed (target E b j) := by
  cases j with
  | none => exact core_closed E b
  | some i =>
    exact (sideCap_closed E b i).inter
      (isClosed_le ((SlitCapInterior.height_continuous i).comp SphereMarking.surface_continuous)
        continuous_const)

end Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitCompressionCover
