/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PeakTriple.SectorRim
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PeakTriple.CutRim

open Set Function AnnularCut AnnularHull AnnularJordan SectorRim TauCeti
open Bolza.PaperSkeleton.MetricPants.PlanarCrosscutExhaustion.Domain
open Bolza.PaperSkeleton.MetricPants.PlanarCrosscutExhaustion.Inputs

def vertex (P : Cut) : Fin 4 → ℂ := ![P.x₀, P.y₀, P.y₁, P.x₁]

/-- Every sector uses the same two bank paths with the same directions. -/
def edge (P : Cut) (i s : Bool) (j : Fin 4) (t : unitInterval) : ℂ :=
  (![P.outerArcs.arc s t, P.second.path.symm t, (P.innerArcs.arc (rimChoice i s)).symm t,
    P.first.path.symm t] : Fin 4 → ℂ) j

private theorem edge_start (P : Cut) (i s : Bool) (j : Fin 4) : edge P i s j 0 = vertex P j := by
  fin_cases j
  · exact (P.outerArcs.arc s).source
  · exact P.second.path.symm.source
  · exact (P.innerArcs.arc (rimChoice i s)).symm.source
  · exact P.first.path.symm.source

private theorem edge_finish (P : Cut) (i s : Bool) (j : Fin 4) : edge P i s j 1 = vertex P (j + 1) := by
  fin_cases j
  · exact (P.outerArcs.arc s).target
  · exact P.second.path.symm.target
  · exact (P.innerArcs.arc (rimChoice i s)).symm.target
  · exact P.first.path.symm.target

private theorem vertices_injective (P : Cut) : Injective (vertex P) := by
  have h₀ : P.x₀ ≠ P.y₀ := fun h =>
    Set.disjoint_left.mp P.disjoint P.first.path.source_mem_range (h.symm ▸ P.second.path.target_mem_range)
  have h₁ : P.x₁ ≠ P.y₁ := fun h =>
    Set.disjoint_left.mp P.disjoint P.first.path.target_mem_range (h.symm ▸ P.second.path.source_mem_range)
  have hn {a b : ℂ} (ha : a ∈ P.outer) (hb : b ∈ P.inner) : a ≠ b :=
    fun h => Set.disjoint_left.mp (rims_disjoint P) ha (h.symm ▸ hb)
  have h02 := hn P.outerArcs.source_mem P.innerArcs.target_mem
  have h03 := hn P.outerArcs.source_mem P.innerArcs.source_mem
  have h12 := hn P.outerArcs.target_mem P.innerArcs.target_mem
  have h13 := hn P.outerArcs.target_mem P.innerArcs.source_mem
  intro a b h
  fin_cases a <;> fin_cases b
  all_goals
    first | rfl | exact (h₀ h).elim | exact (h₁ h).elim | exact (h02 h).elim |
      exact (h03 h).elim | exact (h12 h).elim | exact (h13 h).elim |
      exact (h₀ h.symm).elim | exact (h₁ h.symm).elim | exact (h02 h.symm).elim |
      exact (h03 h.symm).elim | exact (h12 h.symm).elim | exact (h13 h.symm).elim

private theorem edge_inj (P : Cut) (i s : Bool) (j : Fin 4) : Injective (edge P i s j) := by
  fin_cases j
  · exact P.outerArcs.injective s
  · exact P.second.injective.comp unitInterval.symm_involutive.injective
  · exact (P.innerArcs.injective (rimChoice i s)).comp unitInterval.symm_involutive.injective
  · exact P.first.injective.comp unitInterval.symm_involutive.injective

private theorem edge_cont (P : Cut) (i s : Bool) (j : Fin 4) : Continuous (edge P i s j) := by
  fin_cases j
  · exact (P.outerArcs.arc s).continuous
  · exact P.second.path.symm.continuous
  · exact (P.innerArcs.arc (rimChoice i s)).symm.continuous
  · exact P.first.path.symm.continuous

private theorem edge_mem (P : Cut) (i s : Bool) (j : Fin 4) (t : unitInterval) :
    edge P i s j t ∈ sectorRim P i s := by
  fin_cases j
  · exact Or.inr (mem_range_self t)
  · exact Or.inl (Or.inl (Or.inr (mem_range_self (unitInterval.symm t))))
  · exact Or.inl (Or.inr (mem_range_self (unitInterval.symm t)))
  · exact Or.inl (Or.inl (Or.inl (mem_range_self (unitInterval.symm t))))

private theorem edge_cover (P : Cut) (i s : Bool) (z : ℂ) (hz : z ∈ sectorRim P i s) :
    ∃ j t, edge P i s j t = z := by
  rcases hz with ((⟨t, ht⟩ | ⟨t, ht⟩) | ⟨t, ht⟩) | ⟨t, ht⟩
  · refine ⟨3, unitInterval.symm t, ?_⟩
    change P.first.path (unitInterval.symm (unitInterval.symm t)) = z
    rw [unitInterval.symm_symm, ht]
  · refine ⟨1, unitInterval.symm t, ?_⟩
    change P.second.path (unitInterval.symm (unitInterval.symm t)) = z
    rw [unitInterval.symm_symm, ht]
  · refine ⟨2, unitInterval.symm t, ?_⟩
    change (P.innerArcs.arc (rimChoice i s)) (unitInterval.symm (unitInterval.symm t)) = z
    rw [unitInterval.symm_symm, ht]
  · exact ⟨0, t, ht⟩

private theorem edge_contact (P : Cut) (i s : Bool) {a b : Fin 4} {t u : unitInterval}
    (hne : a ≠ b) (he : edge P i s a t = edge P i s b u) : t = 0 ∨ t = 1 := by
  let I := P.innerArcs.arc (rimChoice i s)
  let O := P.outerArcs.arc s
  let A := P.first.path
  let B := P.second.path
  have hR : Disjoint P.outer P.inner := rims_disjoint P
  have hA₀ : range A ∩ P.outer = {P.x₀} := P.first.inter_source
    (Set.disjoint_left.mpr fun _ hz ho => hz.1.2 ho) P.outerArcs.source_mem
    (hR.notMem_of_mem_right P.innerArcs.source_mem)
  have hA₁ : range A ∩ P.inner = {P.x₁} := P.first.inter_target
    (Set.disjoint_left.mpr fun _ hz hi => hz.2 (subset_filledHull hi))
    (hR.notMem_of_mem_left P.outerArcs.source_mem) P.innerArcs.source_mem
  have hB₀ : range B ∩ P.outer = {P.y₀} := P.second.inter_target
    (Set.disjoint_left.mpr fun _ hz ho => hz.1.2 ho)
    (hR.notMem_of_mem_right P.innerArcs.target_mem) P.outerArcs.target_mem
  have hB₁ : range B ∩ P.inner = {P.y₁} := P.second.inter_source
    (Set.disjoint_left.mpr fun _ hz hi => hz.2 (subset_filledHull hi)) P.innerArcs.target_mem
    (hR.notMem_of_mem_left P.outerArcs.target_mem)
  have ho (v : unitInterval) : O v ∈ P.outer := P.outerArcs.range_subset s (mem_range_self v)
  have hi (v : unitInterval) : I.symm v ∈ P.inner :=
    P.innerArcs.range_subset (rimChoice i s) (mem_range_self (unitInterval.symm v))
  have ha (v : unitInterval) : A.symm v ∈ range A := mem_range_self (unitInterval.symm v)
  have hb (v : unitInterval) : B.symm v ∈ range B := mem_range_self (unitInterval.symm v)
  have at_start {j : Fin 4} (h : edge P i s j t = vertex P j) : t = 0 ∨ t = 1 :=
    Or.inl (edge_inj P i s j (h.trans (edge_start P i s j).symm))
  have at_finish {j : Fin 4} (h : edge P i s j t = vertex P (j + 1)) : t = 0 ∨ t = 1 :=
    Or.inr (edge_inj P i s j (h.trans (edge_finish P i s j).symm))
  fin_cases a <;> fin_cases b <;> try exact (hne rfl).elim
  · change O t = B.symm u at he
    exact at_finish (j := 0) (mem_singleton_iff.mp (hB₀ ▸ ⟨he.symm ▸ hb u, ho t⟩ : O t ∈ {P.y₀}))
  · change O t = I.symm u at he
    exact (Set.disjoint_left.mp hR (ho t) (he.symm ▸ hi u)).elim
  · change O t = A.symm u at he
    exact at_start (j := 0) (mem_singleton_iff.mp (hA₀ ▸ ⟨he.symm ▸ ha u, ho t⟩ : O t ∈ {P.x₀}))
  · change B.symm t = O u at he
    exact at_start (j := 1) (mem_singleton_iff.mp (hB₀ ▸ ⟨hb t, he.symm ▸ ho u⟩ : B.symm t ∈ {P.y₀}))
  · change B.symm t = I.symm u at he
    exact at_finish (j := 1) (mem_singleton_iff.mp (hB₁ ▸ ⟨hb t, he.symm ▸ hi u⟩ : B.symm t ∈ {P.y₁}))
  · change B.symm t = A.symm u at he
    exact (Set.disjoint_left.mp P.disjoint (he.symm ▸ ha u) (hb t)).elim
  · change I.symm t = O u at he
    exact (Set.disjoint_left.mp hR (he.symm ▸ ho u) (hi t)).elim
  · change I.symm t = B.symm u at he
    exact at_start (j := 2) (mem_singleton_iff.mp (hB₁ ▸ ⟨he.symm ▸ hb u, hi t⟩ : I.symm t ∈ {P.y₁}))
  · change I.symm t = A.symm u at he
    exact at_finish (j := 2) (mem_singleton_iff.mp (hA₁ ▸ ⟨he.symm ▸ ha u, hi t⟩ : I.symm t ∈ {P.x₁}))
  · change A.symm t = O u at he
    exact at_finish (j := 3) (mem_singleton_iff.mp (hA₀ ▸ ⟨ha t, he.symm ▸ ho u⟩ : A.symm t ∈ {P.x₀}))
  · change A.symm t = B.symm u at he
    exact (Set.disjoint_left.mp P.disjoint (ha t) (he.symm ▸ hb u)).elim
  · change A.symm t = I.symm u at he
    exact at_start (j := 3) (mem_singleton_iff.mp (hA₁ ▸ ⟨ha t, he.symm ▸ hi u⟩ : A.symm t ∈ {P.x₁}))

@[no_expose] def marking (P : Cut) (i s : Bool) : Marking (sectorRim P i s) :=
  of_ambient (vertex P) (edge P i s) (fun j => edge_start P i s j ▸ edge_mem P i s j 0)
    (edge_mem P i s) (edge_start P i s) (edge_finish P i s) (vertices_injective P)
    (edge_inj P i s) (edge_cont P i s) (edge_cover P i s) (edge_contact P i s)

private theorem marking_val_local (P : Cut) (i s : Bool) (j : Fin 4) (t : unitInterval) :
    ((marking P i s).edge j t).val = edge P i s j t := rfl

theorem marking_val (P : Cut) (i s : Bool) (j : Fin 4) (t : unitInterval) :
    ((marking P i s).edge j t).val = edge P i s j t := marking_val_local P i s j t

theorem edge_on_rim (P : Cut) (i s : Bool) (j : Fin 4) (t : unitInterval) :
    edge P i s j t ∈ sectorRim P i s := edge_mem P i s j t

end Bolza.PeakTriple.CutRim
