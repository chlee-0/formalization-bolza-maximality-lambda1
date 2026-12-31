/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutNumberedAttaching
public import Bolza.TorusTwoHoledCutBankCoordinates
public import Bolza.PaperSkeleton.BersDraft.CutMeshExistPeriodGaps
import all Bolza.PaperSkeleton.BersDraft.CutMeshExistRefinedSignedCycles
import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsEdgeInterval
import Bolza.PaperSkeleton.BersDraft.CutMeshExistOpenPartition
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledCutBankCycles

open Set Topology Convexity PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft
open CutMeshBase CutMeshCellRealization CutMeshExistPeriodMarks CutMeshExistPeriodGaps
open CutMeshEqualityPantsEdgeInterval (edge_positive_or_vertex)
open CutMeshExistRefinedSignedCycles (ends_eq_of_same_arcs)
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutBankCoordinates
open TorusTwoHoledCutSimplexLabels TorusTwoHoledCutEdgeParameters TorusTwoHoledCutNumberedAttaching

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {A : Collars c}
variable {D : Core A} {k : Fin D.count} {f : ℕ} {face : Fin f → C(FaceDomain, D.piece k)}

/-- Geometric input for one signed bank. The marks are numbered vertices
and the gaps are exactly the open images of numbered mesh edges. -/
structure BankGaps (N : Numbering face) (q : Fin n × Bool) where
  marks : Set UnitAddCircle
  period : PeriodMarks marks
  vertex : Fin (period.length + 1) → Fin N.v
  edge : Fin (period.length + 1) → Fin N.e
  vertexPoint_eq : ∀ i, (vertexPoint N (vertex i)).val = bankPoint A q (period.point i : UnitAddCircle)
  gap_eq : ∀ i, ((fun t : EdgeDomain => (edgeMap N (edge i) t).val) '' positiveWeights) =
    bankPoint A q '' gap period i

private theorem slot_closed_union {Y : Type} [TopologicalSpace Y] (F : C(EdgeDomain, Y)) :
    range F = F '' positiveWeights ∪ {F (StdSimplex.single 0), F (StdSimplex.single 1)} := by
  apply le_antisymm ?_ (union_subset (image_subset_range _ _)
    (pair_subset (mem_range_self _) (mem_range_self _)))
  rintro _ ⟨t, rfl⟩
  rcases edge_positive_or_vertex t with ht | ⟨i, rfl⟩
  · exact Or.inl (mem_image_of_mem F ht)
  · exact Or.inr (by fin_cases i <;> simp)

private theorem slot_open_disjoint_ends {Y : Type} [TopologicalSpace Y]
    (F : C(EdgeDomain, Y)) (hF : Function.Injective F) :
    Disjoint (F '' positiveWeights) {F (StdSimplex.single 0), F (StdSimplex.single 1)} := by
  apply disjoint_left.mpr
  rintro _ ⟨t, ht, rfl⟩ hp
  rcases mem_insert_iff.mp hp with hp | hp
  · have h : t = StdSimplex.single 0 := hF hp
    subst t
    have hh := ht 1
    norm_num [StdSimplex.weights_single, Finsupp.single_apply] at hh
  · have h : t = StdSimplex.single 1 := hF (mem_singleton_iff.mp hp)
    subst t
    have hh := ht 0
    norm_num [StdSimplex.weights_single, Finsupp.single_apply] at hh

private theorem bank_gap_closed {S : Set UnitAddCircle} (M : PeriodMarks S) (q : Fin n × Bool)
    (i : Fin (M.length + 1)) :
    closure (bankPoint A q '' gap M i) = (fun t : ℝ => bankPoint A q (t : UnitAddCircle)) ''
      Icc (M.cuts i.castSucc) (M.cuts i.succ) := by
  have hc : IsCompact (closure (gap M i)) := by
    rw [gap_closure_eq]
    exact isCompact_Icc.image (AddCircle.continuous_mk' (1 : ℝ))
  have he : closure (bankPoint A q '' gap M i) = bankPoint A q '' closure (gap M i) :=
    le_antisymm (closure_minimal (image_mono subset_closure)
      (hc.image (bankPoint_continuous A q)).isClosed)
      (image_closure_subset_closure_image (bankPoint_continuous A q))
  rw [he, gap_closure_eq, image_image] <;> rfl

private theorem bank_gap_disjoint_ends {S : Set UnitAddCircle} (M : PeriodMarks S) (q : Fin n × Bool)
    (i : Fin (M.length + 1)) : Disjoint (bankPoint A q '' gap M i)
      {bankPoint A q (M.cuts i.castSucc : UnitAddCircle), bankPoint A q (M.cuts i.succ : UnitAddCircle)} := by
  obtain ⟨hl, hr⟩ := gap_ends_mem_marks M i
  apply disjoint_left.mpr
  rintro _ ⟨θ, hθ, rfl⟩ hp
  have hnot : θ ∉ S := by
    have h : θ ∈ ⋃ j, gap M j := mem_iUnion.mpr ⟨i, hθ⟩
    rwa [iUnion_gap] at h
  rcases mem_insert_iff.mp hp with h | h
  · exact hnot ((bankPoint_injective A q h).symm ▸ hl)
  · exact hnot ((bankPoint_injective A q (mem_singleton_iff.mp h)).symm ▸ hr)

private theorem closed_side_eq_arc (N : Numbering face) {q : Fin n × Bool}
    (B : BankGaps (A := A) N q) (i : Fin (B.period.length + 1)) :
    range (fun t : EdgeDomain => (edgeMap N (B.edge i) t).val) =
      (fun t : ℝ => bankPoint A q (t : UnitAddCircle)) ''
        Icc (B.period.cuts i.castSucc) (B.period.cuts i.succ) := by
  let F : C(EdgeDomain, X.carrier) := ⟨fun t => (edgeMap N (B.edge i) t).val,
    continuous_subtypeVal.comp (edgeMap N (B.edge i)).continuous⟩
  change range F = _
  rw [← closed_edge_range F]
  change closure ((fun t : EdgeDomain => (edgeMap N (B.edge i) t).val) '' positiveWeights) = _
  rw [B.gap_eq]
  exact bank_gap_closed B.period q i

theorem ends_of_bank_gap (N : Numbering face) (T : Attaching N) {q : Fin n × Bool}
    (B : BankGaps (A := A) N q) (i : Fin (B.period.length + 1)) :
    Sym2.map (fun j => (vertexPoint N j).val) (ends N (B.edge i)) =
      s(bankPoint A q (B.period.cuts i.castSucc : UnitAddCircle),
        bankPoint A q (B.period.cuts i.succ : UnitAddCircle)) := by
  let F : C(EdgeDomain, X.carrier) := ⟨fun t => (edgeMap N (B.edge i) t).val,
    continuous_subtypeVal.comp (edgeMap N (B.edge i)).continuous⟩
  have hF : Function.Injective F := fun _ _ h => T.edgeInjective _ (Subtype.ext h)
  have h := closed_side_eq_arc N B i
  change range F = _ at h
  have hlt : B.period.cuts i.castSucc < B.period.cuts i.succ :=
    B.period.cuts_strictMono Fin.castSucc_lt_succ
  rw [slot_closed_union F, ← Ioo_union_both hlt.le, image_union, image_pair] at h
  have he : F '' positiveWeights = bankPoint A q '' gap B.period i := B.gap_eq i
  have he' : (fun t : ℝ => bankPoint A q (t : UnitAddCircle)) ''
      Ioo (B.period.cuts i.castSucc) (B.period.cuts i.succ) =
      bankPoint A q '' gap B.period i := by rw [gap, image_image] <;> rfl
  rw [he', ← he] at h
  have hd := bank_gap_disjoint_ends (A := A) B.period q i
  rw [← he] at hd
  have hs := ends_eq_of_same_arcs h (slot_open_disjoint_ends F hF) hd
  rw [ends, Sym2.map_mk]
  apply Sym2.eq_iff.mpr
  apply Set.pair_eq_pair_iff.mp
  change ({(edgeMap N (B.edge i) (StdSimplex.single 0)).val,
    (edgeMap N (B.edge i) (StdSimplex.single 1)).val} : Set X.carrier) = _ at hs
  simpa only [edgeMap_vertex] using hs

/-- Order the actual numbered bank vertices and edges by their marks
and gaps in one angular period. -/
def cycleOfBankGaps (N : Numbering face) (T : Attaching N) {q : Fin n × Bool}
    (B : BankGaps (A := A) N q) : BoundaryCycle (ends N) where
  length := B.period.length
  vertex := B.vertex
  edge := B.edge
  vertex_injective := by
    intro i j h
    have he := congrArg (fun a => (vertexPoint N a).val) h
    rw [B.vertexPoint_eq, B.vertexPoint_eq] at he
    exact B.period.strictMono_point.injective
      ((AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (B.period.inPeriod i) (B.period.inPeriod j)).mp
        (bankPoint_injective A q he))
  edge_injective := by
    intro i j h
    by_contra hij
    obtain ⟨θ, hθ⟩ := gap_nonempty B.period i
    have he := (B.gap_eq i).symm.trans ((congrArg (fun a : Fin N.e =>
      (fun t : EdgeDomain => (edgeMap N a t).val) '' positiveWeights) h).trans (B.gap_eq j))
    obtain ⟨φ, hφ, hφθ⟩ := he.le ⟨θ, hθ, rfl⟩
    exact disjoint_left.mp (gaps_pairwise_disjoint B.period hij) hθ
      (bankPoint_injective A q hφθ ▸ hφ)
  along i := by
    apply Sym2.map.injective (f := fun j : Fin N.v => (vertexPoint N j).val)
      (fun _ _ h => vertexPoint_injective N (Subtype.ext h))
    rw [ends_of_bank_gap N T B, Sym2.map_mk, B.vertexPoint_eq, B.vertexPoint_eq]
    have hs : i.castSucc.succ = i.succ.castSucc := Fin.ext rfl
    simp only [hs, PeriodMarks.cuts, Fin.snoc_castSucc]
  close := by
    apply Sym2.map.injective (f := fun j : Fin N.v => (vertexPoint N j).val)
      (fun _ _ h => vertexPoint_injective N (Subtype.ext h))
    rw [ends_of_bank_gap N T B, Sym2.map_mk, B.vertexPoint_eq, B.vertexPoint_eq, Fin.succ_last,
      PeriodMarks.cuts_last, PeriodMarks.cuts, Fin.snoc_castSucc, AddCircle.coe_add_period, ← B.period.first]

theorem cycle_bank_trace (N : Numbering face) (T : Attaching N) {q : Fin n × Bool}
    (B : BankGaps (A := A) N q) :
    (⋃ i : Fin ((cycleOfBankGaps N T B).length + 1),
      range (fun t : EdgeDomain => (edgeMap N ((cycleOfBankGaps N T B).edge i) t).val)) =
        bank A q := by
  change (⋃ i : Fin (B.period.length + 1), range (fun t : EdgeDomain => (edgeMap N (B.edge i) t).val)) = _
  simp_rw [closed_side_eq_arc N B]
  apply le_antisymm
  · rintro y hy
    obtain ⟨i, t, _, rfl⟩ := mem_iUnion.mp hy
    exact ⟨(t : UnitAddCircle), rfl⟩
  · rintro _ ⟨θ, rfl⟩
    by_cases hθ : θ ∈ B.marks
    · rw [← B.period.covers] at hθ
      obtain ⟨i, hi⟩ := hθ
      have hle : B.period.cuts i.castSucc ≤ B.period.cuts i.succ :=
        (B.period.cuts_strictMono Fin.castSucc_lt_succ).le
      refine mem_iUnion.mpr ⟨i, B.period.cuts i.castSucc, ⟨le_rfl, hle⟩, ?_⟩
      change bankPoint A q (B.period.cuts i.castSucc : UnitAddCircle) = bankPoint A q θ
      apply congrArg (bankPoint A q)
      change (B.period.point i : UnitAddCircle) = θ at hi
      simpa only [PeriodMarks.cuts, Fin.snoc_castSucc] using hi
    · have hg : θ ∈ ⋃ i, gap B.period i := (iUnion_gap B.period).symm.le hθ
      obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.mp hg
      exact mem_iUnion.mpr ⟨i, t, Ioo_subset_Icc_self ht, rfl⟩

/-- A partition of the signed circle minus its marked vertices by the
open mesh arcs supplies exactly the ordered gaps of those vertices. -/
theorem exists_bank_gaps_of_arc_partition {ι : Type} (N : Numbering face) (q : Fin n × Bool)
    (S : Set UnitAddCircle) (hf : S.Finite) (hn : S.Nonempty)
    (v : S → Fin N.v) (hv : ∀ θ, (vertexPoint N (v θ)).val = bankPoint A q θ.val)
    (e : ι → Fin N.e) (U : ι → Set UnitAddCircle)
    (ho : ∀ i, IsOpen (U i)) (hc : ∀ i, IsPreconnected (U i)) (hne : ∀ i, (U i).Nonempty)
    (hd : Pairwise fun i j => Disjoint (U i) (U j)) (hcover : (⋃ i, U i) = Sᶜ)
    (he : ∀ i, (fun t : EdgeDomain => (edgeMap N (e i) t).val) '' positiveWeights =
      bankPoint A q '' U i) :
    ∃ B : BankGaps N q, range B.edge = range e := by
  classical
  obtain ⟨M⟩ := exists_periodMarks hf hn
  have hex (j : Fin (M.length + 1)) : ∃ i, U i = gap M j := by
    obtain ⟨θ, hθ⟩ := gap_nonempty M j
    have hmem : θ ∈ ⋃ l, gap M l := mem_iUnion.mpr ⟨j, hθ⟩
    rw [iUnion_gap, ← hcover] at hmem
    obtain ⟨i, hi⟩ := mem_iUnion.mp hmem
    exact ⟨i, (CutMeshExistOpenPartition.part_eq_connectedComponentIn U ho hc hd hcover i hi).trans
      (gap_eq_component M j hθ).symm⟩
  choose g hg using hex
  let B : BankGaps N q := ⟨S, M, fun j => v ⟨_, M.point_mem j⟩, e ∘ g,
    fun j => hv ⟨_, M.point_mem j⟩, fun j => (he (g j)).trans (congrArg _ (hg j))⟩
  refine ⟨B, ?_⟩
  apply le_antisymm
  · rintro _ ⟨j, rfl⟩
    exact mem_range_self (g j)
  · rintro _ ⟨i, rfl⟩
    obtain ⟨θ, hθ⟩ := hne i
    have hmem : θ ∈ ⋃ l, U l := mem_iUnion.mpr ⟨i, hθ⟩
    rw [hcover, ← iUnion_gap M] at hmem
    obtain ⟨j, hj⟩ := mem_iUnion.mp hmem
    have hgj : g j = i := by
      by_contra hne'
      exact disjoint_left.mp (hd hne') ((hg j).symm.le hj) hθ
    exact ⟨j, congrArg e hgj⟩

end Bolza.TorusTwoHoledCutBankCycles
