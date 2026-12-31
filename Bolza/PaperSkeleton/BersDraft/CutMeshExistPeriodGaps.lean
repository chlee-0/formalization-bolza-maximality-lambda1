/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshExistPeriodMarks
import Bolza.PaperSkeleton.BersDraft.CutMeshExistOpenPartition
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Fin
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Order.IntermediateValue

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshExistPeriodGaps

open Set Topology CutMeshExistPeriodMarks CutMeshExistPeriodMarks.PeriodMarks

variable {S : Set UnitAddCircle}

/-- An open interval between two consecutive lifts in one period. -/
def gap (M : PeriodMarks S) (i : Fin (M.length + 1)) : Set UnitAddCircle :=
  (fun x : ℝ => (x : UnitAddCircle)) '' Ioo (M.cuts i.castSucc) (M.cuts i.succ)

private theorem cut_coe_mem (M : PeriodMarks S) (j : Fin (M.length + 2)) :
    (M.cuts j : UnitAddCircle) ∈ S := by
  refine Fin.lastCases ?_ (fun i => ?_) j
  · rw [cuts_last, AddCircle.coe_add_period, ← M.first]
    exact M.point_mem 0
  · rw [cuts, Fin.snoc_castSucc]
    exact M.point_mem i

private theorem between_cuts_in_period (M : PeriodMarks S) (i : Fin (M.length + 1))
    {r : ℝ} (h : r ∈ Ioo (M.cuts i.castSucc) (M.cuts i.succ)) :
    r ∈ Ico M.start (M.start + 1) := by
  have h0 := M.cuts_strictMono.monotone (Fin.zero_le i.castSucc)
  have h1 := M.cuts_strictMono.monotone (Fin.le_last i.succ)
  rw [cuts_first] at h0
  rw [cuts_last] at h1
  exact ⟨h0.trans h.1.le, h.2.trans_le h1⟩

private theorem cut_not_between (M : PeriodMarks S) (i : Fin (M.length + 1))
    (j : Fin (M.length + 2)) : M.cuts j ∉ Ioo (M.cuts i.castSucc) (M.cuts i.succ) := by
  intro h
  rcases Fin.succ_le_or_le_castSucc j i with hj | hj
  · exact (not_le_of_gt h.2) (M.cuts_strictMono.monotone hj)
  · exact (not_le_of_gt h.1) (M.cuts_strictMono.monotone hj)

private theorem exists_gap_interval (M : PeriodMarks S) {t : ℝ}
    (h0 : M.start < t) (h1 : t < M.start + 1) (ht : t ∉ range M.cuts) :
    ∃ i : Fin (M.length + 1), t ∈ Ioo (M.cuts i.castSucc) (M.cuts i.succ) := by
  classical
  let L := Finset.univ.filter (fun i : Fin (M.length + 2) => M.cuts i ≤ t)
  have hmem (i : Fin (M.length + 2)) : i ∈ L ↔ M.cuts i ≤ t := by
    simp [L]
  have hL : L.Nonempty := by
    refine ⟨0, (hmem 0).mpr ?_⟩
    rw [cuts_first]
    exact h0.le
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image L Fin.val hL
  have hne : i ≠ Fin.last (M.length + 1) := by
    intro he
    have h : M.cuts i ≤ t := (hmem i).mp hi
    rw [he, cuts_last] at h
    exact h1.not_ge h
  obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last hne
  have hj : M.cuts j.castSucc < t :=
    lt_of_le_of_ne ((hmem _).mp hi) (fun h => ht ⟨j.castSucc, h⟩)
  have hright : t < M.cuts j.succ := by
    by_contra! hn
    have h := hmax j.succ ((hmem _).mpr hn)
    change j.val + 1 ≤ j.val at h
    omega
  exact ⟨j, hj, hright⟩

theorem gap_nonempty (M : PeriodMarks S) (i : Fin (M.length + 1)) : (gap M i).Nonempty := by
  have hlt : M.cuts i.castSucc < M.cuts i.succ := M.cuts_strictMono Fin.castSucc_lt_succ
  exact (nonempty_Ioo.mpr hlt).image _

theorem gap_open (M : PeriodMarks S) (i : Fin (M.length + 1)) : IsOpen (gap M i) :=
  (QuotientAddGroup.isOpenQuotientMap_mk : IsOpenQuotientMap (fun x : ℝ => (x : UnitAddCircle))).isOpenMap
    _ isOpen_Ioo

theorem gap_isPreconnected (M : PeriodMarks S) (i : Fin (M.length + 1)) : IsPreconnected (gap M i) :=
  isPreconnected_Ioo.image _ (AddCircle.continuous_mk' (1 : ℝ)).continuousOn

theorem iUnion_gap (M : PeriodMarks S) : (⋃ i, gap M i) = Sᶜ := by
  apply le_antisymm
  · intro y hy hyS
    obtain ⟨i, r, hr, rfl⟩ := mem_iUnion.mp hy
    rw [← M.covers] at hyS
    obtain ⟨j, hj⟩ := hyS
    have he : M.point j = r :=
      (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (M.inPeriod j)
        (between_cuts_in_period M i hr)).mp hj
    have hk : M.cuts j.castSucc = r := by simpa only [cuts, Fin.snoc_castSucc] using he
    exact cut_not_between M i j.castSucc (hk.symm ▸ hr)
  · intro y hy
    let r := AddCircle.equivIco (1 : ℝ) M.start y
    have he : (r.val : UnitAddCircle) = y := AddCircle.coe_equivIco
    have hn : r.val ∉ range M.cuts := by
      rintro ⟨j, hj⟩
      exact hy (he ▸ (congrArg (fun t : ℝ => (t : UnitAddCircle)) hj ▸ cut_coe_mem M j))
    have h0 : M.start < r.val := lt_of_le_of_ne r.property.1
      (fun h => hn ⟨0, (cuts_first M).trans h⟩)
    obtain ⟨i, hi⟩ := exists_gap_interval M h0 r.property.2 hn
    exact mem_iUnion.mpr ⟨i, r.val, hi, he⟩

theorem gaps_pairwise_disjoint (M : PeriodMarks S) :
    Pairwise (fun i j => Disjoint (gap M i) (gap M j)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, he⟩
  have huv : v = u :=
    (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (between_cuts_in_period M j hv)
      (between_cuts_in_period M i hu)).mp he
  subst v
  rcases lt_or_gt_of_ne hij with hl | hr
  · exact (not_le_of_gt (hv.1.trans hu.2))
      (M.cuts_strictMono.monotone (Fin.succ_le_castSucc_iff.mpr hl))
  · exact (not_le_of_gt (hu.1.trans hv.2))
      (M.cuts_strictMono.monotone (Fin.succ_le_castSucc_iff.mpr hr))

theorem gap_eq_component (M : PeriodMarks S) (i : Fin (M.length + 1))
    {y : UnitAddCircle} (hy : y ∈ gap M i) : gap M i = connectedComponentIn Sᶜ y :=
  CutMeshExistOpenPartition.part_eq_connectedComponentIn (gap M)
    (gap_open M) (gap_isPreconnected M) (gaps_pairwise_disjoint M) (iUnion_gap M) i hy

/-- The closed arc is the image of the closed real interval, including
the last interval whose right endpoint returns to the first mark. -/
theorem gap_closure_eq (M : PeriodMarks S) (i : Fin (M.length + 1)) :
    closure (gap M i) =
      (fun x : ℝ => (x : UnitAddCircle)) '' Icc (M.cuts i.castSucc) (M.cuts i.succ) := by
  let f : ℝ → UnitAddCircle := fun x => (x : UnitAddCircle)
  have hf : Continuous f := AddCircle.continuous_mk' (1 : ℝ)
  have hc : IsClosed (f '' Icc (M.cuts i.castSucc) (M.cuts i.succ)) := (isCompact_Icc.image hf).isClosed
  change closure (f '' Ioo (M.cuts i.castSucc) (M.cuts i.succ)) =
    f '' Icc (M.cuts i.castSucc) (M.cuts i.succ)
  apply le_antisymm (closure_minimal (image_mono Ioo_subset_Icc_self) hc)
  have h := image_closure_subset_closure_image
    (s := Ioo (M.cuts i.castSucc) (M.cuts i.succ)) hf
  have hlt : M.cuts i.castSucc < M.cuts i.succ := M.cuts_strictMono Fin.castSucc_lt_succ
  rw [closure_Ioo hlt.ne] at h
  exact h

theorem gap_ends_mem_marks (M : PeriodMarks S) (i : Fin (M.length + 1)) :
    (M.cuts i.castSucc : UnitAddCircle) ∈ S ∧ (M.cuts i.succ : UnitAddCircle) ∈ S :=
  ⟨cut_coe_mem M _, cut_coe_mem M _⟩

end Bolza.PaperSkeleton.BersDraft.CutMeshExistPeriodGaps
