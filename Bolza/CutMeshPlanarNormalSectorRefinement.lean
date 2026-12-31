/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalSectorIntervals
import Bolza.CutMeshPlanarNormalCircleLift

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalSectorRefinement

open Set
open PaperSkeleton.BersDraft.CutMeshExistPeriodMarks
open PaperSkeleton.BersDraft.CutMeshEqualityPantsCircleInterval
open CutMeshPlanarNormalSectorIntervals CutMeshPlanarNormalCircleLift

variable {S T : Set UnitAddCircle}

/-- Sort the marks in the turn starting at a prescribed mark. In
particular, coarse and fine subdivisions can start at the same seam. -/
theorem exists_period_marks_at (hT : T.Finite) (a : ℝ) (ha : circlePoint a ∈ T) :
    ∃ M : PeriodMarks T, M.start = a := by
  classical
  let R := circleLift a '' T
  have hR : R.Finite := hT.image (circleLift a)
  let W := hR.toFinset
  have haW : a ∈ W := hR.mem_toFinset.mpr
    ⟨circlePoint a, ha, circleLift_point ⟨le_rfl, lt_add_of_pos_right a zero_lt_one⟩⟩
  have hn : 0 < W.card := Finset.card_pos.mpr ⟨a, haW⟩
  let n := W.card - 1
  have hcard : W.card = n + 1 := by dsimp [n]; omega
  let e := W.orderIsoOfFin hcard
  let u (i : Fin (n + 1)) := (e i).val
  have hu (i : Fin (n + 1)) : u i ∈ R := hR.mem_toFinset.mp (e i).property
  have hperiod (i : Fin (n + 1)) : u i ∈ Ico a (a + 1) := by
    obtain ⟨z, _, hz⟩ := hu i
    exact hz ▸ circleLift_mem a z
  have hfirst : u 0 = a := by
    obtain ⟨i, hi⟩ := e.surjective ⟨a, haW⟩
    have hv : u i = a := congrArg (fun x : W => x.val) hi
    have hle : u 0 ≤ u i := e.monotone (Fin.zero_le i)
    rw [hv] at hle
    exact le_antisymm hle (hperiod 0).1
  refine ⟨⟨n, a, u, fun _ _ h => e.strictMono h, hfirst, hperiod, ?_⟩, rfl⟩
  ext z
  constructor
  · rintro ⟨i, rfl⟩
    obtain ⟨w, hw, he⟩ := hu i
    change circlePoint (u i) ∈ T
    rw [← he, circlePoint_lift]
    exact hw
  · intro hz
    have hw : circleLift a z ∈ W := hR.mem_toFinset.mpr (mem_image_of_mem _ hz)
    obtain ⟨i, hi⟩ := e.surjective ⟨circleLift a z, hw⟩
    exact ⟨i, (congrArg (fun x : W => circlePoint x.val) hi).trans (circlePoint_lift a z)⟩

theorem coarse_cuts_mem_refinement (M : PeriodMarks S) (N : PeriodMarks T)
    (hST : S ⊆ T) (hstart : N.start = M.start) :
    range M.cuts ⊆ range N.cuts := by
  rintro _ ⟨i, rfl⟩
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact ⟨Fin.last _, N.cuts_last.trans ((congrArg (fun d : ℝ => d + 1) hstart).trans
      M.cuts_last.symm)⟩
  · have hj : circlePoint (M.point j) ∈ T := hST (M.point_mem j)
    rw [← N.covers] at hj
    obtain ⟨k, hk⟩ := hj
    have hj' : M.point j ∈ Ico N.start (N.start + 1) := by
      rw [hstart]
      exact M.inPeriod j
    have he := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (N.inPeriod k) hj').mp hk
    exact ⟨k.castSucc, by simpa only [PeriodMarks.cuts, Fin.snoc_castSucc] using he⟩

private theorem refined_interval_subset {M : PeriodMarks S} {N : PeriodMarks T}
    (i : Fin (M.length + 1)) (j : Fin (N.length + 1)) (x : ℝ)
    (hx : x ∈ Ioo (M.cuts i.castSucc) (M.cuts i.succ)) (hj : x ∈ sectorInterval N j)
    (hl : M.cuts i.castSucc ∈ range N.cuts) (hu : M.cuts i.succ ∈ range N.cuts) :
    sectorInterval N j ⊆ sectorInterval M i := by
  obtain ⟨l, hl⟩ := hl
  obtain ⟨u, hu⟩ := hu
  have hleft : l < j.succ := N.cuts_strictMono.lt_iff_lt.mp (hl.trans_lt (hx.1.trans_le hj.2))
  have hright : j.castSucc < u := N.cuts_strictMono.lt_iff_lt.mp ((hj.1.trans_lt hx.2).trans_eq hu.symm)
  have hll : l ≤ j.castSucc := by
    change l.val < j.val + 1 at hleft
    change l.val ≤ j.val
    omega
  have huu : j.succ ≤ u := by
    change j.val < u.val at hright
    change j.val + 1 ≤ u.val
    omega
  intro y hy
  exact ⟨hl.symm.trans_le ((N.cuts_strictMono.monotone hll).trans hy.1),
    (hy.2.trans (N.cuts_strictMono.monotone huu)).trans_eq hu⟩

/-- The fine intervals contained in a maximal sector cover its closed
real interval. The two ends of a full turn are retained separately. -/
theorem refined_intervals_cover_sector (M : PeriodMarks S) (N : PeriodMarks T)
    (hST : S ⊆ T) (hstart : N.start = M.start) (i : Fin (M.length + 1)) :
    (⋃ j : {j // sectorInterval N j ⊆ sectorInterval M i}, sectorInterval N j.val) =
      sectorInterval M i := by
  apply Subset.antisymm
  · exact iUnion_subset (fun j => j.property)
  · let U := ⋃ j : {j // sectorInterval N j ⊆ sectorInterval M i}, sectorInterval N j.val
    have hU : IsClosed U := isClosed_iUnion_of_finite (fun _ => isClosed_Icc)
    have hsub : Ioo (M.cuts i.castSucc) (M.cuts i.succ) ⊆ U := by
      intro x hx
      have hx' := sector_interval_subset_turn M i (show x ∈ sectorInterval M i from ⟨hx.1.le, hx.2.le⟩)
      have hN : x ∈ ⋃ j, sectorInterval N j := by
        rw [sector_intervals_cover_turn, hstart]
        exact hx'
      obtain ⟨j, hj⟩ := mem_iUnion.mp hN
      have hcuts := coarse_cuts_mem_refinement M N hST hstart
      exact mem_iUnion.mpr ⟨⟨j, refined_interval_subset i j x hx hj
        (hcuts (mem_range_self _)) (hcuts (mem_range_self _))⟩, hj⟩
    intro x hx
    have hlt : M.cuts i.castSucc < M.cuts i.succ := M.cuts_strictMono Fin.castSucc_lt_succ
    apply closure_minimal hsub hU
    rwa [closure_Ioo hlt.ne]

/-- Distinct fine intervals of one sector can meet only at an interior
coordinate of that sector, even if it is a full turn. -/
theorem overlap_inside_sector (M : PeriodMarks S) (N : PeriodMarks T)
    (i : Fin (M.length + 1)) {j k : Fin (N.length + 1)} (hne : j ≠ k)
    (hj : sectorInterval N j ⊆ sectorInterval M i)
    (hk : sectorInterval N k ⊆ sectorInterval M i)
    {x : ℝ} (hxj : x ∈ sectorInterval N j) (hxk : x ∈ sectorInterval N k) :
    x ∈ Ioo (M.cuts i.castSucc) (M.cuts i.succ) := by
  have hl (l : Fin (N.length + 1)) (hl : sectorInterval N l ⊆ sectorInterval M i) :
      M.cuts i.castSucc ≤ N.cuts l.castSucc :=
    (hl ⟨le_rfl, (N.cuts_strictMono Fin.castSucc_lt_succ).le⟩).1
  have hu (l : Fin (N.length + 1)) (hl : sectorInterval N l ⊆ sectorInterval M i) :
      N.cuts l.succ ≤ M.cuts i.succ :=
    (hl ⟨(N.cuts_strictMono Fin.castSucc_lt_succ).le, le_rfl⟩).2
  refine ⟨lt_of_le_of_ne (hj hxj).1 ?_, lt_of_le_of_ne (hj hxj).2 ?_⟩
  · intro h
    have he₁ := le_antisymm hxj.1 (h.symm.trans_le (hl j hj))
    have he₂ := le_antisymm hxk.1 (h.symm.trans_le (hl k hk))
    have he := N.cuts_strictMono.injective (he₁.trans he₂.symm)
    have hv := congrArg (fun l : Fin (N.length + 2) => l.val) he
    change j.val = k.val at hv
    exact hne (Fin.ext hv)
  · intro h
    have he₁ := le_antisymm (h.symm ▸ hu j hj) hxj.2
    have he₂ := le_antisymm (h.symm ▸ hu k hk) hxk.2
    have he := N.cuts_strictMono.injective (he₁.trans he₂.symm)
    have hv := congrArg (fun l : Fin (N.length + 2) => l.val) he
    exact hne (Fin.ext (by change j.val + 1 = k.val + 1 at hv; omega))

end Bolza.CutMeshPlanarNormalSectorRefinement
