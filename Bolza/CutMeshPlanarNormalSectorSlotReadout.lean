/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalChamberSourceAssembly
public import Bolza.CutMeshPlanarNormalCircleLift
import Mathlib.Topology.Instances.AddCircle.Real

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalSectorSlotReadout

open Set Function Topology
open PaperSkeleton.BersDraft.CutMeshExistPeriodGaps
open PaperSkeleton.BersDraft.CutMeshEqualityPantsCircleInterval
open CutMeshPlanarNormalChamberSectorOrder CutMeshPlanarNormalCircleLift
open CutMeshPlanarNormalSectorIntervals

/-- A continuous slot missing all middle marks lies in a single
maximal sector. Lift it in that sector with its original parameter. -/
theorem exists_closed_slot_in_sector {S middle : Set ℂ} (D : ChamberSectorOrder S middle)
    (slot : unitInterval → ↥(frontier S)) (hc : Continuous slot) (hi : Injective slot)
    (hm : ∀ t, (slot t).val ∉ middle) :
    ∃ (j : Fin (D.marks.length + 1)) (a : unitInterval → ↥(sectorInterval D.marks j)),
      Continuous a ∧ Injective a ∧
      (∀ t, (a t).val ∈ Ioo (D.marks.cuts j.castSucc) (D.marks.cuts j.succ)) ∧
      ∀ t, D.chart (circlePoint (a t).val) = slot t := by
  let k := D.chart.symm ∘ slot
  have hk : Continuous k := D.chart.symm.continuous.comp hc
  have hki : Injective k := D.chart.symm.injective.comp hi
  have hmiss (t : unitInterval) :
      k t ∉ (fun z => (D.chart z).val) ⁻¹' middle := by
    change (D.chart (D.chart.symm (slot t))).val ∉ middle
    rw [D.chart.apply_symm_apply]
    exact hm t
  have hzero : k 0 ∈ ⋃ j, gap D.marks j := by
    rw [iUnion_gap]
    exact hmiss 0
  obtain ⟨j, hj⟩ := mem_iUnion.mp hzero
  have hsub : range k ⊆ ((fun z => (D.chart z).val) ⁻¹' middle)ᶜ := by
    intro y hy
    obtain ⟨t, ht⟩ := hy
    rw [← ht]
    exact hmiss t
  have hgap : range k ⊆ gap D.marks j := by
    rw [gap_eq_component D.marks j hj]
    exact (isPreconnected_range hk).subset_connectedComponentIn (mem_range_self 0) hsub
  let w (t : unitInterval) := circleLift D.marks.start (k t)
  have hw (t : unitInterval) : w t ∈ Ioo (D.marks.cuts j.castSucc) (D.marks.cuts j.succ) := by
    obtain ⟨x, hx, hEq⟩ := hgap (mem_range_self t)
    have hx' : x ∈ sectorInterval D.marks j := ⟨hx.1.le, hx.2.le⟩
    have hturn := sector_interval_subset_turn D.marks j hx'
    have hlast := (sector_interval_subset_turn D.marks j
      (show D.marks.cuts j.succ ∈ sectorInterval D.marks j from
        ⟨(D.marks.cuts_strictMono Fin.castSucc_lt_succ).le, le_rfl⟩)).2
    have hcircle : circlePoint x = k t := hEq
    change circleLift D.marks.start (k t) ∈ _
    rw [← hcircle, circleLift_point ⟨hturn.1, hx.2.trans_le hlast⟩]
    exact hx
  have hwc : Continuous w := by
    letI positivePeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
    apply continuous_iff_continuousAt.mpr
    intro t
    have hne : k t ≠ (D.marks.start : UnitAddCircle) := by
      intro he
      apply hmiss t
      have he' : k t = circlePoint (D.marks.point 0) :=
        he.trans (congrArg circlePoint D.marks.first.symm)
      exact he'.symm ▸ D.marks.point_mem 0
    have h := AddCircle.continuousAt_equivIco (1 : ℝ) D.marks.start hne
    exact (continuous_subtypeVal.continuousAt.comp h).comp hk.continuousAt
  let a (t : unitInterval) : ↥(sectorInterval D.marks j) := ⟨w t, (hw t).1.le, (hw t).2.le⟩
  have ha (t : unitInterval) : circlePoint (a t).val = k t := circlePoint_lift _ _
  refine ⟨j, a, hwc.subtype_mk _, ?_, hw, ?_⟩
  · intro t u he
    apply hki
    exact (ha t).symm.trans ((congrArg (fun x : ↥(sectorInterval D.marks j) => circlePoint x.val) he).trans (ha u))
  · intro t
    exact (congrArg D.chart (ha t)).trans (D.chart.apply_symm_apply (slot t))

end Bolza.CutMeshPlanarNormalSectorSlotReadout
