/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankTargetOverlap
public import Bolza.CutMeshPlanarNormalCircleLift
public import Bolza.PeakMarkedChart.AnnularSlit
public import Bolza.CutMeshPlanarNormalForestWindows
import all Bolza.CutMeshPlanarNormalActualChamberRim
import Mathlib.Topology.Order.IntermediateValue

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaCuffIntervalEnds

open Set Model Geodesics Convexity
open CutMeshBase CutMeshDualTree CutMeshEqualityPantsEdgeInterval CutMeshEqualityPantsTreeMarks
open TorusTwoHoledCutMeshCore
open TorusTwoHoledCutPieces (boundaryCount)
open CutMeshPlanarNormalBridgeRim CutMeshPlanarNormalForestWindows CutMeshPlanarNormalActualChamberRim
open HighSystoleGeometryBetaFourBankChambers HighSystoleGeometryBetaFourBankTargetOverlap
open PeakMarkedChart.AnnularSlit (angle)

theorem cuff_interval_end_values {a b : unitInterval} (u : unitInterval → unitInterval)
    (hc : Continuous u) (hi : Function.Injective u) (hr : range u = Icc a b) :
    (u 0 = a ∧ u 1 = b) ∨ (u 1 = a ∧ u 0 = b) := by
  have hzero : u 0 ∈ Icc a b := by rw [← hr]; exact mem_range_self _
  have hone : u 1 ∈ Icc a b := by rw [← hr]; exact mem_range_self _
  obtain ⟨x, hx⟩ : a ∈ range u := by rw [hr]; exact left_mem_Icc.mpr (hzero.1.trans hzero.2)
  obtain ⟨y, hy⟩ : b ∈ range u := by rw [hr]; exact right_mem_Icc.mpr (hzero.1.trans hzero.2)
  rcases hc.strictMono_of_inj_boundedOrder' hi with h | h
  · left
    exact ⟨le_antisymm ((h.monotone (show (0 : unitInterval) ≤ x from x.property.1)).trans_eq hx)
      hzero.1, le_antisymm hone.2 (hy.symm.trans_le
        (h.monotone (show y ≤ (1 : unitInterval) from y.property.2)))⟩
  · right
    exact ⟨le_antisymm ((h.antitone (show x ≤ (1 : unitInterval) from x.property.2)).trans_eq hx)
      hone.1, le_antisymm hzero.2 (hy.symm.trans_le
        (h.antitone (show (0 : unitInterval) ≤ y from y.property.1)))⟩

variable {S : GenusTwo} {c₀ α : SimpleGeodesic S.val} {D : Pieces c₀ α} {k : Fin D.count}
variable {T : PieceMesh D k} {removed : Finset (Fin T.e)}

theorem four_bank_cuff_intervals_ordered
    (B : FourBankChambers T removed) (i : Fin (boundaryCount D.incident k)) :
    let I := Fin ((T.mesh.cycle i).length + 1)
    ∀ (A : UnitAddCircle ≃ₜ ↥(frontier (chamberClosure B (B.chamber i))))
      (slot : I → RetainedSlot T.mesh removed) (a b : I → unitInterval)
      (u : I → unitInterval → unitInterval),
      (∀ j, slotLabel (slot j) = (T.mesh.cycle i).edge j) →
      (∀ j, a j < b j) →
      (∀ j, Continuous (u j) ∧ Function.Injective (u j) ∧ range (u j) = Icc (a j) (b j)) →
      (∀ j t, (A (angle (u j t))).val =
        roundSlot T.cells B.disk B.rim (slot j) (edgeInterval.symm t)) →
      (∀ j l, j ≠ l → b j ≤ a l ∨ b l ≤ a j) ∧
      ∃ flip : I → Equiv.Perm (Fin 2), ∀ j,
        u j (edgeInterval (StdSimplex.single (flip j 0))) = a j ∧
        u j (edgeInterval (StdSimplex.single (flip j 1))) = b j := by
  classical
  intro I A slot a b u hl hab hu ht
  have hvals (j : I) := cuff_interval_end_values (u j) (hu j).1 (hu j).2.1 (hu j).2.2
  constructor
  · intro j l hjl
    by_contra! he
    have hlo : max (a j).val (a l).val < min (b j).val (b l).val :=
      max_lt_iff.mpr ⟨lt_min_iff.mpr ⟨hab j, he.2⟩, lt_min_iff.mpr ⟨he.1, hab l⟩⟩
    obtain ⟨x, hx₀, hx₁⟩ := exists_between hlo
    let p : unitInterval := ⟨x, ((a j).property.1.trans (le_max_left _ _)).trans hx₀.le,
      (hx₁.le.trans (min_le_left _ _)).trans (b j).property.2⟩
    have hj : p ∈ Ioo (a j) (b j) :=
      ⟨(le_max_left (a j).val (a l).val).trans_lt hx₀, hx₁.trans_le (min_le_left _ _)⟩
    have hl' : p ∈ Ioo (a l) (b l) :=
      ⟨(le_max_right (a j).val (a l).val).trans_lt hx₀, hx₁.trans_le (min_le_right _ _)⟩
    obtain ⟨v, hv⟩ : p ∈ range (u j) := (hu j).2.2.symm ▸ ⟨hj.1.le, hj.2.le⟩
    obtain ⟨w, hw⟩ : p ∈ range (u l) := (hu l).2.2.symm ▸ ⟨hl'.1.le, hl'.2.le⟩
    have hv₀ : v ≠ 0 := by
      rintro rfl
      exact (hvals j).elim (fun h => hj.1.ne (h.1.symm.trans hv))
        (fun h => hj.2.ne (hv.symm.trans h.2))
    have hv₁ : v ≠ 1 := by
      rintro rfl
      exact (hvals j).elim (fun h => hj.2.ne (hv.symm.trans h.2))
        (fun h => hj.1.ne (h.1.symm.trans hv))
    have hsame : roundSlot T.cells B.disk B.rim (slot j) (edgeInterval.symm v) =
        roundSlot T.cells B.disk B.rim (slot l) (edgeInterval.symm w) := by
      rw [← ht j v, ← ht l w, hv, hw]
    have hc := roundSlot_eq_cutSide T.cells B.disk B.rim (slot j) (slot l) _ _ hsame
    have hs : slot j = slot l :=
      Subtype.ext (cutSide_open_disjoint T.cells (slot j).property hv₀ hv₁ _ hc)
    exact hjl ((T.mesh.cycle i).edge_injective ((hl j).symm.trans
      ((congrArg slotLabel hs).trans (hl l))))
  · have h (j : I) : ∃ flip : Equiv.Perm (Fin 2),
        u j (edgeInterval (StdSimplex.single (flip 0))) = a j ∧
        u j (edgeInterval (StdSimplex.single (flip 1))) = b j := by
      rcases hvals j with h | h
      · exact ⟨Equiv.refl _, by simpa only [Equiv.refl_apply, edgeInterval_single_zero,
          edgeInterval_single_one] using h⟩
      · exact ⟨Equiv.swap 0 1, by simpa only [Equiv.swap_apply_left, Equiv.swap_apply_right,
          edgeInterval_single_zero, edgeInterval_single_one] using h⟩
    exact ⟨fun j => Classical.choose (h j), fun j => Classical.choose_spec (h j)⟩

end Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaCuffIntervalEnds
