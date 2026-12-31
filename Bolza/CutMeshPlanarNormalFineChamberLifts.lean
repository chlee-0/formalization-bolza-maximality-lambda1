/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalRealSectorLift
import Bolza.CutMeshPlanarNormalChamberAttachArc
import all Bolza.CutMeshPlanarNormalFrontierSubdivision
import Mathlib.Tactic.Choose
import Mathlib.Topology.Connected.Clopen
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalFineChamberLifts

open Set Metric
open PaperSkeleton.BersDraft.CutMeshExistPeriodMarks
open PaperSkeleton.BersDraft.CutMeshEqualityPantsCircleInterval
open CutMeshPlanarNormalActualFrontierSubdivision CutMeshPlanarNormalFrontierSubdivision
open CutMeshPlanarNormalBandAttachment CutMeshPlanarNormalBandHalfPatches
open CutMeshPlanarNormalChamberAttachArc CutMeshPlanarNormalChamberPatchPieces
open CutMeshPlanarNormalChamberRunPasting CutMeshPlanarNormalChamberSectorOrder
open CutMeshPlanarNormalChordLine CutMeshPlanarNormalDiskChambers CutMeshPlanarNormalLevelWindow
open CutMeshPlanarNormalPeriodGapPaths CutMeshPlanarNormalRealSectorLift
open CutMeshPlanarNormalSectorIntervals CutMeshPlanarNormalSectorRefinement
open CutMeshPlanarNormalSphereCapInversion

private theorem exists_closed_piece_of_connected_arc {J : Type} [Finite J]
    (U : Set ℂ) (hne : U.Nonempty) (hU : IsPreconnected U)
    (P : J → Set ℂ) (hP : ∀ j, IsClosed (P j))
    (hc : U ⊆ ⋃ j, P j) (hd : ∀ j k, j ≠ k → Disjoint U (P j ∩ P k)) :
    ∃ j, U ⊆ P j := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨j, hj⟩ := mem_iUnion.mp (hc hx)
  let V := ⋃ k : {k // k ≠ j}, P k.val
  have hV : IsClosed V := isClosed_iUnion_of_finite (fun k => hP k.val)
  have hcover : U ⊆ P j ∪ V := by
    intro z hz
    obtain ⟨k, hk⟩ := mem_iUnion.mp (hc hz)
    by_cases h : k = j
    · exact Or.inl (h ▸ hk)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨k, h⟩, hk⟩)
  have hdis : U ∩ (P j ∩ V) = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro z ⟨hz, hzj, hzV⟩
    obtain ⟨k, hk⟩ := mem_iUnion.mp hzV
    exact Set.disjoint_left.mp (hd j k.val (Ne.symm k.property)) hz ⟨hzj, hk⟩
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hU (P j) V (hP j) hV hcover hdis with h | h
  · exact ⟨j, h⟩
  · have ht : x ∈ U ∩ (P j ∩ V) := ⟨hx, hj, h hx⟩
    rw [hdis] at ht
    exact (notMem_empty _ ht).elim

private theorem exists_anchored_fine_order {S middle : Set ℂ}
    (D : ChamberSectorOrder S middle) (M : Set ℂ)
    (hM : M.Finite) (hmid : middle.Finite) :
    ∃ (U : Set ℂ) (N : ChamberSectorOrder S U),
      N.chart = D.chart ∧ N.marks.start = D.marks.start ∧
      middle ⊆ U ∧ M ⊆ U ∧ 0 < N.marks.length := by
  let a := D.marks.start
  let z := (D.chart (circlePoint (a + 1 / 2))).val
  let U := middle ∪ M ∪ {z}
  let f (θ : UnitAddCircle) := (D.chart θ).val
  have hf : Function.Injective f := fun _ _ h => D.chart.injective (Subtype.ext h)
  have hU : U.Finite := (hmid.union hM).union (finite_singleton z)
  have hstart : f (circlePoint a) ∈ U := by
    have h : f (circlePoint a) ∈ middle := by
      change (D.chart (circlePoint D.marks.start)).val ∈ middle
      rw [← D.marks.first]
      exact D.marks.point_mem 0
    exact Or.inl (Or.inl h)
  obtain ⟨N, hN⟩ := exists_period_marks_at (hU.preimage hf.injOn) a hstart
  have hz : circlePoint (a + 1 / 2) ∈ f ⁻¹' U := Or.inr (mem_singleton _)
  have hne : circlePoint a ≠ circlePoint (a + 1 / 2) := by
    intro h
    have he := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ))
      (a := a) (x := a) (y := a + 1 / 2) ⟨le_rfl, by linarith⟩
      ⟨by linarith, by linarith⟩).mp h
    linarith only [he]
  exact ⟨U, ⟨D.chart, N⟩, rfl, hN, fun _ h => Or.inl (Or.inl h),
    fun _ h => Or.inl (Or.inr h), marks_length_pos N hstart hz hne⟩

variable {ι : Type} [Finite ι] {p q : ι → ℂ} {r : ι → ℝ}

/-- Refine the actual chamber order at the band-end and rim contacts.
Each finer real interval admits a continuous lift into its attaching
piece. The finer order starts at the same middle seam as the coarse order. -/
theorem exists_fine_chamber_interval_lifts
    (F : ∀ i, (LevelInterval (r i) × unitInterval) ≃ₜ ↥(closedBand (p i) (q i) (r i)))
    (hF : ∀ i t u, chordSide (p i) (q i) (F i (t, u)).val = t.val ∧
      ((F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1))
    (hd : Pairwise fun i j => Disjoint (closedBand (p i) (q i) (r i)) (closedBand (p j) (q j) (r j)))
    (hr : ∀ i, 0 < r i) (hpq : ∀ i, p i ≠ q i)
    (s : ι → Bool) (hs : (strictChamber p q r s).Nonempty)
    (D : ChamberSectorOrder (closure (strictChamber p q r s)) (chamberMiddleEnds F hr s)) :
    ∃ (T : Set UnitAddCircle) (N : PeriodMarks T),
      (fun z => (D.chart z).val) ⁻¹' chamberMiddleEnds F hr s ⊆ T ∧
      N.start = D.marks.start ∧
      ∃ lift : ∀ j, sectorInterval N j → BandAttachment F, (∀ j, Continuous (lift j)) ∧
        ∀ j (x : sectorInterval N j), attachedBandMap F (fun k t u => (hF k t u).2) (lift j x) =
          includeComplex (D.chart (circlePoint x.val)).val := by
  classical
  let M := range (fun z : ι × Bool × Fin 3 =>
    (F z.1 (extremeLevel (hr z.1) z.2.1, transverseMarks z.2.2)).val)
  obtain ⟨U, N, hchart, hstart, hmid, hM, hpos⟩ :=
    exists_anchored_fine_order D M (finite_range _) (finite_range _)
  have hlift (j : Fin (N.marks.length + 1)) :
      ∃ lift : sectorInterval N.marks j → BandAttachment F, Continuous lift ∧
        ∀ x, attachedBandMap F (fun k t u => (hF k t u).2) (lift x) =
          includeComplex (N.chart (circlePoint x.val)).val := by
    let a := chamberSectorPath N j
    let V := a '' Ioo (0 : unitInterval) 1
    have hV : V ⊆ frontier (closure (strictChamber p q r s)) \ U := by
      intro x hx
      rw [← chamber_sector_open_cover N]
      exact mem_iUnion.mpr ⟨j, hx⟩
    have h01 : (0 : unitInterval) < 1 := by
      change (0 : ℝ) < 1
      exact zero_lt_one
    obtain ⟨k, hk⟩ := exists_closed_piece_of_connected_arc V
      ((nonempty_Ioo.mpr h01).image a)
      (isPreconnected_Ioo.image a a.continuous.continuousOn)
      (frontierPiece F s) (frontierPiece_closed F s)
      (fun x hx => frontierPiece_cover F s hr hpq hs (hV hx).1) (by
        intro k l hkl
        apply Set.disjoint_left.mpr
        intro x hx hx'
        exact (hV hx).2 (hM (frontierPiece_inter_marks F s hr hF hd hkl hx')))
    have hai : Function.Injective a := by
      intro t u h
      have hval : (N.chart (gapPath N.marks j t)).val = (N.chart (gapPath N.marks j u)).val := h
      exact gapPath_injective N.marks hpos j (N.chart.injective (Subtype.ext hval))
    obtain ⟨f, hf, _, he⟩ := exists_chamber_arc_attachment F (fun k t u => (hF k t u).2)
      s a hai k hk
    obtain ⟨E, hE⟩ := exists_sector_interval_chart N.marks j
    refine ⟨f ∘ E.symm, hf.comp E.symm.continuous, ?_⟩
    intro x
    have hx : Path.segment (N.marks.cuts j.castSucc) (N.marks.cuts j.succ) (E.symm x) = x.val :=
      (hE (E.symm x)).symm.trans (congrArg (fun y : sectorInterval N.marks j => y.val) (E.apply_symm_apply x))
    change attachedBandMap F (fun k t u => (hF k t u).2) (f (E.symm x)) = _
    rw [he]
    change includeComplex (N.chart (circlePoint (Path.segment _ _ (E.symm x)))).val = _
    rw [hx]
  choose lift hc he using hlift
  refine ⟨(fun z => (N.chart z).val) ⁻¹' U, N.marks, ?_, hstart, lift, hc, ?_⟩
  · intro z hz
    change (N.chart z).val ∈ U
    rw [hchart]
    exact hmid hz
  · intro j x
    rw [← hchart]
    exact he j x

/-- Lift every maximal sector of the actual chamber to the source
band attachment, using the same fine order and the original parameters. -/
theorem exists_chamber_sector_lifts
    (F : ∀ i, (LevelInterval (r i) × unitInterval) ≃ₜ ↥(closedBand (p i) (q i) (r i)))
    (hF : ∀ i t u, chordSide (p i) (q i) (F i (t, u)).val = t.val ∧
      ((F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1))
    (hd : Pairwise fun i j => Disjoint (closedBand (p i) (q i) (r i)) (closedBand (p j) (q j) (r j)))
    (hr : ∀ i, 0 < r i) (hpq : ∀ i, p i ≠ q i)
    (s : ι → Bool) (hs : (strictChamber p q r s).Nonempty)
    (D : ChamberSectorOrder (closure (strictChamber p q r s)) (chamberMiddleEnds F hr s)) :
    ∃ lift : ∀ i, sectorInterval D.marks i → BandAttachment F, (∀ i, Continuous (lift i)) ∧
      ∀ i (x : sectorInterval D.marks i), attachedBandMap F (fun k t u => (hF k t u).2) (lift i x) =
        includeComplex (D.chart (circlePoint x.val)).val := by
  classical
  obtain ⟨T, N, hmarks, hstart, lift, hc, hp⟩ := exists_fine_chamber_interval_lifts F hF hd hr hpq s hs D
  have h (i : Fin (D.marks.length + 1)) :
      ∃ g : sectorInterval D.marks i → BandAttachment F, Continuous g ∧
        ∀ x, attachedBandMap F (fun k t u => (hF k t u).2) (g x) =
          includeComplex (D.chart (circlePoint x.val)).val := by
    obtain ⟨g, hg, he, _⟩ :=
      exists_real_chamber_sector_lift F hF hd hr hpq s hs D N hmarks hstart i lift hc hp
    exact ⟨g, hg, he⟩
  choose g hg he using h
  exact ⟨g, hg, he⟩

end Bolza.CutMeshPlanarNormalFineChamberLifts
