/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.PlanarCrosscutExhaustion.Inputs
import TauCeti.Analysis.Complex.Conformal.Jordan.Approach
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Convex

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PeakTraceLemmasPlanarReturn

open Set Metric TauCeti
open PaperSkeleton.MetricPants.PlanarCrosscutExhaustion.Domain
open PaperSkeleton.MetricPants.PlanarCrosscutExhaustion.Inputs

/-- The compact planar pants includes the three cuffs. -/
def closedRoundPant (O : Set ℂ) (c : Bool → ℂ) (r : Bool → ℝ) : Set ℂ :=
  filledHull O \ (ball (c false) (r false) ∪ ball (c true) (r true))

theorem filledHull_subset_of_inside_subset {J K : Set ℂ}
    (hJ : IsJordanCurve J) (hK : IsJordanCurve K) (h : inside J ⊆ inside K) :
    filledHull J ⊆ filledHull K := by
  rw [← hJ.closure_filledHull_sdiff, ← hK.closure_filledHull_sdiff]
  exact closure_mono h

theorem filledDisk_homeomorph {J : Set ℂ} (hJ : IsJordanCurve J) :
    Nonempty (filledHull J ≃ₜ closedBall (0 : ℂ) 1) := by
  have hf : IsJordanCurve (frontier (inside J)) := hJ.frontier_filledHull_sdiff.symm ▸ hJ
  obtain ⟨_, _, _, _, e, _⟩ :=
    exists_homeomorph_closedBall_closure_of_isJordanCurve_frontier
      (inside_open hJ) hJ.isConnected_filledHull_sdiff (inside_bounded hJ) hf
  exact ⟨(Homeomorph.setCongr hJ.closure_filledHull_sdiff.symm).trans e.symm⟩

/-- A closed path in a filled Jordan disk contracts in every receiving
space in which the entire disk can be mapped continuously. -/
theorem null_of_filledDisk {S : Type*} [TopologicalSpace S]
    {J U : Set ℂ} (hJ : IsJordanCurve J) (hJU : filledHull J ⊆ U)
    (f : C(U, S)) {x : ℂ} (L : Path x x) (hL : range L ⊆ filledHull J)
    {y : S} (P : Path y y)
    (hP : ∀ t, f ⟨L t, hJU (hL (mem_range_self t))⟩ = P t) :
    P.Homotopic (Path.refl y) := by
  obtain ⟨e⟩ := filledDisk_homeomorph hJ
  letI diskContractible : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  letI : ContractibleSpace (filledHull J) := e.contractibleSpace
  let z : filledHull J := ⟨x, hL L.source_mem_range⟩
  let Q : Path z z :=
    ⟨⟨fun t => ⟨L t, hL (mem_range_self t)⟩, L.continuous.subtype_mk _⟩,
      Subtype.ext L.source, Subtype.ext L.target⟩
  let F : C(filledHull J, S) :=
    ⟨fun w => f ⟨w.val, hJU w.property⟩,
      f.continuous.comp (continuous_subtypeVal.subtype_mk _)⟩
  have hbase : y = F z := (P.source.symm.trans (hP 0).symm).trans
    (congrArg F (show Q 0 = z from Q.source))
  have hp : ((Q.map F.continuous).cast hbase hbase) = P := by
    ext t
    exact hP t
  have hq : (((Path.refl z).map F.continuous).cast hbase hbase) = Path.refl y := by
    ext t
    exact hbase.symm
  obtain ⟨H⟩ := ((SimplyConnectedSpace.paths_homotopic Q (Path.refl z)).map F).pathCast hbase hbase
  exact ⟨H.cast hp hq⟩

/-- The Jordan interiors bounded by an outer-to-outer leg and the two
rim arcs partition the slit outer disk. -/
theorem split_return {O : Set ℂ} {x y : ℂ} (rim : CuffArcs O x y)
    (P : Path x y) (hP : P.IsCrosscut (inside O)) :
    let J := fun b => range P ∪ range (rim.arc b)
    (∀ b, IsJordanCurve (J b)) ∧
      Disjoint (inside (J false)) (inside (J true)) ∧
      inside (J false) ∪ inside (J true) = inside O \ range P := by
  have hO := rim.isJordanCurve
  have hf : frontier (inside O) = O := hO.frontier_filledHull_sdiff
  have hr (b : Bool) : range (rim.arc b) ⊆ frontier (inside O) :=
    hf.symm ▸ rim.range_subset b
  exact ⟨fun b => hP.isJordanCurve_range_union_range (inside_open hO) (rim.injective b) (hr b),
    hP.disjoint_and_union_filledHull_sdiff (inside_open hO) (inside_bounded hO) (hf.symm ▸ hO)
      (rim.injective false) (rim.injective true) (hr false) (hr true) rim.inter_eq⟩

theorem filledHull_disjoint_of_inside_disjoint {J V : Set ℂ}
    (hJ : IsJordanCurve J) (hV : IsOpen V) (hd : Disjoint (inside J) V) :
    Disjoint (filledHull J) V := by
  rw [← hJ.closure_filledHull_sdiff]
  refine disjoint_left.mpr fun z hz hv => ?_
  obtain ⟨w, hwV, hwJ⟩ := (_root_.mem_closure_iff.mp hz) V hV hv
  exact disjoint_left.mp hd hwJ hwV

/-- Both holes cannot be on the same side of a returning leg whose two
closures are essential on the surface. Each filled hole is inside one
of the two Jordan disks, and the two disks receive different holes. -/
theorem holes_separated_of_essential_returns {S : Type*} [TopologicalSpace S]
    {O : Set ℂ} (c : Bool → ℂ) (r : Bool → ℝ) (hr : ∀ k, 0 < r k)
    (hO : ∀ k, closedBall (c k) (r k) ⊆ inside O)
    {x y : ℂ} (rim : CuffArcs O x y) (P : Path x y) (hP : P.IsCrosscut (inside O))
    (hp : ∀ k, Disjoint (range P) (closedBall (c k) (r k)))
    (f : C(closedRoundPant O c r, S))
    (hmem : ∀ b t, (P.trans (rim.arc b).symm) t ∈ closedRoundPant O c r)
    {u : S} (Q : Bool → Path u u)
    (hq : ∀ b t, f ⟨(P.trans (rim.arc b).symm) t, hmem b t⟩ = Q b t)
    (hess : ∀ b, ¬ (Q b).Homotopic (Path.refl u)) :
    let J := fun b => range P ∪ range (rim.arc b)
    ∃ b : Bool, closedBall (c false) (r false) ⊆ inside (J b) ∧
      closedBall (c true) (r true) ⊆ inside (J (!b)) := by
  let J := fun b => range P ∪ range (rim.arc b)
  obtain ⟨hJ, hdis, hsplit⟩ := split_return rim P hP
  have hside (s : Bool) : inside (J s) ⊆ inside O := by
    have hslit : inside (J s) ⊆ inside O \ range P := by
      cases s
      · exact subset_union_left.trans hsplit.subset
      · exact subset_union_right.trans hsplit.subset
    exact hslit.trans sdiff_subset
  have place (k : Bool) : ∃ s : Bool, closedBall (c k) (r k) ⊆ inside (J s) := by
    have hc : IsConnected (closedBall (c k) (r k)) :=
      (convex_closedBall _ _).isConnected ⟨c k, mem_closedBall_self (hr k).le⟩
    have hcov : closedBall (c k) (r k) ⊆ inside (J false) ∪ inside (J true) := by
      rw [hsplit]
      exact fun z hz => ⟨hO k hz, fun h => disjoint_left.mp (hp k) h hz⟩
    rcases subset_one_side hc (inside_open (hJ false)) (inside_open (hJ true)) hdis hcov with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  obtain ⟨i, hi⟩ := place false
  obtain ⟨j, hj⟩ := place true
  have hneq : j ≠ i := by
    intro hej
    have hd : Disjoint (inside (J (!i))) (inside (J i)) := by
      cases i
      · exact hdis.symm
      · exact hdis
    have hd' := filledHull_disjoint_of_inside_disjoint (hJ (!i)) (inside_open (hJ i)) hd
    have hfill : filledHull (J (!i)) ⊆ closedRoundPant O c r := by
      intro z hz
      refine ⟨filledHull_subset_of_inside_subset (hJ (!i)) rim.isJordanCurve (hside (!i)) hz, ?_⟩
      rintro (h | h)
      · exact disjoint_left.mp hd' hz (hi (ball_subset_closedBall h))
      · exact disjoint_left.mp hd' hz (hej ▸ (hj (ball_subset_closedBall h)))
    have hloop : range (P.trans (rim.arc (!i)).symm) ⊆ filledHull (J (!i)) := by
      rw [Path.trans_range, Path.symm_range]
      exact subset_filledHull
    exact hess (!i) (null_of_filledDisk (hJ (!i)) hfill f _ hloop (Q (!i)) (hq (!i)))
  have hj' : j = !i := by
    cases i <;> cases j
    · exact (hneq rfl).elim
    · rfl
    · rfl
    · exact (hneq rfl).elim
  exact ⟨i, hi, hj' ▸ hj⟩

end Bolza.PeakTraceLemmasPlanarReturn
