/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4AmbientJointDiskRimSplice
public import Bolza.G4AmbientJointDiskRimGivenCut
import all Bolza.G4AmbientJointDiskRimFootSplit

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AmbientJointDiskRimSpliceTrace

open Set TauCeti
open G4AmbientJointDiskRimGivenCut (closed_cut_on)
open G4AmbientJointDiskRimSplice (exists_spliced_sector_paths)
open G4AmbientJointDiskRimFootSplit (range_eq_two_spans)
open PaperSkeleton.MetricPants.PlanarCrosscutExhaustion.Domain (inside)
open PaperSkeleton.MetricPants.PlanarCrosscutExhaustion.Inputs (CuffArcs)

private theorem cut_endpoints {J : Set ℂ} {x y : ℂ} (p : Path x y)
    (hp : p.IsCrosscut (inside J)) : range p ∩ J ⊆ {x, y} := by
  intro z hz
  by_contra h
  have hmid : z ∈ p '' Ioo (0 : unitInterval) 1 := by
    rw [Path.image_Ioo_eq_range_sdiff_endpoints hp.injective]
    exact ⟨hz.1, h⟩
  obtain ⟨v, hv, rfl⟩ := hmid
  exact (hp.mapsTo_interior hv).2 hz.2

private theorem span_on_bank {J S : Set ℂ} {x y : ℂ} (C : CuffArcs J x y)
    (p : Path x y) (hp : p.IsCrosscut (inside J)) (i : Bool)
    (hJ : S ⊆ J) (hY : y ∉ S)
    (hS : S ⊆ range p ∪ range (C.arc i)) : S ⊆ range (C.arc i) := by
  intro z hz
  rcases hS hz with h | h
  · rcases cut_endpoints p hp ⟨h, hJ hz⟩ with rfl | h'
    · exact (C.arc i).source_mem_range
    · obtain rfl := mem_singleton_iff.mp h'
      exact (hY hz).elim
  · exact h

private theorem exact_half_trace {J D L R : Set ℂ} {x y : ℂ} (C : CuffArcs J x y)
    (i : Bool) (hD : L ∪ R = D) (hL : L ⊆ range (C.arc i))
    (hR : R ⊆ range (C.arc (!i))) (hx : x ∈ L) (hy : y ∉ D) :
    D ∩ range (C.arc i) = L := by
  have hends : range (C.arc i) ∩ range (C.arc (!i)) = {x, y} := by
    cases i
    · exact C.inter_eq
    · exact (inter_comm _ _).trans C.inter_eq
  refine Subset.antisymm ?_ (fun _ hz => ⟨hD.subset (Or.inl hz), hL hz⟩)
  intro z hz
  rcases hD.symm.subset hz.1 with h | h
  · exact h
  · rcases hends.subset ⟨hz.2, hR h⟩ with rfl | h'
    · exact hx
    · obtain rfl := mem_singleton_iff.mp h'
      exact (hy hz.1).elim

private theorem restrict_trace {J K T A D L : Set ℂ}
    (hTK : T ∩ filledHull J = A) (hK : K ⊆ filledHull J) (hKJ : K ∩ J = D)
    (hAJ : A ⊆ J) (hAK : A ∩ D = L) {N : Set ℂ} (hN : N ⊆ K) :
    (T ∪ N) ∩ K = L ∪ N := by
  have h : T ∩ K = A ∩ D := by
    apply Subset.antisymm
    · intro z hz
      have ha := hTK.subset ⟨hz.1, hK hz.2⟩
      exact ⟨ha, hKJ.subset ⟨hz.2, hAJ ha⟩⟩
    · intro z hz
      exact ⟨(hTK.symm.subset hz.1).1, (hKJ.symm.subset hz.2).1⟩
  rw [union_inter_distrib_right, h, hAK, inter_eq_left.mpr hN]

/-- A splice preserves the exact trace of the old collar band in each
of the two new closed sectors. Add the same short arm span to the old
band and to both of its traces. -/
theorem exists_splice_with_traces {J W T : Set ℂ} (hJ : IsJordanCurve J) (hW : IsOpen W)
    {x y l r : ℂ} (p : Path x y) (hp : p.IsCrosscut (inside J))
    (a : Path l r) (hai : Function.Injective a)
    (ha : range a ⊆ J) (haW : range a ⊆ W) (hT : T ∩ filledHull J = range a)
    {u : unitInterval} (hu₀ : 0 < u) (hu₁ : u < 1) (hx : a u = x) (hy : y ∉ W) :
    ∃ (C : CuffArcs J x y) (i : Bool) (s : unitInterval)
      (b : Path l (p s)) (c : Path (p s) r),
      let S (j : Bool) := range p ∪ range (C.arc j)
      let K (j : Bool) := filledHull (S j)
      let N := p '' Icc 0 s
      0 < s ∧ s < 1 ∧ (∀ j, IsJordanCurve (S j)) ∧
      K i ∪ K (!i) = filledHull J ∧ K i ∩ K (!i) = range p ∧
      Function.Injective b ∧ Function.Injective c ∧
      range b ⊆ S i ∩ W ∧ range c ⊆ S (!i) ∩ W ∧
      (T ∪ N) ∩ K i = range b ∧ (T ∪ N) ∩ K (!i) = range c := by
  obtain ⟨C, i, s, b, c, hs₀, hs₁, hS, hb, hc, hbW, hcW, hbe, hce⟩ :=
    exists_spliced_sector_paths hJ hW p hp a hai ha haW hu₀ hu₁ hx hy
  let S (j : Bool) := range p ∪ range (C.arc j)
  let K (j : Bool) := filledHull (S j)
  let N := p '' Icc 0 s
  let L := a '' Icc 0 u
  let R := a '' Icc u 1
  obtain ⟨hcover, hmeet, hK⟩ := closed_cut_on hJ p hp C
  change K false ∪ K true = _ at hcover
  change K false ∩ K true = _ at hmeet
  change ∀ j, K j ∩ J = _ at hK
  have hD : L ∪ R = range a := by
    change a '' Icc 0 u ∪ a '' Icc u 1 = range a
    rw [← Path.range_subpath_of_le a 0 u hu₀.le, ← Path.range_subpath_of_le a u 1 hu₁.le]
    exact range_eq_two_spans a hu₀ hu₁
  have hnot : y ∉ range a := fun h => hy (haW h)
  have hLa : L ⊆ range a := image_subset_range _ _
  have hRa : R ⊆ range a := image_subset_range _ _
  have hL : L ⊆ range (C.arc i) := span_on_bank C p hp i
    (hLa.trans ha) (fun h => hnot (hLa h)) (fun _ h => (hbW (hbe.symm.subset (Or.inl h))).1)
  have hR : R ⊆ range (C.arc (!i)) := span_on_bank C p hp (!i)
    (hRa.trans ha) (fun h => hnot (hRa h)) (fun _ h => (hcW (hce.symm.subset (Or.inr h))).1)
  have hTL := exact_half_trace C i hD hL hR ⟨u, ⟨hu₀.le, le_rfl⟩, hx⟩ hnot
  have hTR := exact_half_trace C (!i) ((union_comm _ _).trans hD) hR
    (by simpa only [Bool.not_not] using hL) ⟨u, ⟨le_rfl, hu₁.le⟩, hx⟩ hnot
  have hu' : K i ∪ K (!i) = filledHull J := by
    cases i
    · exact hcover
    · exact (union_comm _ _).trans hcover
  have hm' : K i ∩ K (!i) = range p := by
    cases i
    · exact hmeet
    · exact (inter_comm _ _).trans hmeet
  have hN (j : Bool) : N ⊆ K j :=
    (image_subset_range _ _).trans (subset_union_left.trans subset_filledHull)
  refine ⟨C, i, s, b, c, hs₀, hs₁, hS, hu', hm', hb, hc, hbW, hcW, ?_, ?_⟩
  · exact (restrict_trace hT (subset_union_left.trans hu'.subset) (hK i) ha hTL (hN i)).trans
      hbe.symm
  · exact (restrict_trace hT (subset_union_right.trans hu'.subset) (hK (!i)) ha hTR (hN (!i))).trans
      ((union_comm _ _).trans hce.symm)

end Bolza.G4AmbientJointDiskRimSpliceTrace
