/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4AmbientJointDiskRimSectorCut
import Bolza.G4AmbientJointDiskRimFootSpans
import Bolza.G4AmbientJointDiskRimFootSplit
import Bolza.PaperSkeleton.MetricPants.ReferencePathJoin
import all Bolza.G4TorusSidesCrosscutTrim

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AmbientJointDiskRimSplice

open Set TauCeti
open G4AmbientJointDiskRimSectorCut (split_sector)
open G4AmbientJointDiskRimFootSpans (exists_initial_span)
open G4AmbientJointDiskRimFootSplit (split_at_inner_foot)
open G4TorusSidesCrosscutTrim (subpath_injective)
open PaperSkeleton.MetricPants.PlanarCrosscutExhaustion.Domain (inside)
open PaperSkeleton.MetricPants.PlanarCrosscutExhaustion.Inputs (CuffArcs)
open PaperSkeleton.MetricPants.ReferencePathJoin (trans_injective)

private theorem initial_span_hits_rim_at_foot {J : Set ℂ} {x y : ℂ}
    (p : Path x y) (hp : p.IsCrosscut (inside J))
    {s : unitInterval} (hs : s < 1) :
    (p '' Icc 0 s) ∩ J ⊆ {x} := by
  rintro z ⟨⟨v, hv, rfl⟩, hz⟩
  rcases eq_or_lt_of_le hv.1 with hv₀ | hv₀
  · exact mem_singleton_iff.mpr (hv₀ ▸ p.source)
  · exact ((hp.mapsTo_interior ⟨hv₀, hv.2.trans_lt hs⟩).2 hz).elim

/-- Insert one outgoing arm at its actual shared foot. Cutting the
sector divides its boundary path at that foot. Both new paths use
the same initial arm span and therefore the same new mark. -/
theorem exists_spliced_sector_paths {J W : Set ℂ} (hJ : IsJordanCurve J) (hW : IsOpen W)
    {x y l r : ℂ} (p : Path x y) (hp : p.IsCrosscut (inside J))
    (a : Path l r) (hai : Function.Injective a)
    (ha : range a ⊆ J) (haW : range a ⊆ W)
    {u : unitInterval} (hu₀ : 0 < u) (hu₁ : u < 1)
    (hx : a u = x) (hy : y ∉ W) :
    ∃ (C : CuffArcs J x y) (i : Bool) (s : unitInterval)
      (b : Path l (p s)) (c : Path (p s) r),
      0 < s ∧ s < 1 ∧
      (∀ j, IsJordanCurve (range p ∪ range (C.arc j))) ∧
      Function.Injective b ∧ Function.Injective c ∧
      range b ⊆ (range p ∪ range (C.arc i)) ∩ W ∧
      range c ⊆ (range p ∪ range (C.arc (!i))) ∩ W ∧
      range b = a '' Icc 0 u ∪ p '' Icc 0 s ∧
      range c = p '' Icc 0 s ∪ a '' Icc u 1 := by
  obtain ⟨C, hC, _, _⟩ := split_sector hJ hp.source_ne_target p hp
  have hxW : x ∈ W := hx ▸ haW (mem_range_self u)
  obtain ⟨s, hs₀, hs₁, hsW⟩ := exists_initial_span p hW hxW
  obtain ⟨i, hi, hi'⟩ := split_at_inner_foot C a hai ha hu₀ hu₁ hx (fun h => hy (haW h))
  let L := (a.subpath 0 u).cast a.source.symm hx.symm
  let R := (a.subpath u 1).cast hx.symm a.target.symm
  let d := (p.subpath 0 s).cast p.source.symm rfl
  have hL : range L = a '' Icc 0 u := by
    change range ((a.subpath 0 u).cast _ _) = _
    rw [Path.cast_coe, Path.range_subpath_of_le a 0 u hu₀.le]
  have hR : range R = a '' Icc u 1 := by
    change range ((a.subpath u 1).cast _ _) = _
    rw [Path.cast_coe, Path.range_subpath_of_le a u 1 hu₁.le]
  have hd : range d = p '' Icc 0 s := by
    change range ((p.subpath 0 s).cast _ _) = _
    rw [Path.cast_coe, Path.range_subpath_of_le p 0 s hs₀.le]
  have hdJ : range d ∩ J ⊆ {x} := by
    rw [hd]
    exact initial_span_hits_rim_at_foot p hp hs₁
  have hL' : range L ⊆ range a := by
    rw [hL]
    exact image_subset_range _ _
  have hR' : range R ⊆ range a := by
    rw [hR]
    exact image_subset_range _ _
  have hdi : Function.Injective d := subpath_injective p hp.injective hs₀
  let b := L.trans d
  let c := d.symm.trans R
  have hb : range b = a '' Icc 0 u ∪ p '' Icc 0 s := by
    change range (L.trans d) = _
    rw [Path.trans_range, hL, hd]
  have hc : range c = p '' Icc 0 s ∪ a '' Icc u 1 := by
    change range (d.symm.trans R) = _
    rw [Path.trans_range, Path.symm_range, hd, hR]
  refine ⟨C, i, s, b, c, hs₀, hs₁, hC, ?_, ?_, ?_, ?_, hb, hc⟩
  · apply trans_injective L d (subpath_injective a hai hu₀) hdi
    exact fun z hz hzd => mem_singleton_iff.mp (hdJ ⟨hzd, ha (hL' hz)⟩)
  · apply trans_injective d.symm R (hdi.comp unitInterval.symm_involutive.injective)
      (subpath_injective a hai hu₁)
    intro z hz hzr
    rw [Path.symm_range] at hz
    exact mem_singleton_iff.mp (hdJ ⟨hz, ha (hR' hzr)⟩)
  · have hleft : a '' Icc 0 u ⊆ range (C.arc i) := by
      rw [← Path.range_subpath_of_le a 0 u hu₀.le]
      exact hi
    rw [hb]
    apply subset_inter
    · exact union_subset (hleft.trans subset_union_right)
        ((image_subset_range _ _).trans subset_union_left)
    · exact union_subset ((image_subset_range _ _).trans haW) hsW
  · have hright : a '' Icc u 1 ⊆ range (C.arc (!i)) := by
      rw [← Path.range_subpath_of_le a u 1 hu₁.le]
      exact hi'
    rw [hc]
    apply subset_inter
    · exact union_subset ((image_subset_range _ _).trans subset_union_left)
        (hright.trans subset_union_right)
    · exact union_subset hsW ((image_subset_range _ _).trans haW)

end Bolza.G4AmbientJointDiskRimSplice
