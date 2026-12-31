/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4AnnulusSeamArcRanges
import all Bolza.G4TorusSidesCrosscutTrim

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AnnulusSeamArcCharts

open Set Metric TauCeti
open G4TorusSidesCrosscutRim G4AnnulusSeamSectors G4AnnulusSeamArcRanges
open G4TorusSidesCrosscutTrim (subpath_injective subpath_parameter_between)
open PeakTriple.SectorDisk (MarkedDisk)

/-- A whole crosscut of a planar sector expressed in its marked disk
chart. The range equality keeps its original planar trace. -/
structure ChartCut {B R : Set ℂ} (E : MarkedDisk B R) (T : Set ℂ) where
  start : ℂ
  finish : ℂ
  arc : Path start finish
  cut : arc.IsCrosscut (ball (0 : ℂ) 1)
  range_eq : T ∩ B = range (fun t : unitInterval =>
    (E.chart.symm ⟨arc t, cut_subset_disk cut (mem_range_self t)⟩).val)

private theorem exists_chart_cut {B R T : Set ℂ} (E : MarkedDisk B R)
    {a b : ℂ} (u : Path a b) (hi : Function.Injective u)
    (hrange : T ∩ B = range u) (ha : a ∈ R) (hb : b ∈ R)
    (hopen : ∀ t ∈ Ioo (0 : unitInterval) 1, u t ∉ R) : Nonempty (ChartCut E T) := by
  have hB : range u ⊆ B := hrange.symm.subset.trans inter_subset_right
  let w (t : unitInterval) : B := ⟨u t, hB (mem_range_self t)⟩
  have hw : Continuous w := u.continuous.subtype_mk _
  let a' : B := ⟨a, E.rim_subset ha⟩
  let b' : B := ⟨b, E.rim_subset hb⟩
  have h₀ : w 0 = a' := Subtype.ext u.source
  have h₁ : w 1 = b' := Subtype.ext u.target
  let v : Path (E.chart a').val (E.chart b').val :=
    ⟨⟨fun t => (E.chart (w t)).val, continuous_subtypeVal.comp (E.chart.continuous.comp hw)⟩,
      congrArg (fun z : B => (E.chart z).val) h₀,
      congrArg (fun z : B => (E.chart z).val) h₁⟩
  have hv : v.IsCrosscut (ball (0 : ℂ) 1) := by
    apply Path.isCrosscut_def.mpr
    rw [frontier_ball (0 : ℂ) one_ne_zero]
    refine ⟨fun s t h => hi (congrArg (fun z : B => z.val)
      (E.chart.injective (Subtype.ext h))), (E.boundary a').mpr ha, (E.boundary b').mpr hb, ?_⟩
    intro t ht
    apply mem_ball.mpr
    apply lt_of_le_of_ne (mem_closedBall.mp (E.chart (w t)).property)
    intro he
    exact hopen t ht ((E.boundary (w t)).mp (mem_sphere.mpr he))
  refine ⟨⟨_, _, v, hv, ?_⟩⟩
  rw [hrange]
  have hpt (t : unitInterval) :
      (E.chart.symm ⟨v t, cut_subset_disk hv (mem_range_self t)⟩).val = u t := by
    have he : (⟨v t, cut_subset_disk hv (mem_range_self t)⟩ : Disk) = E.chart (w t) :=
      Subtype.ext rfl
    exact congrArg (fun z : B => z.val) ((congrArg E.chart.symm he).trans
      (E.chart.symm_apply_apply (w t)))
  ext z
  exact ⟨fun ⟨t, h⟩ => ⟨t, (hpt t).trans h⟩, fun ⟨t, h⟩ => ⟨t, (hpt t).symm.trans h⟩⟩

private theorem subpath_off_sector_rim {C : Set ℂ} (S : SeamSectors C)
    {a b : ℂ} (u : Path a b) (hu : u.IsCrosscut (ball (0 : ℂ) 1))
    {s t w : unitInterval} (hst : s < t) (hhit : ∀ r : unitInterval, u r ∈ C ↔ r = w)
    (hw : w ∉ Ioo s t) (i : Bool) (r : unitInterval) (hr : r ∈ Ioo (0 : unitInterval) 1) :
    (u.subpath s t) r ∉ C ∪ S.bank i := by
  let v := Set.Icc.convexComb s t r
  have hv : v ∈ Ioo s t := subpath_parameter_between hst hr
  have hvI : v ∈ Ioo (0 : unitInterval) 1 :=
    ⟨(show (0 : unitInterval) ≤ s from s.property.1).trans_lt hv.1,
      hv.2.trans_le (show t ≤ (1 : unitInterval) from t.property.2)⟩
  change u v ∉ C ∪ S.bank i
  rintro (hC | hB)
  · exact hw (((hhit v).mp hC) ▸ hv)
  · have hlt := mem_ball.mp (hu.mapsTo_interior hvI)
    rw [mem_sphere.mp (S.bank_rim i hB)] at hlt
    exact (lt_irrefl (1 : ℝ)) hlt

/-- The clipped subarcs are full crosscuts in the two new marked disk
charts. The original path parameter and seam contact are retained. -/
theorem exists_chart_cuts_of_seam {C : Set ℂ} (S : SeamSectors C)
    (E : ∀ i, MarkedDisk (S.region i) (C ∪ S.bank i))
    {a b : ℂ} (u : Path a b) (hu : u.IsCrosscut (ball (0 : ℂ) 1))
    (t : unitInterval) (ht₀ : 0 < t) (ht₁ : t < 1)
    (hstart : a ∈ S.bank false) (hfinish : b ∈ S.bank true)
    (hhit : ∀ r : unitInterval, u r ∈ C ↔ r = t) :
    ∀ i, Nonempty (ChartCut (E i) (range u)) := by
  obtain ⟨hL, hR⟩ := seam_half_ranges S u hu t ht₀ ht₁ hstart hfinish hhit
  have hmid : u t ∈ C := (hhit t).mpr rfl
  intro i
  cases i
  · exact exists_chart_cut (E false) (u.subpath 0 t) (subpath_injective u hu.injective ht₀)
      hL (by rw [u.source]; exact Or.inr hstart) (Or.inl hmid)
      (subpath_off_sector_rim S u hu ht₀ hhit (fun h => (lt_irrefl t) h.2) false)
  · exact exists_chart_cut (E true) (u.subpath t 1) (subpath_injective u hu.injective ht₁)
      hR (Or.inl hmid) (by rw [u.target]; exact Or.inr hfinish)
      (subpath_off_sector_rim S u hu ht₁ hhit (fun h => (lt_irrefl t) h.1) true)

end Bolza.G4AnnulusSeamArcCharts
