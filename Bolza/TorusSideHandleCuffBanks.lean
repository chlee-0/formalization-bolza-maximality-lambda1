/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutTopologyTruncation
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusSideHandleCuffBanks

open Set Topology
open PaperSkeleton.BersDraft
open PaperSkeleton.BersDraft.CutTopologyCuffCylinder (Radial)
open PaperSkeleton.BersDraft.CutTopologyTruncation (signedRadius)

variable {Y : Type*} [TopologicalSpace Y] {T : Set Y}

/-- Regard a cuff cylinder chart as a map into the ambient surface. -/
def ambient (E : Radial × UnitAddCircle ≃ₜ T) (p : Radial × UnitAddCircle) : Y := (E p).val

/-- The part removed to form the compact single-cuff truncation. -/
def centralBand (E : Radial × UnitAddCircle ≃ₜ T) : Set Y := ambient E '' {p | |p.1.val| < 1}

/-- The anchor on a signed bank at the fixed angular coordinate zero. -/
def bankAnchor (E : Radial × UnitAddCircle ≃ₜ T) (b : Bool) : Y := ambient E (signedRadius b, 0)

private def signedRadiusRange (b : Bool) : Set ℝ :=
  if b then Ioo 0 2 else Ioo (-2) 0

private theorem signedRadiusRange_connected (b : Bool) : IsConnected (signedRadiusRange b) := by
  cases b
  · change IsConnected (Ioo (-2 : ℝ) 0)
    exact isConnected_Ioo (by norm_num)
  · change IsConnected (Ioo (0 : ℝ) 2)
    exact isConnected_Ioo (by norm_num)

private def includeRadius (b : Bool) (r : signedRadiusRange b) : Radial :=
  ⟨r.val, by
    cases b
    · have hr : (r : ℝ) ∈ Ioo (-2 : ℝ) 0 := r.property
      exact ⟨hr.1, hr.2.trans (by norm_num)⟩
    · have hr : (r : ℝ) ∈ Ioo (0 : ℝ) 2 := r.property
      exact ⟨(by norm_num : (-2 : ℝ) < 0).trans hr.1, hr.2⟩⟩

private theorem includeRadius_ne_center (b : Bool) (r : signedRadiusRange b) :
    includeRadius b r ≠ CutTopologyCuffCylinder.center := by
  intro h
  have he : (r : ℝ) = 0 := congrArg Subtype.val h
  cases b
  · have hr : (r : ℝ) ∈ Ioo (-2 : ℝ) 0 := r.property
    exact hr.2.ne he
  · have hr : (r : ℝ) ∈ Ioo (0 : ℝ) 2 := r.property
    exact hr.1.ne' he

/-- Each signed half of the chart, including its bank. -/
@[no_expose] def signedTube (E : Radial × UnitAddCircle ≃ₜ T) (b : Bool) : Set Y :=
  range (fun p : signedRadiusRange b × UnitAddCircle => ambient E (includeRadius b p.1, p.2))

/-- The signed half is connected by the actual cylinder chart. -/
theorem signedTube_connected (E : Radial × UnitAddCircle ≃ₜ T) (b : Bool) :
    IsConnected (signedTube E b) := by
  letI signedConnected : ConnectedSpace (signedRadiusRange b) :=
    isConnected_iff_connectedSpace.mp (signedRadiusRange_connected b)
  have hR : Continuous (includeRadius b) := continuous_subtypeVal.subtype_mk _
  have hc : Continuous (fun p : signedRadiusRange b × UnitAddCircle =>
      ambient E (includeRadius b p.1, p.2)) :=
    (continuous_subtypeVal.comp E.continuous).comp ((hR.comp continuous_fst).prodMk continuous_snd)
  exact isConnected_range hc

theorem bankAnchor_mem_signedTube (E : Radial × UnitAddCircle ≃ₜ T) (b : Bool) :
    bankAnchor E b ∈ signedTube E b := by
  let r : signedRadiusRange b := ⟨(signedRadius b).val, by
    cases b <;> norm_num [signedRadius, signedRadiusRange, mem_Ioo]⟩
  exact ⟨(r, 0), rfl⟩

theorem bankAnchor_mem_truncation (E : Radial × UnitAddCircle ≃ₜ T) (b : Bool) :
    bankAnchor E b ∈ (centralBand E)ᶜ := by
  rintro ⟨p, hp, he⟩
  have hr := congrArg (fun u : Radial × UnitAddCircle => u.1.val) (E.injective (Subtype.ext he))
  change p.1.val = (signedRadius b).val at hr
  change |p.1.val| < (1 : ℝ) at hp
  rw [hr] at hp
  cases b <;> norm_num [signedRadius] at hp

/-- The half-tube stays off the central circle of the same chart. -/
theorem signedTube_subset_compl (E : Radial × UnitAddCircle ≃ₜ T) (K : Set Y)
    (hcenter : range (fun θ : UnitAddCircle => ambient E (CutTopologyCuffCylinder.center, θ)) = K)
    (b : Bool) :
    signedTube E b ⊆ Kᶜ := by
  rintro _ ⟨⟨r, θ⟩, rfl⟩ h
  rw [← hcenter] at h
  obtain ⟨φ, he⟩ := h
  have hR := congrArg Prod.fst (E.injective (Subtype.ext he))
  exact includeRadius_ne_center b r hR.symm

/-- Every point off the central circle in the tube has one of its two
radial signs. -/
theorem tube_compl_subset (E : Radial × UnitAddCircle ≃ₜ T) (K : Set Y)
    (hcenter : range (fun θ : UnitAddCircle => ambient E (CutTopologyCuffCylinder.center, θ)) = K) :
    T ∩ Kᶜ ⊆ signedTube E false ∪ signedTube E true := by
  rintro z ⟨hz, hzK⟩
  obtain ⟨⟨r, θ⟩, hr⟩ := E.surjective ⟨z, hz⟩
  have he : ambient E (r, θ) = z := congrArg Subtype.val hr
  have hzero : r.val ≠ 0 := by
    intro h
    have hR : r = CutTopologyCuffCylinder.center := Subtype.ext h
    apply hzK
    rw [← hcenter]
    subst r
    exact ⟨θ, he⟩
  rcases lt_or_gt_of_ne hzero with hneg | hpos
  · let s : signedRadiusRange false := ⟨r.val, (show r.val ∈ Ioo (-2 : ℝ) 0 from ⟨r.property.1, hneg⟩)⟩
    have hs : includeRadius false s = r := Subtype.ext rfl
    refine Or.inl ⟨(s, θ), ?_⟩
    change ambient E (includeRadius false s, θ) = z
    rw [hs, he]
  · let s : signedRadiusRange true := ⟨r.val, (show r.val ∈ Ioo (0 : ℝ) 2 from ⟨hpos, r.property.2⟩)⟩
    have hs : includeRadius true s = r := Subtype.ext rfl
    refine Or.inr ⟨(s, θ), ?_⟩
    change ambient E (includeRadius true s, θ) = z
    rw [hs, he]

/-- The compact truncation lies off the central circle. -/
theorem truncation_subset_compl (E : Radial × UnitAddCircle ≃ₜ T) (K : Set Y)
    (hcenter : range (fun θ : UnitAddCircle => ambient E (CutTopologyCuffCylinder.center, θ)) = K) :
    (centralBand E)ᶜ ⊆ Kᶜ := by
  intro z hz hk
  rw [← hcenter] at hk
  obtain ⟨θ, rfl⟩ := hk
  exact hz ⟨(CutTopologyCuffCylinder.center, θ), by change |(0 : ℝ)| < 1; norm_num, rfl⟩

end Bolza.TorusSideHandleCuffBanks
