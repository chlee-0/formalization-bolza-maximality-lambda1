/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.PlanarCrosscutExhaustion.Domain
public import Bolza.G4TorusSidesReturnSpan

@[expose] public section
set_option autoImplicit false

namespace Bolza.G4AmbientJointDiskCornerSector

open Set TauCeti
open PaperSkeleton.MetricPants.PlanarCrosscutExhaustion.Domain

private theorem ends_on_sector_rim (F : C(ℝ, ℂ)) {a b : ℝ} (hab : a < b)
    {J : Set ℂ} (hJ : IsJordanCurve J) (hspan : F '' Ioo a b ⊆ inside J)
    (ha : F a ∉ inside J) (hb : F b ∉ inside J) : F a ∈ J ∧ F b ∈ J := by
  have hcl : F '' Icc a b ⊆ filledHull J := by
    rw [← closure_Ioo hab.ne, ← hJ.closure_filledHull_sdiff]
    exact (image_closure_subset_closure_image F.continuous).trans (closure_mono hspan)
  have ha' := hcl (mem_image_of_mem F (show a ∈ Icc a b from ⟨le_rfl, hab.le⟩))
  have hb' := hcl (mem_image_of_mem F (show b ∈ Icc a b from ⟨hab.le, le_rfl⟩))
  by_cases haJ : F a ∈ J
  · by_cases hbJ : F b ∈ J
    · exact ⟨haJ, hbJ⟩
    · exact (hb ⟨hb', hbJ⟩).elim
  · exact (ha ⟨ha', haJ⟩).elim

/-- A remaining arm whose open span misses the first seams lies in
one of the two Jordan sectors. Its original endpoints are on that
sector's rim, even when one is a foot of a first seam. -/
theorem exists_span_in_one_sector (F : C(ℝ, ℂ)) {a b : ℝ} (hab : a < b)
    {J K : Set ℂ} (hJ : IsJordanCurve J) (hK : IsJordanCurve K)
    (hdis : Disjoint (inside J) (inside K))
    (hspan : F '' Ioo a b ⊆ inside J ∪ inside K)
    (ha : F a ∉ inside J ∪ inside K) (hb : F b ∉ inside J ∪ inside K) :
    ∃ i : Bool, let R := if i then K else J
      F a ∈ R ∧ F b ∈ R ∧ F '' Ioo a b ⊆ inside R := by
  have hc : IsConnected (F '' Ioo a b) :=
    (isConnected_Ioo hab).image F F.continuous.continuousOn
  rcases subset_one_side hc (inside_open hJ) (inside_open hK) hdis hspan with hs | hs
  · obtain ⟨ha', hb'⟩ := ends_on_sector_rim F hab hJ hs
      (fun h => ha (Or.inl h)) (fun h => hb (Or.inl h))
    exact ⟨false, ha', hb', hs⟩
  · obtain ⟨ha', hb'⟩ := ends_on_sector_rim F hab hK hs
      (fun h => ha (Or.inr h)) (fun h => hb (Or.inr h))
    exact ⟨true, ha', hb', hs⟩

end Bolza.G4AmbientJointDiskCornerSector
