/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4TorusSidesCrosscutSector
public import TauCeti.Analysis.Normed.Module.FilledHull

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AnnulusSeamSectors

open Set Metric TauCeti
open G4TorusSidesCrosscutRim

/-- The two closed sectors of the round disk cut along a proper seam.
Their marked frontiers retain the original rim banks. -/
structure SeamSectors (C : Set ℂ) where
  bank : Bool → Set ℂ
  bank_rim : ∀ i, bank i ⊆ Rim
  jordan : ∀ i, IsJordanCurve (C ∪ bank i)
  cover : filledHull (C ∪ bank false) ∪ filledHull (C ∪ bank true) = Disk
  meet : filledHull (C ∪ bank false) ∩ filledHull (C ∪ bank true) = C

abbrev SeamSectors.region {C : Set ℂ} (S : SeamSectors C) (i : Bool) : Set ℂ :=
  filledHull (C ∪ S.bank i)

theorem SeamSectors.region_subset {C : Set ℂ} (S : SeamSectors C) (i : Bool) :
    S.region i ⊆ Disk := by
  cases i
  · exact subset_union_left.trans S.cover.subset
  · exact subset_union_right.trans S.cover.subset

theorem SeamSectors.disjoint_interiors {C : Set ℂ} (S : SeamSectors C) :
    Disjoint (interior (S.region false)) (interior (S.region true)) := by
  apply disjoint_left.mpr
  intro z h₀ h₁
  have hz : z ∈ C := S.meet.subset ⟨interior_subset h₀, interior_subset h₁⟩
  have hf : z ∈ frontier (S.region false) :=
    (S.jordan false).frontier_filledHull.symm.subset (Or.inl hz)
  exact hf.2 h₀

/-- Jordan sector division supplies closed disk regions on the two
sides of a seam, including when the seam is not straight. -/
theorem exists_seam_sectors {a b : ℂ} (q : Path a b)
    (hq : q.IsCrosscut (ball (0 : ℂ) 1)) : Nonempty (SeamSectors (range q)) := by
  obtain ⟨u, v, hui, hvi, hrim, hends, _, _, _, _⟩ :=
    hq.exists_filledHull_union_filledHull_eq_closedBall
  have hu : range u ⊆ Rim := subset_union_left.trans hrim.subset
  have hv : range v ⊆ Rim := subset_union_right.trans hrim.subset
  let bank (i : Bool) := if i then range v else range u
  refine ⟨⟨bank, ?_, ?_, ?_, ?_⟩⟩
  · intro i
    cases i
    · exact hu
    · exact hv
  · intro i
    cases i
    · exact hq.isJordanCurve_range_union_range_of_subset_sphere hui hu
    · exact hq.isJordanCurve_range_union_range_of_subset_sphere hvi hv
  · exact hq.filledHull_union_filledHull_eq_closedBall hui hvi hu hv hends
  · exact hq.filledHull_inter_filledHull_eq_range_of_subset_sphere hui hvi hu hv hends

end Bolza.G4AnnulusSeamSectors
