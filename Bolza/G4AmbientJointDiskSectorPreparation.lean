/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4AmbientJointDiskContactWindow
public import Bolza.G4AmbientJointDiskFirstSeams
public import Bolza.PeakTriple.AnnularJordan
import Bolza.G4AmbientJointDiskCornerSector
import Bolza.G4AmbientJointDiskWindow
import Bolza.G4TorusSidesPlanarThickening

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AmbientJointDiskSectorPreparation

open Set TauCeti
open G4AmbientJointDiskArmBracket (ArmBracket exists_arm_bracket)
open G4AmbientJointDiskContactWindow (preimage_bank_intervals exists_isolated_contact_window)
open G4AmbientJointDiskFirstSeams (lower_open_arm upper_open_arm exists_cut_along_first_lift)
open G4AmbientJointDiskCornerSector (exists_span_in_one_sector)
open G4AmbientJointDiskWindow (exists_open_joint_window)
open G4TorusSidesJordanBanks (filledHull_marked_banks)
open G4TorusSidesPlanarThickening (exists_thickened_jordan_disk)
open G4TorusSidesReturnRegion (ReturnRegion)
open PeakTriple.AnnularCut (Cut banks)
open PeakTriple.AnnularJordan (walk split_annulus)
open PaperSkeleton.MetricPants.PlanarCrosscutExhaustion.Domain (inside)

private theorem place_second_arms (G : C(ℝ, ℂ)) {s t : ℝ}
    (P : Cut) (hpre : G ⁻¹' filledHull P.inner = uIcc s t)
    (A : ArmBracket G s t (filledHull P.outer))
    (havoid : Disjoint (range G \ filledHull P.inner) (banks P)) :
    ∃ i j k : Bool,
      let J₀ := walk P false (!i)
      let J₁ := walk P true i
      let J := if j then J₁ else J₀
      let K := if k then J₁ else J₀
      IsJordanCurve J₀ ∧ IsJordanCurve J₁ ∧
      Disjoint (inside J₀) (inside J₁) ∧
      inside J₀ ∪ inside J₁ = (inside P.outer \ filledHull P.inner) \ banks P ∧
      G A.low ∈ J ∧ G (min s t) ∈ J ∧ G '' Ioo A.low (min s t) ⊆ inside J ∧
      G (max s t) ∈ K ∧ G A.high ∈ K ∧ G '' Ioo (max s t) A.high ⊆ inside K := by
  obtain ⟨i, hJ₀, hJ₁, hdis, hu⟩ := split_annulus P
  have havoids {a b : ℝ} (h : G '' Ioo a b ⊆ inside P.outer \ filledHull P.inner) :
      G '' Ioo a b ⊆ inside (walk P false (!i)) ∪ inside (walk P true i) := by
    rw [hu]
    intro z hz
    exact ⟨h hz, fun hzB => disjoint_left.mp havoid ⟨image_subset_range _ _ hz, (h hz).2⟩ hzB⟩
  have hinner {x : ℝ} (hx : x ∈ uIcc s t) :
      G x ∉ inside (walk P false (!i)) ∪ inside (walk P true i) := by
    rw [hu]
    exact fun h => h.1.2 (hpre.symm.subset hx)
  have houter {x : ℝ} (hx : G x ∈ frontier (filledHull P.outer)) :
      G x ∉ inside (walk P false (!i)) ∪ inside (walk P true i) := by
    rw [hu]
    exact fun h => h.1.1.2 (P.outerArcs.isJordanCurve.frontier_filledHull.subset hx)
  have hmM : min s t ≤ max s t := (min_le_left s t).trans (le_max_left s t)
  have hO := P.outerArcs.isJordanCurve
  obtain ⟨j, hj⟩ := exists_span_in_one_sector G A.low_lt hJ₀ hJ₁ hdis
    (havoids (lower_open_arm G hO hpre A)) (houter A.low_frontier) (hinner ⟨le_rfl, hmM⟩)
  obtain ⟨k, hk⟩ := exists_span_in_one_sector G A.high_gt hJ₀ hJ₁ hdis
    (havoids (upper_open_arm G hO hpre A)) (hinner ⟨hmM, le_rfl⟩) (houter A.high_frontier)
  exact ⟨i, j, k, hJ₀, hJ₁, hdis, hu, hj.1, hj.2.1, hj.2.2, hk.1, hk.2.1, hk.2.2⟩

/-- The four first-exit arms of the two retained lifts are placed in
the exterior annulus. The first pair cuts the annulus into Jordan
sectors. Each remaining arm lies in one sector with its original
endpoints on that sector's rim. The supplied smaller open window
omits all traces beyond the four first exits. -/
theorem exists_sectors_with_corner_arms {Y ι κ : Type*} {π : ℂ → Y} {L M : Set Y}
    {F : ι → C(ℝ, ℂ)} {G : κ → C(ℝ, ℂ)} (E : ReturnRegion F G)
    (hiF : ∀ i, Function.Injective (F i)) (hiG : ∀ j, Function.Injective (G j))
    (hpreF : ∀ {K : Set ℂ}, IsCompact K → IsCompact (F E.i ⁻¹' K))
    (hpreG : ∀ {K : Set ℂ}, IsCompact K → IsCompact (G E.j ⁻¹' K))
    {U : Set ℂ} (hU : IsOpen U) (hAU : E.region ⊆ U) (hi : InjOn π U)
    (hU₁ : ∀ z ∈ U, π z ∈ L ↔ z ∈ range (F E.i))
    (hU₂ : ∀ z ∈ U, π z ∈ M ↔ z ∈ range (G E.j))
    (hL : π ⁻¹' L ∩ E.region = F E.i '' uIcc E.s E.t)
    (hM : π ⁻¹' M ∩ E.region = G E.j '' uIcc E.u E.v)
    (hfin : (L ∩ M).Finite) :
    ∃ (P : Cut) (A : ArmBracket (F E.i) E.s E.t (filledHull P.outer))
      (B : ArmBracket (G E.j) E.u E.v (filledHull P.outer)) (W : Set ℂ) (i j k : Bool),
      let J₀ := walk P false (!i)
      let J₁ := walk P true i
      let J := if j then J₁ else J₀
      let K := if k then J₁ else J₀
      P.inner = E.rim ∧ filledHull P.outer ⊆ U ∧ IsOpen W ∧ E.region ⊆ W ∧
      W ⊆ interior (filledHull P.outer) ∧
      F E.i ⁻¹' W ⊆ Ioo A.low A.high ∧ G E.j ⁻¹' W ⊆ Ioo B.low B.high ∧
      range P.first.path = F E.i '' Icc A.low (min E.s E.t) ∧
      range P.second.path = F E.i '' Icc (max E.s E.t) A.high ∧
      IsJordanCurve J₀ ∧ IsJordanCurve J₁ ∧
      Disjoint (inside J₀) (inside J₁) ∧
      inside J₀ ∪ inside J₁ = (inside P.outer \ filledHull P.inner) \ banks P ∧
      G E.j B.low ∈ J ∧ G E.j (min E.u E.v) ∈ J ∧
      G E.j '' Ioo B.low (min E.u E.v) ⊆ inside J ∧
      G E.j (max E.u E.v) ∈ K ∧ G E.j B.high ∈ K ∧
      G E.j '' Ioo (max E.u E.v) B.high ⊆ inside K := by
  obtain ⟨hF, hG⟩ := preimage_bank_intervals E (hiF _) (hiG _) hAU hU₁ hU₂ hL hM
  obtain ⟨V, hV, hAV, hVU, hcontact⟩ :=
    exists_isolated_contact_window E hU hAU hi hU₁ hU₂ hL hM hfin
  have hI := E.jordan hiF hiG
  obtain ⟨O, hO, hn, hOV⟩ := exists_thickened_jordan_disk hI hV hAV
  obtain ⟨hOc, _, _⟩ := filledHull_marked_banks hO
  have hFbank : F E.i '' uIcc E.s E.t ⊆ E.rim := subset_union_left
  have hGbank : G E.j '' uIcc E.u E.v ⊆ E.rim := subset_union_right
  have hFinside : F E.i '' uIcc E.s E.t ⊆ interior (filledHull O) :=
    fun _ hz => hn (subset_filledHull (hFbank hz))
  have hGinside : G E.j '' uIcc E.u E.v ⊆ interior (filledHull O) :=
    fun _ hz => hn (subset_filledHull (hGbank hz))
  obtain ⟨A⟩ := exists_arm_bracket (F E.i) hOc.isClosed (hpreF hOc) hFinside
  obtain ⟨B⟩ := exists_arm_bracket (G E.j) hOc.isClosed (hpreG hOc) hGinside
  obtain ⟨P, hPo, hPi, hp, hq⟩ :=
    exists_cut_along_first_lift (F E.i) (hiF _) E.distinct hI hO hn hF hFbank A
  subst O
  have hPb : banks P ⊆ range (F E.i) := by
    change range P.first.path ∪ range P.second.path ⊆ _
    rw [hp, hq]
    exact union_subset (image_subset_range _ _) (image_subset_range _ _)
  have hPouter : banks P ⊆ filledHull P.outer := by
    change range P.first.path ∪ range P.second.path ⊆ _
    rintro z (hz | hz)
    · rcases P.first.range_cases hz with hm | he | he
      · exact hm.1.1
      · exact he.symm ▸ subset_filledHull P.outerArcs.source_mem
      · exact he.symm ▸ (P.nested (subset_filledHull P.innerArcs.source_mem)).1
    · rcases P.second.range_cases hz with hm | he | he
      · exact hm.1.1
      · exact he.symm ▸ (P.nested (subset_filledHull P.innerArcs.target_mem)).1
      · exact he.symm ▸ subset_filledHull P.outerArcs.target_mem
  have havoid : Disjoint (range (G E.j) \ filledHull P.inner) (banks P) := by
    apply disjoint_left.mpr
    intro z hz hzP
    have hcorner := hcontact.subset ⟨⟨hPb hzP, hz.1⟩, hOV (hPouter hzP)⟩
    apply hz.2
    rw [hPi]
    exact subset_filledHull (hFbank (E.meet.symm.subset hcorner).1)
  have hG' : G E.j ⁻¹' filledHull P.inner = uIcc E.u E.v := by rw [hPi]; exact hG
  obtain ⟨i, j, k, hJ₀, hJ₁, hd, hcover, h₁, h₂, h₃, h₄, h₅, h₆⟩ :=
    place_second_arms (G E.j) P hG' B havoid
  have hFw : F E.i ⁻¹' E.region ⊆ Ioo A.low A.high := by
    rw [hF]
    exact fun _ hr => ⟨A.low_lt.trans_le hr.1, hr.2.trans_lt A.high_gt⟩
  have hGw : G E.j ⁻¹' E.region ⊆ Ioo B.low B.high := by
    rw [hG]
    exact fun _ hr => ⟨B.low_lt.trans_le hr.1, hr.2.trans_lt B.high_gt⟩
  obtain ⟨W, hW, hAW, hWO, hFW, hGW⟩ :=
    exists_open_joint_window (F E.i) (G E.j) hpreF hpreG isOpen_interior hn
      (S := ∅) finite_empty (by simp) isOpen_Ioo isOpen_Ioo hFw hGw
  exact ⟨P, A, B, W, i, j, k, hPi, hOV.trans hVU, hW, hAW, hWO.trans sdiff_subset,
    hFW, hGW, hp, hq, hJ₀, hJ₁, hd, hcover, h₁, h₂, h₃, h₄, h₅, h₆⟩

end Bolza.G4AmbientJointDiskSectorPreparation
