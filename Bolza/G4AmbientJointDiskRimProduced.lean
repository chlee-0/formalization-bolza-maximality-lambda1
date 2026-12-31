/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4AmbientJointDiskRimActualCycle
import Bolza.G4AmbientJointDiskRimAnnularSewing
import Bolza.G4AmbientJointDiskRimFullHits
import Bolza.G4TorusSidesNestedJordanChart

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AmbientJointDiskRimProduced

open Set TauCeti
open G4AmbientJointDiskContactWindow (preimage_bank_intervals)
open G4AmbientJointDiskSectorPreparation (exists_sectors_with_corner_arms)
open G4AmbientJointDiskRimActualCycle (exists_actual_sector_cycle)
open G4AmbientJointDiskRimAnnularSewing (sew_in_prepared_annulus)
open G4AmbientJointDiskRimFullHits (two_hits_of_arm_hits)
open G4AmbientJointDiskRimPushedCycle (marks)
open G4AmbientJointDiskRimReturnCuts (return_arms_are_cuts)
open G4TorusSidesNestedJordanChart (interior_hull_eq_inside)
open G4TorusSidesReturnRegion (ReturnRegion)
open G4TorusSidesReturnSpan (spanPath range_spanPath)
open PeakTriple.AnnularHull (sectorRim rimChoice)
open PaperSkeleton.MetricPants.PlanarCrosscutExhaustion.Domain (inside)

/-- Construct the enclosing Jordan rim from the actual return and
the injective window. Its filled hull stays in the window, and each
full retained lift has at most two rim hits. -/
theorem exists_enclosing_rim {Y ι κ : Type*} {π : ℂ → Y} {L M : Set Y}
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
    ∃ J : Set ℂ, IsJordanCurve J ∧ E.region ⊆ interior (filledHull J) ∧ filledHull J ⊆ U ∧
      (∃ x y : ℂ, range (F E.i) ∩ J ⊆ {x, y}) ∧
      (∃ x y : ℂ, range (G E.j) ∩ J ⊆ {x, y}) := by
  obtain ⟨hpre₁, hpre₂⟩ :=
    preimage_bank_intervals E (hiF E.i) (hiG E.j) hAU hU₁ hU₂ hL hM
  obtain ⟨P, A, B, W, k, j, n, hI, hO, hW, hAW, hWO, hFW, hGW, hFirst, hSecond,
      hJ₀, hJ₁, hd, hcover, h₀, h₁, h₂, h₃, h₄, h₅⟩ :=
    exists_sectors_with_corner_arms E hiF hiG hpreF hpreG hU hAU hi hU₁ hU₂ hL hM hfin
  have hJ (m : Bool) : IsJordanCurve (sectorRim P k m) := by
    cases m
    · exact hJ₀
    · exact hJ₁
  have hLo : G E.j B.low ∈ sectorRim P k j ∧ G E.j (min E.u E.v) ∈ sectorRim P k j ∧
      G E.j '' Ioo B.low (min E.u E.v) ⊆ inside (sectorRim P k j) := by
    cases j <;> exact ⟨h₀, h₁, h₂⟩
  have hHi : G E.j (max E.u E.v) ∈ sectorRim P k n ∧ G E.j B.high ∈ sectorRim P k n ∧
      G E.j '' Ioo (max E.u E.v) B.high ⊆ inside (sectorRim P k n) := by
    cases n <;> exact ⟨h₃, h₄, h₅⟩
  obtain ⟨s, t, u, e, D, _, hs, ht, _, hu, hu', he, he', hm, hm₀, hm₁, hm₂, hm₃⟩ :=
    exists_actual_sector_cycle E P A B hW hAW hI hpre₁ hFirst hSecond hGW hiF (hiG E.j)
      k j n hJ hd hcover hLo.1 hLo.2.1 hLo.2.2 hHi.1 hHi.2.1 hHi.2.2
  let p := spanPath (G E.j) (min E.u E.v) B.low
  let q := spanPath (G E.j) (max E.u E.v) B.high
  obtain ⟨hp, hq, hpq⟩ := return_arms_are_cuts (G E.j) (hiG E.j) (E.swap hiF).distinct B
    (hJ j) (hJ n) hLo.1 hLo.2.1 hLo.2.2 hHi.1 hHi.2.1 hHi.2.2
  have hWO' := hWO.trans (interior_hull_eq_inside P.outerArcs.isJordanCurve).subset
  have hT : P.inner ⊆
      (((P.first.path '' Icc s 1 ∪ P.inner) ∪ P.second.path '' Icc 0 t) ∪ p '' Icc 0 u) ∪
        q '' Icc 0 e :=
    fun _ hz => Or.inl (Or.inl (Or.inl (Or.inr hz)))
  obtain ⟨J, hJ', hJW, hin, hout, hl, hr, hl', hr'⟩ :=
    sew_in_prepared_annulus P k j n hW hWO' hT hcover p q hp hq hpq s t u e hs ht
      ⟨hu, hu'⟩ ⟨he, he'⟩ D hm hm₀ hm₁ hm₂ hm₃
  have hIn : E.region ⊆ interior (filledHull J) := by
    change filledHull E.rim ⊆ _
    rw [← hI]
    exact hin
  have hf₀ : J ∩ (F E.i '' Icc A.low (min E.s E.t)) ⊆ {P.first.path s} := hFirst ▸ hl
  have hf₁ : J ∩ (F E.i '' Icc (max E.s E.t) A.high) ⊆ {P.second.path t} := hSecond ▸ hr
  have hpR : range p = G E.j '' Icc B.low (min E.u E.v) := by
    change range (spanPath (G E.j) (min E.u E.v) B.low) = _
    rw [range_spanPath, uIcc_of_ge B.low_lt.le]
  have hqR : range q = G E.j '' Icc (max E.u E.v) B.high := by
    change range (spanPath (G E.j) (max E.u E.v) B.high) = _
    rw [range_spanPath, uIcc_of_le B.high_gt.le]
  have hg₀ : J ∩ (G E.j '' Icc B.low (min E.u E.v)) ⊆ {p u} := hpR ▸ hl'
  have hg₁ : J ∩ (G E.j '' Icc (max E.u E.v) B.high) ⊆ {q e} := hqR ▸ hr'
  exact ⟨J, hJ', hIn, hout.trans (sdiff_subset.trans hO),
    ⟨_, _, two_hits_of_arm_hits (F E.i) hJ' hIn hJW hFW hpre₁ hf₀ hf₁⟩,
    ⟨_, _, two_hits_of_arm_hits (G E.j) hJ' hIn hJW hGW hpre₂ hg₀ hg₁⟩⟩

end Bolza.G4AmbientJointDiskRimProduced
