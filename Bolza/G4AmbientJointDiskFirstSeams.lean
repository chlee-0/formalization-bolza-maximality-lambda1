/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4AmbientJointDiskArmBracket
public import Bolza.PeakTriple.AnnularCut
import Bolza.G4TorusSidesNestedJordanChart

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AmbientJointDiskFirstSeams

open Set TauCeti
open G4AmbientJointDiskArmBracket (ArmBracket)
open G4TorusSidesReturnSpan (spanPath range_spanPath injective_spanPath)
open G4TorusSidesNestedJordanChart (interior_hull_eq_inside)
open PeakTriple.AnnularCut (Cut exists_rim_arcs)
open PaperSkeleton.MetricPants.PlanarCrosscutExhaustion.Domain (inside)
open PaperSkeleton.MetricPants.PlanarCrosscutExhaustion.Inputs (Seam)

private def span_seam (F : C(ℝ, ℂ)) (hi : Function.Injective F)
    {s t : ℝ} (hst : s < t) {W : Set ℂ} (hW : F '' Ioo s t ⊆ W) :
    Seam W (F s) (F t) := by
  refine ⟨spanPath F s t, injective_spanPath F hi hst.ne, ?_⟩
  intro z hz
  obtain ⟨x, hx, he⟩ := (range_spanPath F s t).subset hz.1
  rw [uIcc_of_le hst.le] at hx
  have hxs : s ≠ x := fun h => hz.2 (Or.inl (he.symm.trans (congrArg F h.symm)))
  have hxt : x ≠ t := fun h => hz.2 (Or.inr (he.symm.trans (congrArg F h)))
  exact hW ⟨x, ⟨lt_of_le_of_ne hx.1 hxs, lt_of_le_of_ne hx.2 hxt⟩, he⟩

/-- The lower outgoing arm runs strictly between the two rims except
at its ends. -/
theorem lower_open_arm (F : C(ℝ, ℂ)) {s t : ℝ} {I O : Set ℂ}
    (hO : IsJordanCurve O) (hpre : F ⁻¹' filledHull I = uIcc s t)
    (A : ArmBracket F s t (filledHull O)) :
    F '' Ioo A.low (min s t) ⊆ inside O \ filledHull I := by
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨(interior_hull_eq_inside hO).subset
    (A.middle ⟨hx.1, hx.2.trans ((min_le_left s t).trans_lt
      ((le_max_left s t).trans_lt A.high_gt))⟩), ?_⟩
  intro hin
  have hparam : x ∈ uIcc s t := hpre.subset (show x ∈ F ⁻¹' filledHull I from hin)
  exact hx.2.not_ge hparam.1

/-- The upper outgoing arm runs strictly between the two rims except
at its ends. -/
theorem upper_open_arm (F : C(ℝ, ℂ)) {s t : ℝ} {I O : Set ℂ}
    (hO : IsJordanCurve O) (hpre : F ⁻¹' filledHull I = uIcc s t)
    (A : ArmBracket F s t (filledHull O)) :
    F '' Ioo (max s t) A.high ⊆ inside O \ filledHull I := by
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨(interior_hull_eq_inside hO).subset
    (A.middle ⟨(A.low_lt.trans_le ((min_le_left s t).trans
      (le_max_left s t))).trans hx.1, hx.2⟩), ?_⟩
  intro hin
  have hparam : x ∈ uIcc s t := hpre.subset (show x ∈ F ⁻¹' filledHull I from hin)
  exact hx.1.not_ge hparam.2

/-- The two outgoing arms of the first lift furnish the disjoint
seams for the existing annular sector cut. The original parameters
fix all four endpoints. -/
theorem exists_cut_along_first_lift (F : C(ℝ, ℂ)) (hi : Function.Injective F)
    {s t : ℝ} (hne : s ≠ t) {I O : Set ℂ}
    (hI : IsJordanCurve I) (hO : IsJordanCurve O)
    (hn : filledHull I ⊆ interior (filledHull O))
    (hpre : F ⁻¹' filledHull I = uIcc s t) (hbank : F '' uIcc s t ⊆ I)
    (A : ArmBracket F s t (filledHull O)) :
    ∃ P : Cut, P.outer = O ∧ P.inner = I ∧
      range P.first.path = F '' Icc A.low (min s t) ∧
      range P.second.path = F '' Icc (max s t) A.high := by
  have hst : min s t < max s t := by
    rcases lt_or_gt_of_ne hne with h | h
    · simpa only [min_eq_left h.le, max_eq_right h.le] using h
    · simpa only [min_eq_right h.le, max_eq_left h.le] using h
  have hl := hO.frontier_filledHull.subset A.low_frontier
  have hr := hO.frontier_filledHull.subset A.high_frontier
  have hs : F (min s t) ∈ I := hbank ⟨_, ⟨le_rfl, hst.le⟩, rfl⟩
  have ht : F (max s t) ∈ I := hbank ⟨_, ⟨hst.le, le_rfl⟩, rfl⟩
  have hlr := (A.low_lt.trans hst).trans A.high_gt
  obtain ⟨outer⟩ := exists_rim_arcs hO hl hr (fun he => hlr.ne (hi he))
  obtain ⟨inner⟩ := exists_rim_arcs hI hs ht (fun he => hst.ne (hi he))
  let p := span_seam F hi A.low_lt (lower_open_arm F hO hpre A)
  let q := span_seam F hi A.high_gt (upper_open_arm F hO hpre A)
  have hp : range p.path = F '' Icc A.low (min s t) := by
    change range (spanPath F _ _) = _
    rw [range_spanPath, uIcc_of_le A.low_lt.le]
  have hq : range q.path = F '' Icc (max s t) A.high := by
    change range (spanPath F _ _) = _
    rw [range_spanPath, uIcc_of_le A.high_gt.le]
  have hd : Disjoint (range p.path) (range q.path) := by
    rw [hp, hq]
    apply disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
    have hyx : y = x := hi he
    subst y
    exact hst.not_ge (hy.1.trans hx.2)
  exact ⟨⟨O, I, F A.low, F A.high, F (min s t), F (max s t),
    outer, inner, hn.trans (interior_hull_eq_inside hO).subset, p, q, hd⟩, rfl, rfl, hp, hq⟩

end Bolza.G4AmbientJointDiskFirstSeams
