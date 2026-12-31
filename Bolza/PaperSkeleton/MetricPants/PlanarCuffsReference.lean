/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.PlanarCuffsChart
public import Bolza.PaperSkeleton.MetricPants.PlanarEnds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.PlanarCuffsReference

open Set Metric Topology Model Theta
open ThinPartFermi (Plane)
open MetricPants.PlanarCuffsChart MetricPants.PlanarEnds

def referenceGap (i : Fin 3) (p : ℂ) : ℝ :=
  gap i (complexCoordinate.symm p)

def referenceOutside (i : Fin 3) : Set ℂ := {p | referenceGap i p ≤ 0}

theorem continuous_referenceGap (i : Fin 3) : Continuous (referenceGap i) := by
  change Continuous (fun p : ℂ => if i = 0 then 3 - ‖complexCoordinate.symm p‖
    else ‖complexCoordinate.symm p - ThetaFamily.DoublePlanarCollar.center i‖ - 1 / 2)
  by_cases hi : i = 0
  · simp only [if_pos hi]
    exact continuous_const.sub complexCoordinate.symm.continuous.norm
  · simp only [if_neg hi]
    exact (complexCoordinate.symm.continuous.sub continuous_const).norm.sub continuous_const

theorem mem_referenceInterior_iff (p : ℂ) :
    p ∈ complexCoordinate '' interior pantsRegion ↔ ∀ i, 0 < referenceGap i p := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa only [referenceGap, complexCoordinate.symm_apply_apply] using (interior_iff x).mp hx
  · intro hp
    exact ⟨complexCoordinate.symm p, (interior_iff _).mpr hp, complexCoordinate.apply_symm_apply p⟩

/-- A narrow neighbourhood of one reference boundary stays strictly on the
pants side of both other reference boundaries, including on its filled side. -/
theorem other_referenceGap_pos {i j : Fin 3} (hij : i ≠ j) {p : ℂ}
    (hp : referenceGap i p < 1 / 16) : 0 < referenceGap j p := by
  let x := complexCoordinate.symm p
  have hleft : ‖x‖ ≤ ‖x - ((-1, 0) : Plane)‖ + 1 := by
    have hn : ‖((-1, 0) : Plane)‖ = 1 := by norm_num [Prod.norm_def, Real.norm_eq_abs]
    have h := norm_add_le (x - ((-1, 0) : Plane)) ((-1, 0) : Plane)
    rwa [sub_add_cancel, hn] at h
  have hright : ‖x‖ ≤ ‖x - ((1, 0) : Plane)‖ + 1 := by
    have hn : ‖((1, 0) : Plane)‖ = 1 := by norm_num [Prod.norm_def, Real.norm_eq_abs]
    have h := norm_add_le (x - ((1, 0) : Plane)) ((1, 0) : Plane)
    rwa [sub_add_cancel, hn] at h
  have hdistance : (2 : ℝ) ≤ ‖x - ((-1, 0) : Plane)‖ + ‖x - ((1, 0) : Plane)‖ := by
    have h := norm_sub_le (x - ((-1, 0) : Plane)) (x - ((1, 0) : Plane))
    rw [sub_sub_sub_cancel_left] at h
    have hn : ‖((1, 0) : Plane) - (-1, 0)‖ = 2 := by
      norm_num [Prod.norm_def, Real.norm_eq_abs, Prod.fst_sub, Prod.snd_sub]
    rwa [hn] at h
  change gap i x < 1 / 16 at hp
  change 0 < gap j x
  fin_cases i <;> fin_cases j <;> first
    | exact (hij rfl).elim
    | norm_num [gap, ThetaFamily.DoublePlanarCollar.center] at hp ⊢
      linarith only [hp, hleft, hright, hdistance]

theorem referenceOutside_nonempty (i : Fin 3) : (referenceOutside i).Nonempty := by
  by_cases hi : i = 0
  · subst i
    refine ⟨complexCoordinate ((3, 0) : Plane), ?_⟩
    change gap 0 (complexCoordinate.symm (complexCoordinate (3, 0))) ≤ 0
    rw [complexCoordinate.symm_apply_apply]
    norm_num [gap, Prod.norm_def, Real.norm_eq_abs]
  · let c := ThetaFamily.DoublePlanarCollar.center i
    refine ⟨complexCoordinate c, ?_⟩
    change gap i (complexCoordinate.symm (complexCoordinate c)) ≤ 0
    rw [complexCoordinate.symm_apply_apply, gap, if_neg hi, sub_self, norm_zero]
    norm_num

theorem pos_outer_referenceGap_subset :
    {p : ℂ | 0 < referenceGap 0 p} ⊆ complexCoordinate '' closedBall (0 : Plane) 3 := by
  intro p hp
  refine ⟨complexCoordinate.symm p, mem_closedBall_zero_iff.mpr ?_,
    complexCoordinate.apply_symm_apply p⟩
  have hp' : 0 < 3 - ‖complexCoordinate.symm p‖ := by
    change 0 < gap 0 (complexCoordinate.symm p) at hp
    rw [gap, if_pos (show (0 : Fin 3) = 0 from rfl)] at hp
    exact hp
  linarith

end Bolza.PaperSkeleton.MetricPants.PlanarCuffsReference
