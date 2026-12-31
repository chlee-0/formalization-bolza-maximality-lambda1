/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaPartitionModel
public import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaPartitionLabels
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaModelBanks

open Set Metric
open ThinPartFermi (Plane)
open TorusTwoHoledGeomMinimum (fourHoledRegion)
open TorusTwoHoledCutModelBoundary
open HighSystoleGeometryBetaPartitionModel HighSystoleGeometryBetaPartitionLabels

/-- The half-neighborhood of a model bank that is on the punctured
sphere side of that circle. -/
def modelGerm (i : Fin 4) : Set Plane :=
  if i = 0 then ball (modelCenter i) (modelRadius i)
  else (closedBall (modelCenter i) (modelRadius i))ᶜ

private theorem germ_open (i : Fin 4) : IsOpen (modelGerm i) := by
  by_cases hi : i = 0
  · rw [modelGerm, if_pos hi]
    exact isOpen_ball
  · rw [modelGerm, if_neg hi]
    exact isClosed_closedBall.isOpen_compl

theorem interior_eq_modelGerms : interior fourHoledRegion = ⋂ i, modelGerm i := by
  ext p
  rw [interior_iff, mem_iInter]
  constructor
  · intro h i
    fin_cases i
    · simpa [modelGerm, modelCenter, modelRadius, Metric.mem_ball, dist_eq_norm] using h.1
    · simpa [modelGerm, modelCenter, modelRadius, Metric.mem_closedBall, dist_eq_norm] using h.2.1
    · simpa [modelGerm, modelCenter, modelRadius, Metric.mem_closedBall, dist_eq_norm] using h.2.2.1
    · simpa [modelGerm, modelCenter, modelRadius, Metric.mem_closedBall, dist_eq_norm] using h.2.2.2
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [modelGerm, modelCenter, modelRadius, Metric.mem_ball, dist_eq_norm] using h 0
    · simpa [modelGerm, modelCenter, modelRadius, Metric.mem_closedBall, dist_eq_norm] using h 1
    · simpa [modelGerm, modelCenter, modelRadius, Metric.mem_closedBall, dist_eq_norm] using h 2
    · simpa [modelGerm, modelCenter, modelRadius, Metric.mem_closedBall, dist_eq_norm] using h 3

private theorem radius_ne_zero (i : Fin 4) : modelRadius i ≠ 0 := by fin_cases i <;> norm_num [modelRadius]

private theorem germ_closure (i : Fin 4) :
    sphere (modelCenter i) (modelRadius i) ⊆ closure (modelGerm i) := by
  by_cases hi : i = 0
  · rw [modelGerm, if_pos hi, closure_ball _ (radius_ne_zero i)]
    exact sphere_subset_closedBall
  · rw [modelGerm, if_neg hi, closure_compl, interior_closedBall _ (radius_ne_zero i)]
    intro p hp h
    exact (mem_ball.mp h).ne (mem_sphere.mp hp)

private theorem inner_norm (i : Fin 4) (hi : i ≠ 0) : ‖modelCenter i‖ ≤ 2 := by
  fin_cases i
  · exact (hi rfl).elim
  all_goals norm_num [modelCenter, Prod.norm_def, Real.norm_eq_abs, max_def]

private theorem inner_radius (i : Fin 4) (hi : i ≠ 0) : modelRadius i = 1/2 := by
  fin_cases i
  · exact (hi rfl).elim
  all_goals norm_num [modelRadius]

private theorem inner_disjoint (i j : Fin 4) (hi : i ≠ 0) (hj : j ≠ 0) (hne : i ≠ j) :
    Disjoint (closedBall (modelCenter i) (modelRadius i))
      (closedBall (modelCenter j) (modelRadius j)) := by
  have hd : 2 ≤ dist (modelCenter i) (modelCenter j) := by
    fin_cases i <;> fin_cases j <;>
      first
      | exact (hi rfl).elim
      | exact (hj rfl).elim
      | exact (hne rfl).elim
      | norm_num [modelCenter, dist_eq_norm, Prod.norm_def, Real.norm_eq_abs,
          Prod.fst_sub, Prod.snd_sub, max_def]
  apply Set.disjoint_left.mpr
  intro p hp hp'
  have hl := dist_triangle_left (modelCenter i) (modelCenter j) p
  have h₀ := mem_closedBall.mp hp
  have h₁ := mem_closedBall.mp hp'
  rw [inner_radius i hi] at h₀
  rw [inner_radius j hj] at h₁
  linarith only [hd, hl, h₀, h₁]

private theorem inner_in_outer (i : Fin 4) (hi : i ≠ 0) :
    closedBall (modelCenter i) (modelRadius i) ⊆ ball (modelCenter 0) (modelRadius 0) := by
  intro p hp
  have hd := dist_triangle p (modelCenter i) (0 : Plane)
  have hr := mem_closedBall.mp hp
  rw [inner_radius i hi] at hr
  have hn := inner_norm i hi
  rw [dist_zero_right, dist_zero_right] at hd
  change p ∈ ball (0 : Plane) 4
  rw [Metric.mem_ball, dist_zero_right]
  linarith only [hd, hr, hn]

theorem bank_mem_other_germ {i j : Fin 4} (hij : i ≠ j) :
    sphere (modelCenter i) (modelRadius i) ⊆ modelGerm j := by
  intro p hp
  by_cases hj : j = 0
  · subst j
    rw [modelGerm, if_pos rfl]
    exact inner_in_outer i hij (sphere_subset_closedBall hp)
  · rw [modelGerm, if_neg hj]
    intro hc
    by_cases hi : i = 0
    · subst i
      exact (mem_ball.mp (inner_in_outer j hj hc)).ne (mem_sphere.mp hp)
    · exact Set.disjoint_left.mp (inner_disjoint i j hi hj hij) (sphere_subset_closedBall hp) hc

/-- A point on a model bank remains a limit of the interior from any
open neighborhood of that bank point. -/
theorem model_bank_closure_of_open {i : Fin 4} {V : Set Plane} (hV : IsOpen V)
    {p : Plane} (hp : p ∈ sphere (modelCenter i) (modelRadius i)) (hpV : p ∈ V) :
    p ∈ closure (V ∩ interior fourHoledRegion) := by
  let W := ⋂ j : {j : Fin 4 // j ≠ i}, modelGerm j.val
  have hW : IsOpen W := isOpen_iInter_of_finite fun j => germ_open j.val
  have hpW : p ∈ W := mem_iInter.mpr (fun j => bank_mem_other_germ (Ne.symm j.property) hp)
  apply _root_.mem_closure_iff.mpr
  intro O hO hpO
  obtain ⟨z, hz, hzi⟩ := _root_.mem_closure_iff.mp (germ_closure i hp)
    (O ∩ (V ∩ W)) (hO.inter (hV.inter hW)) ⟨hpO, hpV, hpW⟩
  have hzint : z ∈ interior fourHoledRegion := by
    rw [interior_eq_modelGerms]
    apply mem_iInter.mpr
    intro j
    by_cases he : j = i
    · rw [he]
      exact hzi
    · exact mem_iInter.mp hz.2.2 ⟨j, he⟩
  exact ⟨z, hz.1, hz.2.1, hzint⟩

end Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaModelBanks
