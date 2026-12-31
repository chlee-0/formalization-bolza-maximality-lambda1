/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.OctagonTrialBoundary
import Bolza.KYBall.ClosedPieceTrial

/-! The literal three trial columns have a C¹ continuation across the zero face. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.OctagonTrialAxis

open Set
open scoped ContDiff
open ThinPartFermi (Plane)
open PaperSkeleton.SurfaceTheta.DoubleTrial.KleinDensity (d)
open OctagonTrialColumns (column column_contDiffAt)
open OctagonTrialBoundary (axisReflection column_XZ_axisReflection
  column_Y_on_zero column_Y_odd_reflected_jet)

private theorem axisReflection_defect (p : Plane) : d (axisReflection p) = d p := by
  simp [d, axisReflection]

/-- Across the zero face the Y column is odd, and the X and Z columns are even. -/
def reflectedColumn (i : Fin 3) (p : Plane) : ℝ :=
  if i = 1 then -column (axisReflection p) i else column (axisReflection p) i

theorem reflectedColumn_contDiffAt {p : Plane} (hp : 0 < d p) (i : Fin 3) :
    ContDiffAt ℝ 2 (reflectedColumn i) p := by
  have hR : ContDiffAt ℝ 2 axisReflection p := by unfold axisReflection; fun_prop
  have hp' : 0 < d (axisReflection p) := (axisReflection_defect p).symm ▸ hp
  have hC := (column_contDiffAt hp' i).comp p hR
  by_cases hi : i = 1
  · have heq : reflectedColumn i = (fun q => -column (axisReflection q) i) := by
      funext q
      simp [reflectedColumn, hi]
    rw [heq]
    exact hC.neg
  · have heq : reflectedColumn i = (fun q => column (axisReflection q) i) := by
      funext q
      simp [reflectedColumn, hi]
    rw [heq]
    exact hC

/-- Values and first derivatives agree on the whole zero face, including its ends. -/
theorem reflectedColumn_firstJet (x : ℝ) (hd : 0 < d ((x, 0) : Plane)) (i : Fin 3) :
    reflectedColumn i (x, 0) = column (x, 0) i ∧
      fderiv ℝ (reflectedColumn i) (x, 0) = fderiv ℝ (fun p => column p i) (x, 0) := by
  fin_cases i
  · change reflectedColumn 0 (x, 0) = column (x, 0) 0 ∧
      fderiv ℝ (reflectedColumn 0) (x, 0) = fderiv ℝ (fun p => column p 0) (x, 0)
    have eq : reflectedColumn 0 = (fun p => column p 0) := by
      funext p
      simpa only [reflectedColumn, ite_eq_right (by decide : (0 : Fin 3) ≠ 1)]
        using (column_XZ_axisReflection p).1
    rw [eq]
    exact ⟨rfl, rfl⟩
  · change reflectedColumn 1 (x, 0) = column (x, 0) 1 ∧
      fderiv ℝ (reflectedColumn 1) (x, 0) = fderiv ℝ (fun p => column p 1) (x, 0)
    have heq : reflectedColumn 1 = (fun p => -column (axisReflection p) 1) := by
      funext p
      simp [reflectedColumn]
    rw [heq]
    refine ⟨?_, (column_Y_odd_reflected_jet x hd).fderiv⟩
    simp [axisReflection, column_Y_on_zero x hd]
  · change reflectedColumn 2 (x, 0) = column (x, 0) 2 ∧
      fderiv ℝ (reflectedColumn 2) (x, 0) = fderiv ℝ (fun p => column p 2) (x, 0)
    have eq : reflectedColumn 2 = (fun p => column p 2) := by
      funext p
      simpa only [reflectedColumn, ite_eq_right (by decide : (2 : Fin 3) ≠ 1)]
        using (column_XZ_axisReflection p).2
    rw [eq]
    exact ⟨rfl, rfl⟩

/-- Use the unreflected column on the nonnegative half of the Klein disk. -/
def continuedColumn (i : Fin 3) (p : Plane) : ℝ :=
  if 0 ≤ p.2 then column p i else reflectedColumn i p

theorem continuedColumn_contDiffOn (i : Fin 3) :
    ContDiffOn ℝ 1 (continuedColumn i) {p : Plane | 0 < d p} := by
  let U : Set Plane := {p | 0 < d p}
  have hU : IsOpen U := isOpen_lt continuous_const (by unfold d; fun_prop)
  let region : Bool → Set Plane := fun b => if b then {p | p.2 ≤ 0} else {p | 0 ≤ p.2}
  let select := fun p : Plane => if 0 ≤ p.2 then false else true
  let branch : Bool → Plane → ℝ := fun b => if b then reflectedColumn i else fun p => column p i
  have hc (b : Bool) : IsClosed (region b) := by
    cases b
    · exact isClosed_le continuous_const continuous_snd
    · exact isClosed_le continuous_snd continuous_const
  have hm (p : Plane) (_ : p ∈ U) : p ∈ region (select p) := by
    by_cases hp : 0 ≤ p.2
    · simp [region, select, hp]
    · simpa [region, select, hp] using (le_of_not_ge hp : p.2 ≤ 0)
  have hreg (b : Bool) (p : Plane) (hp : p ∈ U) (_ : p ∈ region b) :
      ContDiffAt ℝ 1 (branch b) p := by
    cases b
    · exact (column_contDiffAt hp i).of_le (by norm_num)
    · exact (reflectedColumn_contDiffAt hp i).of_le (by norm_num)
  have hwall (p : Plane) (hp : p ∈ U) (h₁ : p ∈ region false) (h₂ : p ∈ region true) :
      branch true p = branch false p ∧
        fderiv ℝ (branch true) p = fderiv ℝ (branch false) p := by
    obtain ⟨x, y⟩ := p
    have hy : y = 0 := le_antisymm h₂ h₁
    subst y
    exact reflectedColumn_firstJet x hp i
  have hval (b c : Bool) (p : Plane) (hp : p ∈ U) (hb : p ∈ region b) (hc : p ∈ region c) :
      branch b p = branch c p := by
    cases b <;> cases c
    · rfl
    · exact (hwall p hp hb hc).1.symm
    · exact (hwall p hp hc hb).1
    · rfl
  have hjet (b c : Bool) (p : Plane) (hp : p ∈ U) (hb : p ∈ region b) (hc : p ∈ region c) :
      fderiv ℝ (branch b) p = fderiv ℝ (branch c) p := by
    cases b <;> cases c
    · rfl
    · exact (hwall p hp hb hc).2.symm
    · exact (hwall p hp hc hb).2
    · rfl
  have htrial : (fun p => branch (select p) p) = continuedColumn i := by
    funext p
    by_cases hp : 0 ≤ p.2 <;> simp [branch, select, continuedColumn, hp]
  rw [← htrial]
  exact ClosedPieceTrial.contDiffOn_of_matching hU region hc select hm branch hreg hval hjet

end Bolza.KYBall.OctagonTrialAxis

#print axioms Bolza.KYBall.OctagonTrialAxis.reflectedColumn_firstJet
#print axioms Bolza.KYBall.OctagonTrialAxis.continuedColumn_contDiffOn
