/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartVertexGaussSeries

/-! A genuine positive symmetric two-node rule with exact low modes and nonzero T4 error. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartVertexGaussTwoPoint
open Set Real MeasureTheory
open ThinPartVertexGaussModes (mode rule)

theorem mode_two (x : ℝ) (hx : x∈Icc (-1:ℝ) 1) : mode 2 x=2*x^2-1 := by
  norm_num [mode,cos_two_mul,cos_arccos hx.1 hx.2]

theorem mode_four (x : ℝ) (hx : x∈Icc (-1:ℝ) 1) : mode 4 x=8*x^4-8*x^2+1 := by
  unfold mode
  norm_num only [Nat.cast_ofNat]
  rw [show (4:ℝ)*arccos x=2*(2*arccos x) by ring,cos_two_mul,cos_two_mul,cos_arccos hx.1 hx.2]
  ring

def points (i : Fin 2) : ℝ := if i=0 then sqrt (1/3) else -sqrt (1/3)
def weights (_i : Fin 2) : ℝ := 1
def reflection : Equiv.Perm (Fin 2) := Equiv.swap 0 1
def coefficients (k : ℕ) : ℝ := if k=4 then 1 else 0

theorem points_square (i : Fin 2) : (points i)^2=(1/3:ℝ) := by
  fin_cases i <;> norm_num [points,Real.sq_sqrt]

theorem points_mem (i : Fin 2) : points i∈Icc (-1:ℝ) 1 := by
  have hs := points_square i
  constructor <;> nlinarith [sq_nonneg (points i+1),sq_nonneg (points i-1)]

theorem symmetry : (∀ i,points (reflection i) = -points i) ∧
    (∀ i,weights (reflection i)=weights i) := by
  constructor <;> intro i <;> fin_cases i <;> norm_num [reflection,points,weights,Equiv.swap_apply_def]

theorem exact_low : ∀ j<2,(∫ t in (-1:ℝ)..1,mode (2*j) t)=rule 2 points weights (mode (2*j)) := by
  intro j hj
  have hc : j=0 ∨ j=1 := by omega
  rcases hc with rfl | rfl
  · norm_num [mode,rule,weights,Fin.sum_univ_two]
  · rw [ThinPartVertexGaussModes.even_integral 1 (by norm_num)]
    simp only [rule,Fin.sum_univ_two,weights,one_mul]
    rw [mode_two _ (points_mem 0),mode_two _ (points_mem 1),points_square,points_square]
    norm_num

theorem series_coefficients (x : ℝ) : ThinPartVertexGaussSeries.series coefficients x=mode 4 x := by
  have hz (j : ℕ) (hj : j≠2) : ThinPartVertexGaussSeries.term coefficients j x=0 := by
    have he : 2*j≠4 := by omega
    have ho : 2*j+1≠4 := by omega
    simp [ThinPartVertexGaussSeries.term,coefficients,he,ho]
  rw [ThinPartVertexGaussSeries.series,tsum_eq_single 2 hz]
  norm_num [ThinPartVertexGaussSeries.term,coefficients]

theorem coefficient_bound (k : ℕ) : |coefficients k|≤2*(16:ℝ)*((2:ℝ)⁻¹)^k := by
  by_cases hk : k=4
  · subst k;norm_num [coefficients]
  · simp only [coefficients,ite_eq_right hk,abs_zero]
    positivity

theorem nonzero_error : |(∫ t in (-1:ℝ)..1,mode 4 t)-rule 2 points weights (mode 4)|=64/45 := by
  have he (i : Fin 2) : mode 4 (points i)=(-7/9:ℝ) := by
    rw [mode_four _ (points_mem i),show (points i)^4=((points i)^2)^2 by ring,points_square]
    norm_num
  have hi := ThinPartVertexGaussModes.even_integral 2 (by norm_num)
  norm_num at hi
  rw [hi]
  norm_num [rule,weights,Fin.sum_univ_two,he]

/-- The conditional Gauss bound has an actual nonzero-error instance at n=2. -/
theorem actual_bound : |(∫ t in (-1:ℝ)..1,mode 4 t)-rule 2 points weights (mode 4)|≤256/45 := by
  have h := ThinPartVertexGaussSeries.gauss_of_expansion 2 2 points weights points_mem
    (by intro i;norm_num [weights]) (by norm_num [weights,Fin.sum_univ_two])
    reflection symmetry.1 symmetry.2 (by norm_num) 2 16 (by norm_num) (by norm_num)
    coefficients coefficient_bound exact_low (mode 4) (fun t ht => (series_coefficients t).symm)
  norm_num at h
  exact h

end Bolza.ThinPartVertexGaussTwoPoint
