/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartCollar

@[expose] public section
noncomputable section
namespace Bolza.ThinPartCollar

/-- The actual mean-subtracted mass increases with the positive area denominator. -/
theorem centered_mass_area_mono (A0 A M I : ℝ) (h0 : 0<A0) (hA : A0≤A) :
    M-I^2/A0≤M-I^2/A := by
  have h := div_le_div_of_nonneg_left (sq_nonneg I) h0 hA
  linarith

/-- The existing exact scalar endpoint needs only a lower area bound.
The supplied variational inequality still uses the actual area A. -/
theorem collar_budget_rayleigh_area_lower (lambda ell A M E I : ℝ) (hlambda : 0≤lambda)
    (hell : 0<ell) (hmax : ell≤31/20) (hA : 4*Real.pi≤A) (hM : M=ell*width)
    (hI : I^2≤ell^2*16*width^2*Real.cosh width/(4*width^2+Real.pi^2))
    (hE : E≤M*numerator Real.pi) (hvar : lambda*(M-I^2/A)≤E) :
    0<M-I^2/A ∧ lambda<3823719/1000000 := by
  have hm := centered_mass_area_mono (4*Real.pi) A M I (by positivity) hA
  have hv : lambda*(M-I^2/(4*Real.pi))≤E :=
    (mul_le_mul_of_nonneg_left hm hlambda).trans hvar
  have hb := collar_budget_rayleigh lambda ell (4*Real.pi) M E I hlambda hell hmax rfl hM hI hE hv
  exact ⟨hb.1.trans_le hm,hb.2⟩

/-- A nonzero first moment distinguishes the actual subtraction from the auxiliary one. -/
theorem centered_mass_area_model :
    (10:ℝ)-2^2/4=9 ∧ (10:ℝ)-2^2/8=19/2 ∧ (9:ℝ)<19/2 := by norm_num

/-- A strictly larger area and positive variational value exercise the lower-area endpoint. -/
theorem larger_area_budget_instance :
    0<width-(0:ℝ)^2/(8*Real.pi) ∧ (1/2:ℝ)<3823719/1000000 := by
  apply collar_budget_rayleigh_area_lower (1/2) 1 (8*Real.pi) width (width/2) 0
    (by norm_num) (by norm_num) (by norm_num) (by nlinarith [Real.pi_pos])
    (by ring)
  · norm_num
    positivity
  · have hp : 0≤Real.pi^2/(4*width^2) := by positivity
    have hw : 0<width := by norm_num [width]
    dsimp [numerator]
    nlinarith
  · norm_num
    linarith

end Bolza.ThinPartCollar
