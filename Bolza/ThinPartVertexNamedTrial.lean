/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartVertexGammaBound

/-! Exact binary coefficients of the frozen degree-five Temple trial.
Physical trial realization and numerical-domain matching remain separate. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
namespace Bolza.ThinPartVertexNamedTrial
open Set MeasureTheory
local notation "CW" => (Fin 3 → ℂ) × (Fin 3 → ℂ)
local notation "CP" => ℂ × ℂ
local notation "D" => ThinPartVertexEffectiveEllipse.productDomain

/-- Frozen floats interpreted as exact dyadic rationals, not decimal rationals. -/
def realCoef : Fin 16 → ℝ := ![-4805563596965939/4503599627370496,3855504137779977/9007199254740992,-4451577015734827/18014398509481984,3381494540883737/9007199254740992,-3927671345379817/18014398509481984,306854971724479/1125899906842624,1934995922016305/2251799813685248,-1382500883299385/2251799813685248,631159538540619/4503599627370496,-1796557358453495/36028797018963968,-5637164925677593/18014398509481984,1909894204314393/18014398509481984,-1347989900892791/9007199254740992,272515691829723/4503599627370496,16637604132195/562949953421312,68358690300525/4503599627370496]

def coef (l : Fin 16) : ℂ := (realCoef l:ℂ)
def a : Fin 16 → ℕ := ![0,0,0,0,1,1,1,1,2,2,2,2,0,0,0,0]
def b : Fin 16 → ℕ := ![0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1]
def c : Fin 16 → Fin 2 := ![0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1]
def d : Fin 16 → Fin 2 := ![0,0,1,1,0,0,1,1,0,0,1,1,0,0,1,1]

def sigma : ℂ := 1919443639/500000000

/-- Every cyclic component uses the very same ordered finite coefficient table. -/
def trial (i j k : Fin 3) : CW → ℂ :=
  ThinPartComplexResidual.finiteTrial Finset.univ coef a b c d i j k

theorem value_sum : ThinPartVertexTrialValueBound.valueMajorant Finset.univ coef a b c d=20158564282805755061/1125899906842624 := by
  norm_num [ThinPartVertexTrialValueBound.valueMajorant,Fin.sum_univ_succ,coef,
    realCoef,a,b,c,d,Complex.norm_real,Real.norm_eq_abs]

theorem first_sum : ThinPartVertexTrialDerivativeBound.firstMajorant Finset.univ coef a b c d=143301068789630300487/1125899906842624 := by
  norm_num [ThinPartVertexTrialDerivativeBound.firstMajorant,
    ThinPartVertexTrialDerivativeBound.degree,Fin.sum_univ_succ,coef,
    realCoef,a,b,c,d,Complex.norm_real,Real.norm_eq_abs]

theorem second_sum : ThinPartVertexTrialDerivativeBound.secondMajorant Finset.univ coef a b c d=1038610867378541509579/1125899906842624 := by
  norm_num [ThinPartVertexTrialDerivativeBound.secondMajorant,
    ThinPartVertexTrialDerivativeBound.degree,Fin.sum_univ_succ,coef,
    realCoef,a,b,c,d,Complex.norm_real,Real.norm_eq_abs]

theorem shift_bound : ‖sigma‖≤4 := by
  norm_num [sigma,Complex.norm_div,Complex.norm_natCast]

theorem majorant_bounds :
    ThinPartVertexTrialValueBound.valueMajorant Finset.univ coef a b c d≤(2:ℝ)^15 ∧
    ThinPartVertexTrialDerivativeBound.firstMajorant Finset.univ coef a b c d≤(2:ℝ)^17 ∧
    ThinPartVertexTrialDerivativeBound.secondMajorant Finset.univ coef a b c d≤(2:ℝ)^20 := by
  rw [value_sum,first_sum,second_sum]
  norm_num

/-- A deliberately coarse fully numerical upper bound for the named trial. -/
theorem budget_bound :
    ThinPartVertexGammaBound.budget sigma
      ((2:ℝ)^24*(ThinPartVertexTrialDerivativeBound.firstMajorant Finset.univ coef a b c d+
        ThinPartVertexTrialDerivativeBound.secondMajorant Finset.univ coef a b c d))
      (ThinPartVertexTrialValueBound.valueMajorant Finset.univ coef a b c d)≤(2:ℝ)^175 := by
  have hn := ThinPartVertexTrialValueBound.valueMajorant_nonneg Finset.univ coef a b c d
  have hd := ThinPartVertexTrialDerivativeBound.majorants_nonneg Finset.univ coef a b c d
  have hinner : (2:ℝ)^24*(ThinPartVertexTrialDerivativeBound.firstMajorant Finset.univ coef a b c d+
      ThinPartVertexTrialDerivativeBound.secondMajorant Finset.univ coef a b c d)+
      ‖sigma‖*(2:ℝ)^49*ThinPartVertexTrialValueBound.valueMajorant Finset.univ coef a b c d≤(2:ℝ)^67 := by
    have hle : (2:ℝ)^24*(ThinPartVertexTrialDerivativeBound.firstMajorant Finset.univ coef a b c d+
      ThinPartVertexTrialDerivativeBound.secondMajorant Finset.univ coef a b c d)+
      ‖sigma‖*(2:ℝ)^49*ThinPartVertexTrialValueBound.valueMajorant Finset.univ coef a b c d≤
      (2:ℝ)^24*((2:ℝ)^17+2^20)+4*(2:ℝ)^49*(2:ℝ)^15 := by
      gcongr
      · exact majorant_bounds.2.1
      · exact majorant_bounds.2.2
      · exact shift_bound
      · exact majorant_bounds.1
    exact hle.trans (by norm_num)
  unfold ThinPartVertexGammaBound.budget
  have hs := pow_le_pow_left₀ (by exact add_nonneg (mul_nonneg (by positivity) (add_nonneg hd.1 hd.2)) (by positivity) : 0≤(2:ℝ)^24*
    (ThinPartVertexTrialDerivativeBound.firstMajorant Finset.univ coef a b c d+
      ThinPartVertexTrialDerivativeBound.secondMajorant Finset.univ coef a b c d)+
      ‖sigma‖*(2:ℝ)^49*ThinPartVertexTrialValueBound.valueMajorant Finset.univ coef a b c d) hinner 2
  have hm := mul_le_mul_of_nonneg_left hs (by positivity : 0≤(2:ℝ)^41)
  norm_num at hm ⊢
  exact hm

theorem residual_bound (i j k : Fin 3) (p : CP) (hp : p∈D) :
    ‖ThinPartVertexResidualDensity.residual ThinPartVertexHypergeometric.density sigma
      (trial i j k) p‖≤(2:ℝ)^175 :=
  (ThinPartVertexGammaBound.finite_residual_bound Finset.univ coef a b c d i j k sigma p hp).trans budget_bound

theorem endpoint_correction (i j k : Fin 3) (t : ℝ) (ht : |t-Real.pi/4|≤Real.pi/1760) :
    let F := ThinPartVertexResidualDensity.residual ThinPartVertexHypergeometric.density sigma (trial i j k)
    ‖(∫ x in (-(1/1000:ℝ))..(1/1000:ℝ),∫ y in (0:ℝ)..t,F (x,y))-
      (∫ x in (-(1/1000:ℝ))..(1/1000:ℝ),∫ y in (0:ℝ)..(Real.pi/4),F (x,y))‖≤
      |t-Real.pi/4| *(1/500:ℝ)*(2:ℝ)^175 := by
  apply (ThinPartVertexGammaBound.endpoint_correction Finset.univ coef a b c d i j k sigma t ht).trans
  convert mul_le_mul_of_nonneg_left budget_bound
    (by positivity : 0≤|t-Real.pi/4| *(1/500:ℝ)) using 1 <;> norm_num

/-- A single point tests the actual frozen component rather than a supplied trial law. -/
theorem vertex_value :
    trial 0 1 2 (ThinPartComplexVertex.data (ThinPartComplexVertex.ofReal (0,0)))=
      ((-15234062144363077/18014398509481984:ℝ):ℂ) := by
  rw [ThinPartComplexVertex.data_ofReal,ThinPartVertexParameter.vertex_data]
  norm_num [trial,ThinPartComplexResidual.finiteTrial,Fin.sum_univ_succ,coef,realCoef,a,b,c,d]

theorem vertex_nonzero :
    trial 0 1 2 (ThinPartComplexVertex.data (ThinPartComplexVertex.ofReal (0,0)))≠0 := by
  rw [vertex_value]
  norm_num

/-- The actual independent nonreal source lies in the same named-trial bound. -/
theorem nonreal_model :
    let p : CP := (Complex.I/2000,(Real.pi/8:ℂ))
    0<p.1.im ∧ ‖ThinPartVertexResidualDensity.residual ThinPartVertexHypergeometric.density sigma
      (trial 0 1 2) p‖≤(2:ℝ)^175 := by
  exact ⟨ThinPartVertexEffectiveEllipse.nonreal_model.2.1,
    residual_bound 0 1 2 _ ThinPartVertexEffectiveEllipse.nonreal_model.1⟩

end Bolza.ThinPartVertexNamedTrial
