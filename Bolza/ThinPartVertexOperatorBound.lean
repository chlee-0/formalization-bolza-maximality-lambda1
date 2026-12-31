/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartVertexTrialValueBound

/-! Actual continued operator norm bounds from directional first/ordered Hessian budgets.
No selected-root inverse or physical operator-domain identification is assumed. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Bolza.ThinPartVertexOperatorBound
open Set Complex MeasureTheory
open ThinPartComplexVertex (height data safe)
open ThinPartComplexResidual (Pdir Qdir single pair regularized flatExtension)
local notation "CP" => ℂ × ℂ
local notation "CW" => (Fin 3 → ℂ) × (Fin 3 → ℂ)
local notation "D" => ThinPartVertexEffectiveEllipse.productDomain

theorem norm_four (a b c d : ℂ) :
    ‖a-b-c+d‖≤‖a‖+‖b‖+‖c‖+‖d‖ := by
  have h1 := norm_add_le (a-b-c) d
  have h2 := norm_sub_le (a-b) c
  have h3 := norm_sub_le a b
  linarith

theorem norm_six (a b c d e f : ℂ) :
    ‖a-b+c+d-e-f‖≤‖a‖+‖b‖+‖c‖+‖d‖+‖e‖+‖f‖ := by
  have h1 := norm_sub_le (a-b+c+d-e) f
  have h2 := norm_sub_le (a-b+c+d) e
  have h3 := norm_add_le (a-b+c) d
  have h4 := norm_add_le (a-b) c
  have h5 := norm_sub_le a b
  linarith

/-! The coefficient estimate depends on coordinate/inverse budgets, not a chosen source domain. -/
theorem single_of_bounds (w : CW) (hP : ∀ i,‖w.1 i‖≤4) (hQ : ∀ i,‖w.2 i‖≤4) (hI : ∀ i,i≠2 → ‖(w.2 i)⁻¹‖≤4) (i : Fin 3) : ‖single 2 i w‖≤16 := by
  by_cases hi : i=2
  · simp [single,hi]
  · rw [single,if_neg hi,div_eq_mul_inv,norm_mul]
    have h := mul_le_mul (hQ 2)
      (hI i hi) (norm_nonneg _) (by norm_num : (0:ℝ)≤4)
    norm_num at h
    simpa only [norm_inv] using h


theorem pair_of_bounds (w : CW) (hP : ∀ i,‖w.1 i‖≤4) (hQ : ∀ i,‖w.2 i‖≤4) (hI : ∀ i,i≠2 → ‖(w.2 i)⁻¹‖≤4) (i j : Fin 3) (hij : i≠j) :
    ‖pair 2 i j w‖≤64 := by
  by_cases hi : i=2
  · subst i
    simp only [pair,ite_true,one_div]
    linarith [hI j (Ne.symm hij)]
  · by_cases hj : j=2
    · subst j
      simp only [pair,if_neg hi,ite_true,one_div]
      linarith [hI i hi]
    · rw [pair,if_neg hi,if_neg hj,div_eq_mul_inv,mul_inv,norm_mul,norm_mul]
      calc
        _ ≤ (4:ℝ)*(4*4) := by
          gcongr
          · exact hQ 2
          · exact hI i hi
          · exact hI j hj
        _ = _ := by norm_num


theorem cross_of_bounds (F : CW → ℂ) (w : CW) (hP : ∀ i,‖w.1 i‖≤4) (hQ : ∀ i,‖w.2 i‖≤4) (hI : ∀ i,i≠2 → ‖(w.2 i)⁻¹‖≤4) (B2 : ℝ) (hB : 0≤B2)
    (hPP : ∀ i j,‖fderiv ℂ (fderiv ℂ F) w (Pdir i) (Pdir j)‖≤B2)
    (hPQ : ∀ i j,‖fderiv ℂ (fderiv ℂ F) w (Pdir i) (Qdir j)‖≤B2)
    (hQP : ∀ i j,‖fderiv ℂ (fderiv ℂ F) w (Qdir i) (Pdir j)‖≤B2)
    (hQQ : ∀ i j,‖fderiv ℂ (fderiv ℂ F) w (Qdir i) (Qdir j)‖≤B2)
    (i j : Fin 3) :
    ‖(if i≠j then w.1 i*w.1 j*(
      w.2 2*fderiv ℂ (fderiv ℂ F) w (Pdir i) (Pdir j)-
      w.1 j*single 2 j w*fderiv ℂ (fderiv ℂ F) w (Pdir i) (Qdir j)-
      w.1 i*single 2 i w*fderiv ℂ (fderiv ℂ F) w (Qdir i) (Pdir j)+
      w.1 i*w.1 j*pair 2 i j w*fderiv ℂ (fderiv ℂ F) w (Qdir i) (Qdir j)) else 0)‖≤18496*B2 := by
  by_cases hij : i≠j
  · rw [if_pos hij,norm_mul,norm_mul]
    have ha : ‖w.2 2*fderiv ℂ (fderiv ℂ F) w (Pdir i) (Pdir j)‖≤4*B2 := by
      rw [norm_mul];gcongr;exact hQ 2;exact hPP i j
    have hb : ‖w.1 j*single 2 j w*fderiv ℂ (fderiv ℂ F) w (Pdir i) (Qdir j)‖≤4*16*B2 := by
      simp only [norm_mul];gcongr;exact hP j;exact single_of_bounds w hP hQ hI j;exact hPQ i j
    have hc : ‖w.1 i*single 2 i w*fderiv ℂ (fderiv ℂ F) w (Qdir i) (Pdir j)‖≤4*16*B2 := by
      simp only [norm_mul];gcongr;exact hP i;exact single_of_bounds w hP hQ hI i;exact hQP i j
    have hd : ‖w.1 i*w.1 j*pair 2 i j w*fderiv ℂ (fderiv ℂ F) w (Qdir i) (Qdir j)‖≤4*4*64*B2 := by
      simp only [norm_mul];gcongr;exact hP i;exact hP j;exact pair_of_bounds w hP hQ hI i j hij;exact hQQ i j
    have hsum : ‖w.2 2*fderiv ℂ (fderiv ℂ F) w (Pdir i) (Pdir j)-
      w.1 j*single 2 j w*fderiv ℂ (fderiv ℂ F) w (Pdir i) (Qdir j)-
      w.1 i*single 2 i w*fderiv ℂ (fderiv ℂ F) w (Qdir i) (Pdir j)+
      w.1 i*w.1 j*pair 2 i j w*fderiv ℂ (fderiv ℂ F) w (Qdir i) (Qdir j)‖≤1156*B2 := by
      have ht := norm_four
        (w.2 2*fderiv ℂ (fderiv ℂ F) w (Pdir i) (Pdir j))
        (w.1 j*single 2 j w*fderiv ℂ (fderiv ℂ F) w (Pdir i) (Qdir j))
        (w.1 i*single 2 i w*fderiv ℂ (fderiv ℂ F) w (Qdir i) (Pdir j))
        (w.1 i*w.1 j*pair 2 i j w*fderiv ℂ (fderiv ℂ F) w (Qdir i) (Qdir j))
      linarith
    calc
      _ ≤ (4:ℝ)*4*(1156*B2) := by gcongr;exact hP i;exact hP j
      _ = _ := by ring
  · simp only [if_neg hij,norm_zero]
    positivity


theorem regularized_of_bounds (F : CW → ℂ) (w : CW) (hP : ∀ i,‖w.1 i‖≤4) (hQ : ∀ i,‖w.2 i‖≤4) (hI : ∀ i,i≠2 → ‖(w.2 i)⁻¹‖≤4) (B1 B2 : ℝ)
    (hB1 : 0≤B1) (hB2 : 0≤B2)
    (hP1 : ∀ i,‖fderiv ℂ F w (Pdir i)‖≤B1)
    (hQ1 : ∀ i,‖fderiv ℂ F w (Qdir i)‖≤B1)
    (hPP : ∀ i j,‖fderiv ℂ (fderiv ℂ F) w (Pdir i) (Pdir j)‖≤B2)
    (hPQ : ∀ i j,‖fderiv ℂ (fderiv ℂ F) w (Pdir i) (Qdir j)‖≤B2)
    (hQP : ∀ i j,‖fderiv ℂ (fderiv ℂ F) w (Qdir i) (Pdir j)‖≤B2)
    (hQQ : ∀ i j,‖fderiv ℂ (fderiv ℂ F) w (Qdir i) (Qdir j)‖≤B2) :
    ‖regularized 2 F w‖≤912*B1+167232*B2 := by
  unfold regularized
  apply (norm_sum_le _ _).trans
  have hterm : ∀ i : Fin 3,‖w.2 2*w.2 i^2*fderiv ℂ (fderiv ℂ F) w (Pdir i) (Pdir i)-
    w.2 2*w.1 i*w.2 i*(fderiv ℂ (fderiv ℂ F) w (Pdir i) (Qdir i)+
      fderiv ℂ (fderiv ℂ F) w (Qdir i) (Pdir i))+
    w.2 2*w.1 i^2*fderiv ℂ (fderiv ℂ F) w (Qdir i) (Qdir i)+
    (w.1 i^2*single 2 i w-w.2 2*w.2 i)*fderiv ℂ F w (Qdir i)-
    2*w.2 2*w.1 i*fderiv ℂ F w (Pdir i)-
    ∑ j,if i≠j then w.1 i*w.1 j*(
      w.2 2*fderiv ℂ (fderiv ℂ F) w (Pdir i) (Pdir j)-
      w.1 j*single 2 j w*fderiv ℂ (fderiv ℂ F) w (Pdir i) (Qdir j)-
      w.1 i*single 2 i w*fderiv ℂ (fderiv ℂ F) w (Qdir i) (Pdir j)+
      w.1 i*w.1 j*pair 2 i j w*fderiv ℂ (fderiv ℂ F) w (Qdir i) (Qdir j)) else 0‖≤304*B1+55744*B2 := by
    intro i
    have ha : ‖w.2 2*w.2 i^2*fderiv ℂ (fderiv ℂ F) w (Pdir i) (Pdir i)‖≤64*B2 := by
      simp only [norm_mul,norm_pow]
      calc
        _ ≤ (4:ℝ)*4^2*B2 := by gcongr;exact hQ 2;exact hQ i;exact hPP i i
        _ = _ := by ring
    have hb : ‖w.2 2*w.1 i*w.2 i*(fderiv ℂ (fderiv ℂ F) w (Pdir i) (Qdir i)+
      fderiv ℂ (fderiv ℂ F) w (Qdir i) (Pdir i))‖≤128*B2 := by
      rw [norm_mul,norm_mul,norm_mul]
      have hh : ‖fderiv ℂ (fderiv ℂ F) w (Pdir i) (Qdir i)+
        fderiv ℂ (fderiv ℂ F) w (Qdir i) (Pdir i)‖≤2*B2 :=
        (norm_add_le _ _).trans (by linarith [hPQ i i,hQP i i])
      calc
        _ ≤ (4:ℝ)*4*4*(2*B2) := by gcongr;exact hQ 2;exact hP i;exact hQ i
        _ = _ := by ring
    have hc : ‖w.2 2*w.1 i^2*fderiv ℂ (fderiv ℂ F) w (Qdir i) (Qdir i)‖≤64*B2 := by
      simp only [norm_mul,norm_pow]
      calc
        _ ≤ (4:ℝ)*4^2*B2 := by gcongr;exact hQ 2;exact hP i;exact hQQ i i
        _ = _ := by ring
    have hd : ‖(w.1 i^2*single 2 i w-w.2 2*w.2 i)*fderiv ℂ F w (Qdir i)‖≤272*B1 := by
      rw [norm_mul]
      have ht : ‖w.1 i^2*single 2 i w-w.2 2*w.2 i‖≤272 := by
        apply (norm_sub_le _ _).trans
        simp only [norm_mul,norm_pow]
        calc
          _ ≤ (4:ℝ)^2*16+4*4 := by gcongr;exact hP i;exact single_of_bounds w hP hQ hI i;exact hQ 2;exact hQ i
          _ = _ := by norm_num
      exact mul_le_mul ht (hQ1 i) (norm_nonneg _) (by norm_num)
    have he : ‖2*w.2 2*w.1 i*fderiv ℂ F w (Pdir i)‖≤32*B1 := by
      simp only [norm_mul,Complex.norm_ofNat]
      calc
        _ ≤ (2:ℝ)*4*4*B1 := by gcongr;exact hQ 2;exact hP i;exact hP1 i
        _ = _ := by ring
    have hf : ‖∑ j : Fin 3,if i≠j then w.1 i*w.1 j*(
      w.2 2*fderiv ℂ (fderiv ℂ F) w (Pdir i) (Pdir j)-
      w.1 j*single 2 j w*fderiv ℂ (fderiv ℂ F) w (Pdir i) (Qdir j)-
      w.1 i*single 2 i w*fderiv ℂ (fderiv ℂ F) w (Qdir i) (Pdir j)+
      w.1 i*w.1 j*pair 2 i j w*fderiv ℂ (fderiv ℂ F) w (Qdir i) (Qdir j)) else 0‖≤55488*B2 := by
      apply (norm_sum_le _ _).trans
      calc
        _ ≤ ∑ j : Fin 3,18496*B2 := Finset.sum_le_sum (fun j hj => cross_of_bounds F w hP hQ hI B2 hB2 hPP hPQ hQP hQQ i j)
        _ = _ := by norm_num;ring
    have ht := norm_six
      (w.2 2*w.2 i^2*fderiv ℂ (fderiv ℂ F) w (Pdir i) (Pdir i))
      (w.2 2*w.1 i*w.2 i*(fderiv ℂ (fderiv ℂ F) w (Pdir i) (Qdir i)+
        fderiv ℂ (fderiv ℂ F) w (Qdir i) (Pdir i)))
      (w.2 2*w.1 i^2*fderiv ℂ (fderiv ℂ F) w (Qdir i) (Qdir i))
      ((w.1 i^2*single 2 i w-w.2 2*w.2 i)*fderiv ℂ F w (Qdir i))
      (2*w.2 2*w.1 i*fderiv ℂ F w (Pdir i))
      (∑ j,if i≠j then w.1 i*w.1 j*(
        w.2 2*fderiv ℂ (fderiv ℂ F) w (Pdir i) (Pdir j)-
        w.1 j*single 2 j w*fderiv ℂ (fderiv ℂ F) w (Pdir i) (Qdir j)-
        w.1 i*single 2 i w*fderiv ℂ (fderiv ℂ F) w (Qdir i) (Pdir j)+
        w.1 i*w.1 j*pair 2 i j w*fderiv ℂ (fderiv ℂ F) w (Qdir i) (Qdir j)) else 0)
    linarith
  calc
    _ ≤ ∑ i : Fin 3,(304*B1+55744*B2) := Finset.sum_le_sum (fun i hi => hterm i)
    _ = _ := by norm_num;ring


/-- Every inverse used below is unselected:Q2 may vanish. -/
theorem unselected_inverse (p : CP) (hp : p∈D) (i : Fin 3) (hi : i≠2) :
    ‖((data p).2 i)⁻¹‖≤4 := by
  have h := ThinPartVertexTrialValueBound.unselected_inverse_bounds p hp
  fin_cases i
  · exact h.1
  · exact h.2
  · contradiction

theorem single_bound (p : CP) (hp : p∈D) (i : Fin 3) : ‖single 2 i (data p)‖≤16 :=
  single_of_bounds (data p) (ThinPartVertexTrialValueBound.coordinate_bounds p hp).1 (ThinPartVertexTrialValueBound.coordinate_bounds p hp).2 (unselected_inverse p hp) i

theorem pair_bound (p : CP) (hp : p∈D) (i j : Fin 3) (hij : i≠j) :
    ‖pair 2 i j (data p)‖≤64 :=
  pair_of_bounds (data p) (ThinPartVertexTrialValueBound.coordinate_bounds p hp).1 (ThinPartVertexTrialValueBound.coordinate_bounds p hp).2 (unselected_inverse p hp) i j hij

/-- The actual round coefficient is determined by the same source height. -/
theorem round_identity (p : CP) (hp : p∈safe) :
    ThinPartComplexVertex.round p=(height p+1)^2/(height p)^2 := by
  have hn := (ThinPartComplexVertex.denominators p hp).1
  have hn1 := (ThinPartComplexVertex.denominators p hp).2.1
  rw [ThinPartComplexVertex.round,ThinPartComplexVertex.project_denominator p hp]
  field_simp [hn,hn1] <;> ring

theorem round_upper (p : CP) (hp : p∈D) : ‖ThinPartComplexVertex.round p‖≤36 := by
  have hn := ThinPartVertexResidualBound.ellipse_height_lower p hp
  have hN := ThinPartVertexTrialValueBound.height_upper p hp
  have hn0 : 0<‖height p‖ := by linarith
  have hn1 : ‖height p+1‖≤3 := by
    have h := norm_add_le (height p) (1:ℂ)
    rw [norm_one] at h
    linarith
  rw [round_identity p (ThinPartVertexEffectiveEllipse.product_admission p hp).1,norm_div,norm_pow,norm_pow]
  apply (div_le_iff₀ (sq_pos_of_pos hn0)).2
  have hu := pow_le_pow_left₀ (norm_nonneg _) hn1 2
  have hl := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/2) hn 2
  nlinarith

/-- A coefficient bound for one ordered off-diagonal summand of the literal operator. -/
theorem cross_bound (F : CW → ℂ) (p : CP) (hp : p∈D) (B2 : ℝ) (hB : 0≤B2)
    (hPP : ∀ i j,‖fderiv ℂ (fderiv ℂ F) (data p) (Pdir i) (Pdir j)‖≤B2)
    (hPQ : ∀ i j,‖fderiv ℂ (fderiv ℂ F) (data p) (Pdir i) (Qdir j)‖≤B2)
    (hQP : ∀ i j,‖fderiv ℂ (fderiv ℂ F) (data p) (Qdir i) (Pdir j)‖≤B2)
    (hQQ : ∀ i j,‖fderiv ℂ (fderiv ℂ F) (data p) (Qdir i) (Qdir j)‖≤B2)
    (i j : Fin 3) :
    ‖(if i≠j then (data p).1 i*(data p).1 j*(
      (data p).2 2*fderiv ℂ (fderiv ℂ F) (data p) (Pdir i) (Pdir j)-
      (data p).1 j*single 2 j (data p)*fderiv ℂ (fderiv ℂ F) (data p) (Pdir i) (Qdir j)-
      (data p).1 i*single 2 i (data p)*fderiv ℂ (fderiv ℂ F) (data p) (Qdir i) (Pdir j)+
      (data p).1 i*(data p).1 j*pair 2 i j (data p)*fderiv ℂ (fderiv ℂ F) (data p) (Qdir i) (Qdir j)) else 0)‖≤18496*B2 :=
  cross_of_bounds F (data p) (ThinPartVertexTrialValueBound.coordinate_bounds p hp).1 (ThinPartVertexTrialValueBound.coordinate_bounds p hp).2 (unselected_inverse p hp) B2 hB hPP hPQ hQP hQQ i j

/-- Actual ordered derivative values bound the full selected-root-cancelled operator. -/
theorem regularized_bound (F : CW → ℂ) (p : CP) (hp : p∈D) (B1 B2 : ℝ)
    (hB1 : 0≤B1) (hB2 : 0≤B2)
    (hP1 : ∀ i,‖fderiv ℂ F (data p) (Pdir i)‖≤B1)
    (hQ1 : ∀ i,‖fderiv ℂ F (data p) (Qdir i)‖≤B1)
    (hPP : ∀ i j,‖fderiv ℂ (fderiv ℂ F) (data p) (Pdir i) (Pdir j)‖≤B2)
    (hPQ : ∀ i j,‖fderiv ℂ (fderiv ℂ F) (data p) (Pdir i) (Qdir j)‖≤B2)
    (hQP : ∀ i j,‖fderiv ℂ (fderiv ℂ F) (data p) (Qdir i) (Pdir j)‖≤B2)
    (hQQ : ∀ i j,‖fderiv ℂ (fderiv ℂ F) (data p) (Qdir i) (Qdir j)‖≤B2) :
    ‖regularized 2 F (data p)‖≤912*B1+167232*B2 :=
  regularized_of_bounds F (data p) (ThinPartVertexTrialValueBound.coordinate_bounds p hp).1 (ThinPartVertexTrialValueBound.coordinate_bounds p hp).2 (unselected_inverse p hp) B1 B2 hB1 hB2 hP1 hQ1 hPP hPQ hQP hQQ

/-- The actual flatExtension is bounded from the six directional derivative families. -/
theorem flat_bound (F : CW → ℂ) (p : CP) (hp : p∈D) (B1 B2 : ℝ)
    (hB1 : 0≤B1) (hB2 : 0≤B2)
    (hP1 : ∀ i,‖fderiv ℂ F (data p) (Pdir i)‖≤B1)
    (hQ1 : ∀ i,‖fderiv ℂ F (data p) (Qdir i)‖≤B1)
    (hPP : ∀ i j,‖fderiv ℂ (fderiv ℂ F) (data p) (Pdir i) (Pdir j)‖≤B2)
    (hPQ : ∀ i j,‖fderiv ℂ (fderiv ℂ F) (data p) (Pdir i) (Qdir j)‖≤B2)
    (hQP : ∀ i j,‖fderiv ℂ (fderiv ℂ F) (data p) (Qdir i) (Pdir j)‖≤B2)
    (hQQ : ∀ i j,‖fderiv ℂ (fderiv ℂ F) (data p) (Qdir i) (Qdir j)‖≤B2) :
    ‖flatExtension F p‖≤(2:ℝ)^24*(B1+B2) := by
  rw [flatExtension,norm_mul,norm_neg]
  have hr := round_upper p hp
  have hreg := regularized_bound F p hp B1 B2 hB1 hB2 hP1 hQ1 hPP hPQ hQP hQQ
  have hm := mul_le_mul hr hreg (norm_nonneg _) (by norm_num : (0:ℝ)≤36)
  norm_num
  nlinarith

/-- Uniform derivative budgets imply an actual full-product flatExtension bound. -/
theorem uniform_flat_bound (F : CW → ℂ) (B1 B2 : ℝ) (hB1 : 0≤B1) (hB2 : 0≤B2)
    (hfirst : ∀ p∈D,∀ i,‖fderiv ℂ F (data p) (Pdir i)‖≤B1 ∧
      ‖fderiv ℂ F (data p) (Qdir i)‖≤B1)
    (hsecond : ∀ p∈D,∀ i j,
      ‖fderiv ℂ (fderiv ℂ F) (data p) (Pdir i) (Pdir j)‖≤B2 ∧
      ‖fderiv ℂ (fderiv ℂ F) (data p) (Pdir i) (Qdir j)‖≤B2 ∧
      ‖fderiv ℂ (fderiv ℂ F) (data p) (Qdir i) (Pdir j)‖≤B2 ∧
      ‖fderiv ℂ (fderiv ℂ F) (data p) (Qdir i) (Qdir j)‖≤B2) :
    ∀ p∈D,‖flatExtension F p‖≤(2:ℝ)^24*(B1+B2) := by
  intro p hp
  exact flat_bound F p hp B1 B2 hB1 hB2 (fun i => (hfirst p hp i).1)
    (fun i => (hfirst p hp i).2) (fun i j => (hsecond p hp i j).1)
    (fun i j => (hsecond p hp i j).2.1) (fun i j => (hsecond p hp i j).2.2.1)
    (fun i j => (hsecond p hp i j).2.2.2)

theorem finite_residual_bound {ι : Type*} (s : Finset ι) (coef : ι → ℂ)
    (a b : ι → ℕ) (c d : ι → Fin 2) (i j k : Fin 3) (sigma : ℂ)
    (B1 B2 : ℝ) (hB1 : 0≤B1) (hB2 : 0≤B2)
    (hfirst : ∀ p∈D,∀ n,
      ‖fderiv ℂ (ThinPartComplexResidual.finiteTrial s coef a b c d i j k) (data p) (Pdir n)‖≤B1 ∧
      ‖fderiv ℂ (ThinPartComplexResidual.finiteTrial s coef a b c d i j k) (data p) (Qdir n)‖≤B1)
    (hsecond : ∀ p∈D,∀ n m,
      ‖fderiv ℂ (fderiv ℂ (ThinPartComplexResidual.finiteTrial s coef a b c d i j k)) (data p) (Pdir n) (Pdir m)‖≤B2 ∧
      ‖fderiv ℂ (fderiv ℂ (ThinPartComplexResidual.finiteTrial s coef a b c d i j k)) (data p) (Pdir n) (Qdir m)‖≤B2 ∧
      ‖fderiv ℂ (fderiv ℂ (ThinPartComplexResidual.finiteTrial s coef a b c d i j k)) (data p) (Qdir n) (Pdir m)‖≤B2 ∧
      ‖fderiv ℂ (fderiv ℂ (ThinPartComplexResidual.finiteTrial s coef a b c d i j k)) (data p) (Qdir n) (Qdir m)‖≤B2) :
    ∀ p∈D,‖ThinPartVertexResidualDensity.residual ThinPartVertexHypergeometric.density sigma
      (ThinPartComplexResidual.finiteTrial s coef a b c d i j k) p‖≤
        ThinPartVertexResidualBound.budget sigma ((2:ℝ)^24*(B1+B2))
          (ThinPartVertexTrialValueBound.valueMajorant s coef a b c d) := by
  apply ThinPartVertexTrialValueBound.finite_residual_bound s coef a b c d i j k sigma
    ((2:ℝ)^24*(B1+B2)) (by positivity)
  exact uniform_flat_bound _ B1 B2 hB1 hB2 hfirst hsecond

theorem endpoint_correction {ι : Type*} (s : Finset ι) (coef : ι → ℂ)
    (a b : ι → ℕ) (c d : ι → Fin 2) (i j k : Fin 3) (sigma : ℂ)
    (B1 B2 : ℝ) (hB1 : 0≤B1) (hB2 : 0≤B2)
    (hfirst : ∀ p∈D,∀ n,
      ‖fderiv ℂ (ThinPartComplexResidual.finiteTrial s coef a b c d i j k) (data p) (Pdir n)‖≤B1 ∧
      ‖fderiv ℂ (ThinPartComplexResidual.finiteTrial s coef a b c d i j k) (data p) (Qdir n)‖≤B1)
    (hsecond : ∀ p∈D,∀ n m,
      ‖fderiv ℂ (fderiv ℂ (ThinPartComplexResidual.finiteTrial s coef a b c d i j k)) (data p) (Pdir n) (Pdir m)‖≤B2 ∧
      ‖fderiv ℂ (fderiv ℂ (ThinPartComplexResidual.finiteTrial s coef a b c d i j k)) (data p) (Pdir n) (Qdir m)‖≤B2 ∧
      ‖fderiv ℂ (fderiv ℂ (ThinPartComplexResidual.finiteTrial s coef a b c d i j k)) (data p) (Qdir n) (Pdir m)‖≤B2 ∧
      ‖fderiv ℂ (fderiv ℂ (ThinPartComplexResidual.finiteTrial s coef a b c d i j k)) (data p) (Qdir n) (Qdir m)‖≤B2)
    (t : ℝ) (ht : |t-Real.pi/4|≤Real.pi/1760) :
    let F := ThinPartVertexResidualDensity.residual ThinPartVertexHypergeometric.density sigma
      (ThinPartComplexResidual.finiteTrial s coef a b c d i j k)
    ‖(∫ x in (-(1/1000:ℝ))..(1/1000:ℝ),∫ y in (0:ℝ)..t,F (x,y))-
      (∫ x in (-(1/1000:ℝ))..(1/1000:ℝ),∫ y in (0:ℝ)..(Real.pi/4),F (x,y))‖≤
      |t-Real.pi/4| *((1/1000:ℝ)-(-(1/1000:ℝ)))*
        ThinPartVertexResidualBound.budget sigma ((2:ℝ)^24*(B1+B2))
          (ThinPartVertexTrialValueBound.valueMajorant s coef a b c d) := by
  apply ThinPartVertexTrialValueBound.endpoint_correction s coef a b c d i j k sigma
    ((2:ℝ)^24*(B1+B2)) (by positivity) _ t ht
  exact uniform_flat_bound _ B1 B2 hB1 hB2 hfirst hsecond

/-- Differentiate the actual nonconstant branch trial in the six independent coordinates. -/
theorem product_derivatives (i : Fin 3) (z : CW) :
    fderiv ℂ (fun y : CW => y.1 i*y.2 i) z=
      z.1 i • ThinPartComplexResidual.Qproj i+z.2 i • ThinPartComplexResidual.Pproj i ∧
    fderiv ℂ (fderiv ℂ (fun y : CW => y.1 i*y.2 i)) z=
      (ThinPartComplexResidual.Pproj i).smulRight (ThinPartComplexResidual.Qproj i)+
      (ThinPartComplexResidual.Qproj i).smulRight (ThinPartComplexResidual.Pproj i) := by
  have hh (y : CW) := (ThinPartComplexResidual.Pproj_hasFDerivAt i y).fun_mul
    (ThinPartComplexResidual.Qproj_hasFDerivAt i y)
  have he : fderiv ℂ (fun y : CW => y.1 i*y.2 i)=
      (fun y => y.1 i • ThinPartComplexResidual.Qproj i+y.2 i • ThinPartComplexResidual.Pproj i) := by
    funext y;exact (hh y).fderiv
  refine ⟨(hh z).fderiv,?_⟩
  rw [he]
  exact (((ThinPartComplexResidual.Pproj_hasFDerivAt i z).smul_const (ThinPartComplexResidual.Qproj i)).add
    ((ThinPartComplexResidual.Qproj_hasFDerivAt i z).smul_const (ThinPartComplexResidual.Pproj i))).fderiv

theorem product_jet_bounds (p : CP) (hp : p∈D) :
    let F := fun y : CW => y.1 2*y.2 2
    (∀ i,‖fderiv ℂ F (data p) (Pdir i)‖≤4 ∧ ‖fderiv ℂ F (data p) (Qdir i)‖≤4) ∧
    (∀ i j,‖fderiv ℂ (fderiv ℂ F) (data p) (Pdir i) (Pdir j)‖≤2 ∧
      ‖fderiv ℂ (fderiv ℂ F) (data p) (Pdir i) (Qdir j)‖≤2 ∧
      ‖fderiv ℂ (fderiv ℂ F) (data p) (Qdir i) (Pdir j)‖≤2 ∧
      ‖fderiv ℂ (fderiv ℂ F) (data p) (Qdir i) (Qdir j)‖≤2) := by
  dsimp only
  rw [(product_derivatives 2 (data p)).1,(product_derivatives 2 (data p)).2]
  have hP := (ThinPartVertexTrialValueBound.coordinate_bounds p hp).1 2
  have hQ := (ThinPartVertexTrialValueBound.coordinate_bounds p hp).2 2
  constructor
  · intro i;fin_cases i <;>
      simpa [ThinPartComplexResidual.Pproj,ThinPartComplexResidual.Qproj,Pdir,Qdir,
        ThinPartComplexResidual.castW_apply,ThinPartResidualPole.Pdir,ThinPartResidualPole.Qdir,
        ThinPartStereographicDerivatives.unit] using And.intro hQ hP
  · intro i j;fin_cases i <;> fin_cases j <;>
      norm_num [ThinPartComplexResidual.Pproj,ThinPartComplexResidual.Qproj,Pdir,Qdir,
        ThinPartComplexResidual.castW_apply,ThinPartResidualPole.Pdir,ThinPartResidualPole.Qdir,
        ThinPartStereographicDerivatives.unit]

/-- The actual selected root vanishes while the extended nonconstant trial stays nonzero. -/
theorem product_model :
    (∀ p∈D,‖flatExtension (fun y : CW => y.1 2*y.2 2) p‖≤(2:ℝ)^24*(4+2)) ∧
      flatExtension (fun y : CW => y.1 2*y.2 2) (ThinPartComplexVertex.ofReal (0,Real.pi/8))= -4 := by
  refine ⟨?_,ThinPartComplexResidual.vertex_product_model.2.1⟩
  exact uniform_flat_bound _ 4 2 (by norm_num) (by norm_num)
    (fun p hp => (product_jet_bounds p hp).1) (fun p hp => (product_jet_bounds p hp).2)

end Bolza.ThinPartVertexOperatorBound
