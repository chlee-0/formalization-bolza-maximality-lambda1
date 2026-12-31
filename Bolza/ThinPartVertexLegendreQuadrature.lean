/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartVertexLegendreOrthogonality
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-! Integral Lagrange weights at an explicit list of actual ordinary Legendre roots.
Root-list existence and runtime derivative-weight matching remain separate. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartVertexLegendreQuadrature
open Set Polynomial MeasureTheory
open ThinPartVertexLegendreOrthogonality (ordinary ordinary_degree ordinary_orthogonal)

def basis (n : ℕ) (x : Fin n → ℝ) (i : Fin n) : ℝ[X] := Lagrange.basis Finset.univ x i

def weight (n : ℕ) (x : Fin n → ℝ) (i : Fin n) : ℝ := ∫ t in (-1:ℝ)..1,(basis n x i).eval t

theorem basis_self (n : ℕ) (x : Fin n → ℝ) (hx : Function.Injective x) (i : Fin n) :
    (basis n x i).eval (x i)=1 := Lagrange.eval_basis_self hx.injOn (Finset.mem_univ i)

theorem basis_other (n : ℕ) (x : Fin n → ℝ) (i j : Fin n) (hij : i≠j) :
    (basis n x i).eval (x j)=0 := Lagrange.eval_basis_of_ne hij (Finset.mem_univ j)

theorem basis_degree (n : ℕ) (x : Fin n → ℝ) (hx : Function.Injective x) (i : Fin n) :
    (basis n x i).natDegree=n-1 := by
  simpa only [basis,Finset.card_univ,Fintype.card_fin] using
    Lagrange.natDegree_basis hx.injOn (Finset.mem_univ i)

/-- Actual integrated interpolation gives exactness below the node count. -/
theorem exact_low (n : ℕ) (x : Fin n → ℝ) (hx : Function.Injective x)
    (p : ℝ[X]) (hp : p.natDegree<n) :
    (∫ t in (-1:ℝ)..1,p.eval t)=∑ i,weight n x i*p.eval (x i) := by
  have hd : p.degree<(Finset.univ : Finset (Fin n)).card := by
    simp only [Finset.card_univ,Fintype.card_fin]
    exact Polynomial.degree_le_natDegree.trans_lt (by exact_mod_cast hp)
  have h := Lagrange.eq_interpolate (s:=Finset.univ) hx.injOn hd
  have he (t : ℝ) : p.eval t=∑ i,p.eval (x i)*(basis n x i).eval t := by
    conv_lhs => rw [h]
    simp only [Lagrange.interpolate_apply,Polynomial.eval_finsetSum,Polynomial.eval_mul,
      Polynomial.eval_C,basis]
  have hi : (∫ t in (-1:ℝ)..1,p.eval t)=
      (∫ t in (-1:ℝ)..1,∑ i,p.eval (x i)*(basis n x i).eval t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    exact he t
  rw [hi]
  rw [intervalIntegral.integral_finsetSum (fun i hi =>
    ((basis n x i).continuous.const_mul (p.eval (x i))).intervalIntegrable _ _)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [intervalIntegral.integral_const_mul]
  exact mul_comm _ _

/-- Division by the actual nonmonic polynomial retains the correct quotient degree. -/
theorem quotient_degree (n : ℕ) (hn : 0<n) (p : ℝ[X]) (hp : p.natDegree<2*n) :
    (p/ordinary n).natDegree<n := by
  have hP : ordinary n≠0 := by
    intro he
    have h := ThinPartVertexLegendreOrthogonality.ordinary_one n
    rw [he,Polynomial.eval_zero] at h
    norm_num at h
  by_cases hq : p/ordinary n=0
  · simpa only [hq,Polynomial.natDegree_zero] using hn
  have hp0 : p≠0 := by intro h;apply hq;simp [h]
  have hle : (ordinary n).degree≤p.degree := by
    by_contra hh
    exact hq ((Polynomial.div_eq_zero_iff hP).2 (lt_of_not_ge hh))
  have h := Polynomial.degree_add_div hP hle
  rw [Polynomial.degree_eq_natDegree hP,Polynomial.degree_eq_natDegree hq,
    Polynomial.degree_eq_natDegree hp0] at h
  have he : (ordinary n).natDegree+(p/ordinary n).natDegree=p.natDegree := by exact_mod_cast h
  rw [ordinary_degree] at he
  omega

/-- Ordinary orthogonality plus actual root evaluation derives exactness below2n.
No quadrature-exactness law is assumed. -/
theorem exact_double (n : ℕ) (hn : 0<n) (x : Fin n → ℝ) (hx : Function.Injective x)
    (hroot : ∀ i,(ordinary n).eval (x i)=0) (p : ℝ[X]) (hp : p.natDegree<2*n) :
    (∫ t in (-1:ℝ)..1,p.eval t)=∑ i,weight n x i*p.eval (x i) := by
  have hd := quotient_degree n hn p hp
  have hrem : (p%ordinary n).natDegree<n := by
    have h := Polynomial.natDegree_mod_lt p (q:=ordinary n) (by rw [ordinary_degree];omega)
    rwa [ordinary_degree] at h
  have hi := ordinary_orthogonal n (p/ordinary n) hd
  have hl := exact_low n x hx (p%ordinary n) hrem
  have he := EuclideanDomain.div_add_mod p (ordinary n)
  have hv (t : ℝ) : p.eval t=(ordinary n).eval t*(p/ordinary n).eval t+(p%ordinary n).eval t := by
    conv_lhs => rw [←he]
    simp only [Polynomial.eval_add,Polynomial.eval_mul]
  have hi' : (∫ t in (-1:ℝ)..1,p.eval t)=
      (∫ t in (-1:ℝ)..1,(ordinary n).eval t*(p/ordinary n).eval t+(p%ordinary n).eval t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    exact hv t
  rw [hi',intervalIntegral.integral_add
    (f:=fun t : ℝ => (ordinary n).eval t*(p/ordinary n).eval t)
    (g:=fun t : ℝ => (p%ordinary n).eval t)
    (((ordinary n).continuous.mul (p/ordinary n).continuous).intervalIntegrable _ _)
    ((p%ordinary n).continuous.intervalIntegrable _ _),hi,zero_add,hl]
  apply Finset.sum_congr rfl
  intro i hi
  rw [hv,hroot,zero_mul,zero_add]

/-- Positivity is derived AFTER exactness by integrating the squared basis. -/
theorem weight_positive (n : ℕ) (hn : 0<n) (x : Fin n → ℝ) (hx : Function.Injective x)
    (hroot : ∀ i,(ordinary n).eval (x i)=0)
    (hmem : ∀ i,x i∈Icc (-1:ℝ) 1) (i : Fin n) : 0<weight n x i := by
  have hd : ((basis n x i)^2).natDegree<2*n := by
    rw [Polynomial.natDegree_pow,basis_degree n x hx]
    omega
  have he := exact_double n hn x hx hroot ((basis n x i)^2) hd
  have hs : (∑ j,weight n x j*((basis n x i)^2).eval (x j))=weight n x i := by
    rw [Finset.sum_eq_single i]
    · rw [Polynomial.eval_pow,basis_self n x hx,pow_two,one_mul,mul_one]
    · intro j hj hji
      rw [Polynomial.eval_pow,basis_other n x i j (Ne.symm hji),zero_pow (by norm_num),mul_zero]
    · simp
  rw [hs] at he
  rw [←he]
  have h := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (f:=fun _ : ℝ => 0) (g:=fun t : ℝ => ((basis n x i)^2).eval t)
    (by norm_num : (-1:ℝ)<1) continuous_const.continuousOn
    (((basis n x i)^2).continuous.continuousOn)
    (by intro t ht;rw [Polynomial.eval_pow];positivity)
    ⟨x i,hmem i,by rw [Polynomial.eval_pow,basis_self n x hx];norm_num⟩
  simpa only [intervalIntegral.integral_zero] using h

theorem weight_sum (n : ℕ) (hn : 0<n) (x : Fin n → ℝ) (hx : Function.Injective x) :
    ∑ i,weight n x i=2 := by
  have h := exact_low n x hx (1:ℝ[X]) (by simpa using hn)
  convert h.symm using 1 <;> norm_num

/-- n distinct actual roots exhaust the degree-n polynomial's real roots. -/
theorem root_exhaustive (n : ℕ) (x : Fin n → ℝ) (hx : Function.Injective x)
    (hroot : ∀ i,(ordinary n).eval (x i)=0) (r : ℝ) (hr : (ordinary n).eval r=0) :
    ∃ i,x i=r := by
  classical
  by_contra hh
  have hnmem : r∉Finset.univ.image x := by
    simpa only [Finset.mem_image,Finset.mem_univ,true_and] using hh
  have hc : (insert r (Finset.univ.image x)).card=n+1 := by
    rw [Finset.card_insert_of_notMem hnmem,Finset.card_image_of_injective _ hx,
      Finset.card_univ,Fintype.card_fin]
  have hz : ordinary n=0 := by
    apply Polynomial.eq_zero_of_degree_lt_of_eval_finset_eq_zero (insert r (Finset.univ.image x))
    · rw [hc]
      exact Polynomial.degree_le_natDegree.trans_lt (by rw [ordinary_degree];exact_mod_cast (Nat.lt_succ_self n))
    · intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact hr
      · rcases Finset.mem_image.mp ht with ⟨i,hi,rfl⟩
        exact hroot i
  have h := ThinPartVertexLegendreOrthogonality.ordinary_one n
  rw [hz,Polynomial.eval_zero] at h
  norm_num at h

/-- Negation preserves the actual root set by the derived ordinary parity law. -/
theorem reflected_root (n : ℕ) (x : Fin n → ℝ) (hx : Function.Injective x)
    (hroot : ∀ i,(ordinary n).eval (x i)=0) (i : Fin n) : ∃ j,x j= -x i := by
  apply root_exhaustive n x hx hroot
  rw [ThinPartVertexLegendreOrthogonality.ordinary_parity,hroot,mul_zero]

def reflectionMap (n : ℕ) (x : Fin n → ℝ) (hx : Function.Injective x)
    (hroot : ∀ i,(ordinary n).eval (x i)=0) (i : Fin n) : Fin n :=
  Classical.choose (reflected_root n x hx hroot i)

theorem reflectionMap_spec (n : ℕ) (x : Fin n → ℝ) (hx : Function.Injective x)
    (hroot : ∀ i,(ordinary n).eval (x i)=0) (i : Fin n) :
    x (reflectionMap n x hx hroot i)= -x i := Classical.choose_spec (reflected_root n x hx hroot i)

theorem reflectionMap_involutive (n : ℕ) (x : Fin n → ℝ) (hx : Function.Injective x)
    (hroot : ∀ i,(ordinary n).eval (x i)=0) : Function.Involutive (reflectionMap n x hx hroot) := by
  intro i
  apply hx
  rw [reflectionMap_spec n x hx hroot,reflectionMap_spec n x hx hroot,neg_neg]

def reflection (n : ℕ) (x : Fin n → ℝ) (hx : Function.Injective x)
    (hroot : ∀ i,(ordinary n).eval (x i)=0) : Equiv.Perm (Fin n) :=
  Function.Involutive.toPerm _ (reflectionMap_involutive n x hx hroot)

theorem reflection_spec (n : ℕ) (x : Fin n → ℝ) (hx : Function.Injective x)
    (hroot : ∀ i,(ordinary n).eval (x i)=0) (i : Fin n) :
    x (reflection n x hx hroot i)= -x i := reflectionMap_spec n x hx hroot i

theorem basis_delta (n : ℕ) (x : Fin n → ℝ) (hx : Function.Injective x) (i j : Fin n) :
    (basis n x i).eval (x j)=if i=j then 1 else 0 := by
  by_cases h : i=j
  · subst j;rw [basis_self n x hx];simp
  · rw [basis_other n x i j h,ite_eq_right h]

/-- Uniqueness of interpolation transports the actual basis under reflection. -/
theorem basis_reflection (n : ℕ) (hn : 0<n) (x : Fin n → ℝ) (hx : Function.Injective x)
    (sigma : Equiv.Perm (Fin n)) (hneg : ∀ i,x (sigma i)= -x i) (i : Fin n) :
    basis n x (sigma i)=(basis n x i).comp (-X) := by
  have hinv : ∀ j,sigma (sigma j)=j := by
    intro j;apply hx;rw [hneg,hneg,neg_neg]
  have hd (j : Fin n) : (basis n x j).natDegree<n := by rw [basis_degree n x hx];omega
  apply Polynomial.eq_of_degrees_lt_of_eval_index_eq Finset.univ hx.injOn
  · simpa only [Finset.card_univ,Fintype.card_fin] using
      Polynomial.degree_le_natDegree.trans_lt (by exact_mod_cast hd (sigma i))
  · have hd' : ((basis n x i).comp (-X)).natDegree<n := by
      simpa only [Polynomial.natDegree_comp,Polynomial.natDegree_neg,Polynomial.natDegree_X,mul_one] using hd i
    simpa only [Finset.card_univ,Fintype.card_fin] using
      Polynomial.degree_le_natDegree.trans_lt (by exact_mod_cast hd')
  · intro j hj
    simp only [Polynomial.eval_comp,Polynomial.eval_neg,Polynomial.eval_X]
    rw [←hneg j,basis_delta n x hx,basis_delta n x hx]
    have he : sigma i=j ↔ i=sigma j := by
      constructor
      · intro h;rw [←h,hinv]
      · intro h;rw [h,hinv]
    simp only [he]

theorem weight_reflection (n : ℕ) (hn : 0<n) (x : Fin n → ℝ) (hx : Function.Injective x)
    (sigma : Equiv.Perm (Fin n)) (hneg : ∀ i,x (sigma i)= -x i) (i : Fin n) :
    weight n x (sigma i)=weight n x i := by
  unfold weight
  rw [basis_reflection n hn x hx sigma hneg]
  simp only [Polynomial.eval_comp,Polynomial.eval_neg,Polynomial.eval_X]
  simpa only [neg_neg] using intervalIntegral.integral_comp_neg
    (fun t : ℝ => (basis n x i).eval t) (a:=(-1:ℝ)) (b:=1)

/-- The library polynomial agrees with the actual trigonometric mode only on[-1,1]. -/
theorem mode_polynomial (k : ℕ) (t : ℝ) (ht : t∈Icc (-1:ℝ) 1) :
    (Polynomial.Chebyshev.T ℝ (k:ℤ)).eval t=ThinPartVertexGaussModes.mode k t := by
  have h := Polynomial.Chebyshev.T_real_cos (Real.arccos t) (k:ℤ)
  rw [Real.cos_arccos ht.1 ht.2] at h
  simpa only [ThinPartVertexGaussModes.mode,Int.cast_natCast] using h

/-- The required low even ordinary mode laws follow from polynomial exactness. -/
theorem exact_even_modes (n : ℕ) (hn : 0<n) (x : Fin n → ℝ) (hx : Function.Injective x)
    (hroot : ∀ i,(ordinary n).eval (x i)=0) (hmem : ∀ i,x i∈Icc (-1:ℝ) 1) :
    ∀ j<n,(∫ t in (-1:ℝ)..1,ThinPartVertexGaussModes.mode (2*j) t)=
      ThinPartVertexGaussModes.rule n x (weight n x) (ThinPartVertexGaussModes.mode (2*j)) := by
  intro j hj
  have hd : (Polynomial.Chebyshev.T ℝ ((2*j:ℕ):ℤ)).natDegree<2*n := by
    rw [Polynomial.Chebyshev.natDegree_T]
    norm_cast
    omega
  have h := exact_double n hn x hx hroot (Polynomial.Chebyshev.T ℝ ((2*j:ℕ):ℤ)) hd
  have he : (∫ t in (-1:ℝ)..1,(Polynomial.Chebyshev.T ℝ ((2*j:ℕ):ℤ)).eval t)=
      (∫ t in (-1:ℝ)..1,ThinPartVertexGaussModes.mode (2*j) t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    exact mode_polynomial _ t (by simpa only [uIcc_of_le (by norm_num : (-1:ℝ)≤1)] using ht)
  rw [he] at h
  simpa only [ThinPartVertexGaussModes.rule,mode_polynomial _ _ (hmem _)] using h

/-- The actual mathematical rule has N=n,conditional only on a distinct root list
in[-1,1]. No finite-rule law is supplied. Existence of that list remains separate. -/
theorem rule_of_roots (n : ℕ) (hn : 0<n) (x : Fin n → ℝ) (hx : Function.Injective x)
    (hroot : ∀ i,(ordinary n).eval (x i)=0) (hmem : ∀ i,x i∈Icc (-1:ℝ) 1) :
    (∀ i,0<weight n x i) ∧ (∑ i,weight n x i=2) ∧
    (∀ i,x (reflection n x hx hroot i)= -x i) ∧
    (∀ i,weight n x (reflection n x hx hroot i)=weight n x i) ∧
    (∀ j<n,(∫ t in (-1:ℝ)..1,ThinPartVertexGaussModes.mode (2*j) t)=
      ThinPartVertexGaussModes.rule n x (weight n x) (ThinPartVertexGaussModes.mode (2*j))) := by
  exact ⟨weight_positive n hn x hx hroot hmem,weight_sum n hn x hx,
    reflection_spec n x hx hroot,weight_reflection n hn x hx _ (reflection_spec n x hx hroot),
    exact_even_modes n hn x hx hroot hmem⟩

/-- The literal old two-node data are distinct actual roots of ordinary P_2. -/
theorem two_point_root_data :
    Function.Injective ThinPartVertexGaussTwoPoint.points ∧
    (∀ i,(ordinary 2).eval (ThinPartVertexGaussTwoPoint.points i)=0) := by
  have hs : 0<Real.sqrt (1/3:ℝ) := Real.sqrt_pos.mpr (by norm_num)
  constructor
  · intro i j he
    fin_cases i <;> fin_cases j
    · rfl
    · change Real.sqrt (1/3:ℝ)= -Real.sqrt (1/3:ℝ) at he
      linarith
    · change -Real.sqrt (1/3:ℝ)=Real.sqrt (1/3:ℝ) at he
      linarith
    · rfl
  · intro i
    rw [ThinPartVertexLegendreOrthogonality.ordinary_two_eval,ThinPartVertexGaussTwoPoint.points_square]
    norm_num

/-- Actual ordinary root and integral-weight data instantiate the rule package. -/
theorem two_point_rule :
    (∀ i,0<weight 2 ThinPartVertexGaussTwoPoint.points i) ∧
    (∑ i,weight 2 ThinPartVertexGaussTwoPoint.points i=2) ∧
    (∀ j<2,(∫ t in (-1:ℝ)..1,ThinPartVertexGaussModes.mode (2*j) t)=
      ThinPartVertexGaussModes.rule 2 ThinPartVertexGaussTwoPoint.points
        (weight 2 ThinPartVertexGaussTwoPoint.points) (ThinPartVertexGaussModes.mode (2*j))) := by
  have h := rule_of_roots 2 (by norm_num) ThinPartVertexGaussTwoPoint.points
    two_point_root_data.1 two_point_root_data.2 ThinPartVertexGaussTwoPoint.points_mem
  exact ⟨h.1,h.2.1,h.2.2.2.2⟩

/-- The constructed integral weights match the retained unit weights at n=2. -/
theorem two_point_weights (i : Fin 2) : weight 2 ThinPartVertexGaussTwoPoint.points i=1 := by
  have hs := two_point_rule.2.1
  have hx := exact_low 2 ThinPartVertexGaussTwoPoint.points two_point_root_data.1 X (by norm_num)
  norm_num [Fin.sum_univ_two,ThinPartVertexGaussTwoPoint.points] at hs hx
  have hn : (Real.sqrt (3:ℝ))⁻¹≠0 := inv_ne_zero (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<3)).ne'
  have he : (weight 2 ThinPartVertexGaussTwoPoint.points 0-weight 2 ThinPartVertexGaussTwoPoint.points 1)*
      (Real.sqrt (3:ℝ))⁻¹=0 := by nlinarith [hx]
  have heq := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hn)
  have h0 : weight 2 ThinPartVertexGaussTwoPoint.points (0:Fin 2)=1 := by linarith
  have h1 : weight 2 ThinPartVertexGaussTwoPoint.points (1:Fin 2)=1 := by linarith
  have hi : i=0 ∨ i=1 := by omega
  rcases hi with rfl | rfl
  · exact h0
  · exact h1

end Bolza.ThinPartVertexLegendreQuadrature
