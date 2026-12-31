/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartVertexGaussTail

/-! Ordinary Gauss error for a supplied Chebyshev expansion: all sum/integral exchanges
and the shifted64/15 tail are derived. Analytic coefficient and Legendre laws remain inputs. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartVertexGaussSeries
open Set Real MeasureTheory
open ThinPartVertexGaussModes (mode rule)
open ThinPartVertexGaussTail (modeError factor)

def term (a : ℕ → ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  a (2*j)*mode (2*j) x+a (2*j+1)*mode (2*j+1) x

def pairBound (a : ℕ → ℝ) (j : ℕ) : ℝ := |a (2*j)|+|a (2*j+1)|

def series (a : ℕ → ℝ) (x : ℝ) : ℝ := ∑' j : ℕ,term a j x

theorem term_continuous (a : ℕ → ℝ) (j : ℕ) : Continuous (term a j) :=
  ((ThinPartVertexGaussModes.mode_continuous _).const_mul _).add
    ((ThinPartVertexGaussModes.mode_continuous _).const_mul _)

theorem term_bound (a : ℕ → ℝ) (j : ℕ) (x : ℝ) : ‖term a j x‖≤pairBound a j := by
  rw [Real.norm_eq_abs]
  exact (abs_add_le _ _).trans (add_le_add
    (by rw [abs_mul];exact (mul_le_mul_of_nonneg_left (ThinPartVertexGaussModes.mode_bound _ _) (abs_nonneg _)).trans_eq (mul_one _))
    (by rw [abs_mul];exact (mul_le_mul_of_nonneg_left (ThinPartVertexGaussModes.mode_bound _ _) (abs_nonneg _)).trans_eq (mul_one _)))

theorem term_summable (a : ℕ → ℝ) (h : Summable (pairBound a)) (x : ℝ) :
    Summable (fun j : ℕ => term a j x) := Summable.of_norm_bounded h (fun j => term_bound a j x)

theorem series_continuous (a : ℕ → ℝ) (h : Summable (pairBound a)) : Continuous (series a) :=
  continuous_tsum (term_continuous a) h (term_bound a)

theorem series_integrable (a : ℕ → ℝ) (h : Summable (pairBound a)) :
    IntervalIntegrable (series a) volume (-1) 1 := (series_continuous a h).intervalIntegrable _ _

theorem norm_integrals_summable (a : ℕ → ℝ) (h : Summable (pairBound a)) :
    Summable (fun j : ℕ => ∫ x in Ioc (-1:ℝ) 1,‖term a j x‖) := by
  apply Summable.of_nonneg_of_le (fun j => integral_nonneg (fun x => norm_nonneg _)) _ (h.mul_left 2)
  intro j
  rw [←intervalIntegral.integral_of_le (by norm_num : (-1:ℝ)≤1)]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a:=(-1:ℝ)) (b:=1)
    (f:=fun x : ℝ => ‖term a j x‖) (fun x hx => by simpa only [norm_norm] using term_bound a j x)
  norm_num at hb
  exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs,mul_comm] using hb)

/-- Actual integral convergence follows from the derived summable norm integrals. -/
theorem integral_hasSum (a : ℕ → ℝ) (h : Summable (pairBound a)) :
    HasSum (fun j : ℕ => ∫ x in (-1:ℝ)..1,term a j x) (∫ x in (-1:ℝ)..1,series a x) := by
  have hi : ∀ j,IntegrableOn (term a j) (Ioc (-1:ℝ) 1) volume := fun j =>
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1:ℝ)≤1)).mp
      ((term_continuous a j).intervalIntegrable _ _)
  have hh := MeasureTheory.hasSum_integral_of_summable_integral_norm hi (norm_integrals_summable a h)
  simpa only [←intervalIntegral.integral_of_le (by norm_num : (-1:ℝ)≤1),series] using hh

theorem rule_hasSum (N : ℕ) (x w : Fin N → ℝ) (a : ℕ → ℝ) (h : Summable (pairBound a)) :
    HasSum (fun j : ℕ => rule N x w (term a j)) (rule N x w (series a)) := by
  exact hasSum_sum (fun i hi => (term_summable a h (x i)).hasSum.mul_left (w i))

theorem integral_term (a : ℕ → ℝ) (j : ℕ) :
    (∫ x in (-1:ℝ)..1,term a j x)=
      a (2*j)*(∫ x in (-1:ℝ)..1,mode (2*j) x)+
      a (2*j+1)*(∫ x in (-1:ℝ)..1,mode (2*j+1) x) := by
  change (∫ x in (-1:ℝ)..1,a (2*j)*mode (2*j) x+a (2*j+1)*mode (2*j+1) x)=_
  rw [intervalIntegral.integral_add
    (((ThinPartVertexGaussModes.mode_continuous _).const_mul _).intervalIntegrable _ _)
    (((ThinPartVertexGaussModes.mode_continuous _).const_mul _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]

theorem rule_term (N : ℕ) (x w : Fin N → ℝ) (a : ℕ → ℝ) (j : ℕ) :
    rule N x w (term a j)=a (2*j)*rule N x w (mode (2*j))+
      a (2*j+1)*rule N x w (mode (2*j+1)) := by
  unfold rule term
  simp only [Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem error_hasSum (N : ℕ) (x w : Fin N → ℝ) (sigma : Equiv.Perm (Fin N))
    (hx : ∀ i,x (sigma i) = -x i) (hw : ∀ i,w (sigma i)=w i)
    (a : ℕ → ℝ) (h : Summable (pairBound a)) :
    HasSum (fun j : ℕ => a (2*j)*modeError N x w (2*j))
      ((∫ t in (-1:ℝ)..1,series a t)-rule N x w (series a)) := by
  have hh := (integral_hasSum a h).sub (rule_hasSum N x w a h)
  convert hh using 1
  funext j
  rw [integral_term,rule_term]
  have ho := ThinPartVertexGaussModes.odd_mode_error N x w sigma hx hw j
  unfold modeError
  linear_combination -(a (2*j+1))*ho

theorem coefficient_pairs_summable (rho M : ℝ) (hr : 1<rho) (hM : 0≤M) (a : ℕ → ℝ)
    (ha : ∀ k,|a k|≤2*M*(rho⁻¹)^k) : Summable (pairBound a) := by
  have hp : 0<rho⁻¹ := inv_pos.mpr (by linarith)
  have hlt : rho⁻¹<1 := (inv_lt_one₀ (by linarith)).2 hr
  have hsq : |(rho⁻¹)^2|<1 := by rw [abs_of_nonneg (sq_nonneg _)];nlinarith
  have hg := (hasSum_geometric_of_abs_lt_one hsq).summable.mul_left (4*M)
  apply Summable.of_nonneg_of_le (fun j => add_nonneg (abs_nonneg _) (abs_nonneg _)) _ hg
  intro j
  have h1 := ha (2*j)
  have h2 := ha (2*j+1)
  have hpow : (rho⁻¹)^(2*j+1)≤(rho⁻¹)^(2*j) := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg hp.le _) hlt.le
  rw [←pow_mul]
  nlinarith

/-- The ordinary shifted bound from explicit coefficient and exact-mode laws; no error law is supplied. -/
theorem gauss_series_bound (N n : ℕ) (x w : Fin N → ℝ) (hpos : ∀ i,0≤w i) (hs : ∑ i,w i=2)
    (sigma : Equiv.Perm (Fin N)) (hx : ∀ i,x (sigma i) = -x i) (hw : ∀ i,w (sigma i)=w i)
    (hn : 2≤n) (rho M : ℝ) (hr : 1<rho) (hM : 0≤M) (a : ℕ → ℝ)
    (ha : ∀ k,|a k|≤2*M*(rho⁻¹)^k)
    (hexact : ∀ j<n,(∫ t in (-1:ℝ)..1,mode (2*j) t)=rule N x w (mode (2*j))) :
    |(∫ t in (-1:ℝ)..1,series a t)-rule N x w (series a)|≤M*factor n rho := by
  have he := error_hasSum N x w sigma hx hw a (coefficient_pairs_summable rho M hr hM a ha)
  have hp : (∑ j∈Finset.range n,a (2*j)*modeError N x w (2*j))=0 := by
    apply Finset.sum_eq_zero
    intro j hj
    simp only [modeError,hexact j (Finset.mem_range.mp hj),sub_self,mul_zero]
  have ht := (hasSum_nat_add_iff' n).2 he
  rw [hp,sub_zero] at ht
  have hb := ThinPartVertexGaussTail.tail_bound N n x w hpos hs hn rho M hr hM a
    (fun j => ha (2*(n+j)))
  have heq : (∑' j : ℕ,a (2*(n+j))*modeError N x w (2*(n+j)))=
      (∫ t in (-1:ℝ)..1,series a t)-rule N x w (series a) := by
    simpa only [Nat.add_comm] using ht.tsum_eq
  rw [heq] at hb
  exact hb

/-- A supplied actual function is identified only on the closed interval and actual nodes. -/
theorem gauss_of_expansion (N n : ℕ) (x w : Fin N → ℝ) (hnodes : ∀ i,x i∈Icc (-1:ℝ) 1)
    (hpos : ∀ i,0≤w i) (hs : ∑ i,w i=2)
    (sigma : Equiv.Perm (Fin N)) (hx : ∀ i,x (sigma i) = -x i) (hw : ∀ i,w (sigma i)=w i)
    (hn : 2≤n) (rho M : ℝ) (hr : 1<rho) (hM : 0≤M) (a : ℕ → ℝ)
    (ha : ∀ k,|a k|≤2*M*(rho⁻¹)^k)
    (hexact : ∀ j<n,(∫ t in (-1:ℝ)..1,mode (2*j) t)=rule N x w (mode (2*j)))
    (f : ℝ → ℝ) (hexpand : ∀ t∈Icc (-1:ℝ) 1,f t=series a t) :
    |(∫ t in (-1:ℝ)..1,f t)-rule N x w f|≤
      (64/15:ℝ)*M*rho^(2-2*(n:ℤ))/(rho^2-1) := by
  have hi : (∫ t in (-1:ℝ)..1,f t)=(∫ t in (-1:ℝ)..1,series a t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    exact hexpand t ((uIcc_of_le (by norm_num : (-1:ℝ)≤1)) ▸ ht)
  have hq : rule N x w f=rule N x w (series a) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [hexpand (x i) (hnodes i)]
  rw [hi,hq]
  have hb := gauss_series_bound N n x w hpos hs sigma hx hw hn rho M hr hM a ha hexact
  rw [ThinPartVertexGaussTail.factor_shifted n rho hr] at hb
  convert hb using 1;ring

/-- Affine interval scaling retains the physical half-width factor. -/
theorem affine_gauss_of_expansion (N n : ℕ) (x w : Fin N → ℝ) (hnodes : ∀ i,x i∈Icc (-1:ℝ) 1)
    (hpos : ∀ i,0≤w i) (hs : ∑ i,w i=2)
    (sigma : Equiv.Perm (Fin N)) (hx : ∀ i,x (sigma i) = -x i) (hw : ∀ i,w (sigma i)=w i)
    (hn : 2≤n) (rho M : ℝ) (hr : 1<rho) (hM : 0≤M) (a : ℕ → ℝ)
    (ha : ∀ k,|a k|≤2*M*(rho⁻¹)^k)
    (hexact : ∀ j<n,(∫ t in (-1:ℝ)..1,mode (2*j) t)=rule N x w (mode (2*j)))
    (u v : ℝ) (huv : u<v) (f : ℝ → ℝ)
    (hexpand : ∀ t∈Icc (-1:ℝ) 1,f ((v-u)/2*t+(u+v)/2)=series a t) :
    |(∫ t in u..v,f t)-(v-u)/2*rule N x w (fun t => f ((v-u)/2*t+(u+v)/2))|≤
      (v-u)/2*((64/15:ℝ)*M*rho^(2-2*(n:ℤ))/(rho^2-1)) := by
  have hb := gauss_of_expansion N n x w hnodes hpos hs sigma hx hw hn rho M hr hM a ha hexact
    (fun t => f ((v-u)/2*t+(u+v)/2)) hexpand
  have hi := intervalIntegral.smul_integral_comp_mul_add (a:=(-1:ℝ)) (b:=1) f ((v-u)/2) ((u+v)/2)
  have ha' : (v-u)/2*(-1)+(u+v)/2=u := by ring
  have hb' : (v-u)/2*1+(u+v)/2=v := by ring
  simp only [ha',hb',smul_eq_mul] at hi
  rw [←hi,←mul_sub,abs_mul,abs_of_pos (by linarith : 0<(v-u)/2)]
  exact mul_le_mul_of_nonneg_left hb (by linarith)

end Bolza.ThinPartVertexGaussSeries
