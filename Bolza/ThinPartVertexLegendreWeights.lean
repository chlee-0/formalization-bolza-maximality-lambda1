/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartVertexLegendreRoots

/-! Actual derivative weights from literal integrated Lagrange weights.
Polynomial exactness and genuine integration by parts replace any supplied weight law. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartVertexLegendreWeights
open Set Polynomial
open ThinPartVertexLegendreOrthogonality
open ThinPartVertexLegendreQuadrature (basis weight)

/-- Degree, leading coefficient and actual node evaluations determine the polynomial. -/
theorem nodal_factor (n : ℕ) (x : Fin n → ℝ) (hx : Function.Injective x)
    (hroot : ∀ i,(ordinary n).eval (x i)=0) :
    ordinary n=C (ordinary n).leadingCoeff*Lagrange.nodal Finset.univ x := by
  have hp : ordinary n≠0 := by
    intro h
    have he := ordinary_one n
    rw [h,Polynomial.eval_zero] at he
    norm_num at he
  have hlc : (ordinary n).leadingCoeff≠0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  apply Polynomial.eq_of_degree_le_of_eval_index_eq (s:=Finset.univ) hx.injOn
  · simp only [Polynomial.degree_eq_natDegree hp,ordinary_degree,Finset.card_univ,Fintype.card_fin]
    exact le_rfl
  · simp [hlc,Polynomial.degree_eq_natDegree hp,ordinary_degree]
  · simp [Polynomial.leadingCoeff_mul,Lagrange.nodal_monic.leadingCoeff]
  · intro i hi
    rw [hroot,Polynomial.eval_mul,Polynomial.eval_C,Lagrange.eval_nodal_at_node hi,mul_zero]

/-- The derivative at an actual node is its leading coefficient times the
nonvanishing product of all OTHER node differences. -/
theorem derivative_at_node (n : ℕ) (x : Fin n → ℝ) (hx : Function.Injective x)
    (hroot : ∀ i,(ordinary n).eval (x i)=0) (i : Fin n) :
    (ordinary n).derivative.eval (x i)=
      (ordinary n).leadingCoeff*(Lagrange.nodal (Finset.univ.erase i) x).eval (x i) := by
  have h := congrArg (fun p : ℝ[X] => p.derivative.eval (x i)) (nodal_factor n x hx hroot)
  simpa only [Polynomial.derivative_C_mul,Polynomial.eval_mul,Polynomial.eval_C,
    Lagrange.eval_nodal_derivative_eval_node_eq (Finset.mem_univ i)] using h

theorem derivative_ne_zero (n : ℕ) (x : Fin n → ℝ) (hx : Function.Injective x)
    (hroot : ∀ i,(ordinary n).eval (x i)=0) (i : Fin n) :
    (ordinary n).derivative.eval (x i)≠0 := by
  rw [derivative_at_node n x hx hroot i]
  apply mul_ne_zero
  · apply Polynomial.leadingCoeff_ne_zero.mpr
    intro h
    have he := ordinary_one n
    rw [h,Polynomial.eval_zero] at he
    norm_num at he
  · apply Lagrange.eval_nodal_not_at_node
    intro j hj
    exact fun he => (Finset.mem_erase.mp hj).1 (hx he).symm

/-- Literal Lagrange evaluation is the actual polynomial divided by the simple
root factor. The identity is valid at every real argument, including the root. -/
theorem basis_root_identity (n : ℕ) (x : Fin n → ℝ) (hx : Function.Injective x)
    (hroot : ∀ i,(ordinary n).eval (x i)=0) (i : Fin n) (t : ℝ) :
    (ordinary n).eval t=(ordinary n).derivative.eval (x i)*(t-x i)*(basis n x i).eval t := by
  classical
  have hq : (Lagrange.nodal (Finset.univ.erase i) x).eval (x i)≠0 := by
    apply Lagrange.eval_nodal_not_at_node
    intro j hj
    exact fun he => (Finset.mem_erase.mp hj).1 (hx he).symm
  have hp := congrArg (fun p : ℝ[X] => p.eval t) (nodal_factor n x hx hroot)
  rw [Polynomial.eval_mul,Polynomial.eval_C,
    Lagrange.nodal_eq_mul_nodal_erase (Finset.mem_univ i)] at hp
  simp only [Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C] at hp
  rw [derivative_at_node n x hx hroot i]
  rw [basis,Lagrange.basis_eq_prod_sub_inv_mul_nodal_div (Finset.mem_univ i),
    ←Lagrange.nodal_erase_eq_nodal_div (Finset.mem_univ i),
    Lagrange.nodalWeight_eq_eval_nodal_erase_inv]
  simp only [Polynomial.eval_mul,Polynomial.eval_C]
  rw [hp]
  field_simp

/-- Orthogonality and actual ordinary exactness identify the integral of P'_n*l_i. -/
theorem weight_derivative_boundary (n : ℕ) (hn : 0<n) (x : Fin n → ℝ)
    (hx : Function.Injective x) (hroot : ∀ i,(ordinary n).eval (x i)=0) (i : Fin n) :
    weight n x i*(ordinary n).derivative.eval (x i)=
      (basis n x i).eval 1-(-1:ℝ)^n*(basis n x i).eval (-1) := by
  have hd : ((ordinary n).derivative*basis n x i).natDegree<2*n := by
    apply (Polynomial.natDegree_mul_le).trans_lt
    rw [Polynomial.natDegree_derivative,ordinary_degree,
      ThinPartVertexLegendreQuadrature.basis_degree n x hx i]
    omega
  have he := ThinPartVertexLegendreQuadrature.exact_double n hn x hx hroot
    ((ordinary n).derivative*basis n x i) hd
  have hs : (∫ t in (-1:ℝ)..1,(ordinary n).derivative.eval t*(basis n x i).eval t)=
      weight n x i*(ordinary n).derivative.eval (x i) := by
    simpa only [Polynomial.eval_mul,ThinPartVertexLegendreQuadrature.basis_delta n x hx,
      mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true] using he
  have hdeg : (basis n x i).derivative.natDegree<n := by
    have h := Polynomial.natDegree_derivative_le (basis n x i)
    rw [ThinPartVertexLegendreQuadrature.basis_degree n x hx i] at h
    omega
  have ho := ordinary_orthogonal n (basis n x i).derivative hdeg
  have hb := polynomial_ibp (ordinary n) (basis n x i) (-1) 1
  rw [ho,ordinary_one,ordinary_neg_one,one_mul,hs] at hb
  linarith

/-- A cross-multiplied weight identity, derived without division or an assumed
weight formula. Its nonzero right side also proves the full denominator nonzero. -/
theorem weight_derivative_product (n : ℕ) (hn : 0<n) (x : Fin n → ℝ)
    (hx : Function.Injective x) (hroot : ∀ i,(ordinary n).eval (x i)=0) (i : Fin n) :
    weight n x i*((1-(x i)^2)*((ordinary n).derivative.eval (x i))^2)=2 := by
  have hb := weight_derivative_boundary n hn x hx hroot i
  have hp := (basis_root_identity n x hx hroot i 1).symm
  rw [ordinary_one] at hp
  have hm := (basis_root_identity n x hx hroot i (-1)).symm
  rw [ordinary_neg_one] at hm
  have he : ((-1:ℝ)^n)^2=1 := by
    calc
      _ = ((-1:ℝ)^2)^n := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
      _ = 1 := by norm_num
  linear_combination ((1-(x i)^2)*(ordinary n).derivative.eval (x i))*hb+
    (1+x i)*hp+((-1:ℝ)^n*(1-x i))*hm+(1-x i)*he

/-- The standard ordinary Legendre derivative formula equals the actual integral
weight. No finite-rule weight law or runtime correctness premise is supplied. -/
theorem weight_derivative_formula (n : ℕ) (hn : 0<n) (x : Fin n → ℝ)
    (hx : Function.Injective x) (hroot : ∀ i,(ordinary n).eval (x i)=0) (i : Fin n) :
    weight n x i=2/((1-(x i)^2)*((ordinary n).derivative.eval (x i))^2) := by
  have h := weight_derivative_product n hn x hx hroot i
  have hd : (1-(x i)^2)*((ordinary n).derivative.eval (x i))^2≠0 := by
    intro hz
    rw [hz,mul_zero] at h
    norm_num at h
  exact (eq_div_iff hd).mpr h

/-- Every actual real root lies strictly inside the interval, independently of
which order a runtime might use for its eventual node list. -/
theorem root_interior (n : ℕ) (r : ℝ) (hr : (ordinary n).eval r=0) :
    r∈Ioo (-1:ℝ) 1 := by
  obtain ⟨i,hi⟩ := ThinPartVertexLegendreQuadrature.root_exhaustive n
    (ThinPartVertexLegendreRoots.nodes n) (ThinPartVertexLegendreRoots.nodes_injective n)
    (ThinPartVertexLegendreRoots.nodes_root n) r hr
  rw [←hi]
  exact ThinPartVertexLegendreRoots.nodes_interior n i

theorem root_derivative_ne_zero (n : ℕ) (r : ℝ) (hr : (ordinary n).eval r=0) :
    (ordinary n).derivative.eval r≠0 := by
  obtain ⟨i,hi⟩ := ThinPartVertexLegendreQuadrature.root_exhaustive n
    (ThinPartVertexLegendreRoots.nodes n) (ThinPartVertexLegendreRoots.nodes_injective n)
    (ThinPartVertexLegendreRoots.nodes_root n) r hr
  rw [←hi]
  exact derivative_ne_zero n _ (ThinPartVertexLegendreRoots.nodes_injective n)
    (ThinPartVertexLegendreRoots.nodes_root n) i

/-- Both factors in the literal derivative-weight denominator are strictly positive. -/
theorem root_denominator_positive (n : ℕ) (r : ℝ) (hr : (ordinary n).eval r=0) :
    0<(1-r^2)*((ordinary n).derivative.eval r)^2 := by
  have hi := root_interior n r hr
  have hp := mul_pos (sub_pos.mpr hi.2) (show 0<1+r by linarith [hi.1])
  have h1 : 0<1-r^2 := by nlinarith
  exact mul_pos h1 (sq_pos_of_ne_zero (root_derivative_ne_zero n r hr))

/-- A literal scalar mathematical expression, not a supplied runtime weight law. -/
def derivativeWeight (n : ℕ) (r : ℝ) : ℝ :=
  2/((1-r^2)*((ordinary n).derivative.eval r)^2)

theorem integral_weight_eq (n : ℕ) (hn : 0<n) (x : Fin n → ℝ)
    (hx : Function.Injective x) (hroot : ∀ i,(ordinary n).eval (x i)=0) (i : Fin n) :
    weight n x i=derivativeWeight n (x i) :=
  weight_derivative_formula n hn x hx hroot i

theorem derivativeWeight_positive (n : ℕ) (r : ℝ) (hr : (ordinary n).eval r=0) :
    0<derivativeWeight n r :=
  div_pos (by norm_num) (root_denominator_positive n r hr)

/-- Ordinary exactness for derivative weights follows from the actual integral
construction. No positivity, exactness or runtime law is assumed. -/
theorem derivative_exactness (n : ℕ) (hn : 0<n) (x : Fin n → ℝ)
    (hx : Function.Injective x) (hroot : ∀ i,(ordinary n).eval (x i)=0)
    (p : ℝ[X]) (hp : p.natDegree<2*n) :
    (∫ t in (-1:ℝ)..1,p.eval t)=∑ i,derivativeWeight n (x i)*p.eval (x i) := by
  simpa only [integral_weight_eq n hn x hx hroot] using
    ThinPartVertexLegendreQuadrature.exact_double n hn x hx hroot p hp

/-- The actual two-node example has nonzero derivative weights equal to1. -/
theorem two_point_weights (i : Fin 2) : derivativeWeight 2 (ThinPartVertexGaussTwoPoint.points i)=1 := by
  rw [←integral_weight_eq 2 (by norm_num) ThinPartVertexGaussTwoPoint.points
    ThinPartVertexLegendreQuadrature.two_point_root_data.1
    ThinPartVertexLegendreQuadrature.two_point_root_data.2]
  exact ThinPartVertexLegendreQuadrature.two_point_weights i

end Bolza.ThinPartVertexLegendreWeights
