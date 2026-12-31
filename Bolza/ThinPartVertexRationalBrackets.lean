/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartVertexPolynomialBrackets

/-! Exact rational polynomial inputs transport to the actual real Legendre bracket bounds. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartVertexRationalBrackets
open Set Polynomial
open ThinPartVertexLegendreOrthogonality (ordinary)
open ThinPartVertexPolynomialBrackets (localBudget)

def ordinaryQ (n : ℕ) : ℚ[X] :=
  ((Polynomial.shiftedLegendre n).map (algebraMap ℤ ℚ)).comp (C (1/2)-C (1/2)*X)

/-- The rational polynomial is the SAME reverse-shifted Rodrigues polynomial after casting. -/
theorem ordinaryQ_map (n : ℕ) : (ordinaryQ n).map (algebraMap ℚ ℝ)=ordinary n := by
  have h : (algebraMap ℚ ℝ).comp (Int.castRingHom ℚ)=Int.castRingHom ℝ := by ext;simp
  simp [ordinaryQ,ThinPartVertexLegendreOrthogonality.ordinary,
    ThinPartVertexLegendreOrthogonality.shifted,Polynomial.map_comp,Polynomial.map_map,h]

def budgetQ (p : ℚ[X]) (c r : ℚ) : ℚ :=
  let q := p.comp (C c+X)
  ∑ k∈Finset.range (q.natDegree+1),|q.coeff k| *r^k

/-- Exact rational evaluation casts to actual real evaluation. -/
theorem eval_cast (p : ℚ[X]) (x : ℚ) :
    (p.map (algebraMap ℚ ℝ)).eval (x:ℝ)=(↑(p.eval x):ℝ) :=
  Polynomial.eval_map_apply (algebraMap ℚ ℝ) x

/-- Centered composition, degree, coefficient absolute values and all radius powers commute with casting. -/
theorem budget_cast (p : ℚ[X]) (c r : ℚ) :
    (budgetQ p c r:ℝ)=localBudget (p.map (algebraMap ℚ ℝ)) c r := by
  have hc : (p.map (algebraMap ℚ ℝ)).comp (C (c:ℝ)+X)=
      (p.comp (C c+X)).map (algebraMap ℚ ℝ) := by simp [Polynomial.map_comp]
  unfold localBudget budgetQ
  rw [hc]
  dsimp only
  rw [Polynomial.natDegree_map_eq_of_injective (show Function.Injective (algebraMap ℚ ℝ) from Rat.cast_injective)]
  push_cast
  simp only [Polynomial.coeff_map]
  rfl

/-- Finite RATIONAL inequalities derive the entire actual REAL derivative band. -/
theorem rational_derivative_band (p : ℚ[X]) (a b c r H V eps L U : ℚ)
    (hr : 0≤r) (ha : c-r≤a) (hb : b≤c+r)
    (hH : budgetQ p.derivative.derivative c r≤H)
    (hV : |p.derivative.eval c-V|≤eps)
    (hL : L≤|V|-(eps+H*r)) (hU : |V|+(eps+H*r)≤U) :
    ∀ t∈Icc (a:ℝ) (b:ℝ),
      (L:ℝ)≤|(p.map (algebraMap ℚ ℝ)).derivative.eval t| ∧
        |(p.map (algebraMap ℚ ℝ)).derivative.eval t|≤(U:ℝ) := by
  apply ThinPartVertexPolynomialBrackets.derivative_band _ a b c r H V eps L U
  · exact_mod_cast hr
  · exact_mod_cast ha
  · exact_mod_cast hb
  · rw [Polynomial.derivative_map,Polynomial.derivative_map,←budget_cast]
    exact_mod_cast hH
  · rw [Polynomial.derivative_map,eval_cast]
    exact_mod_cast hV
  · exact_mod_cast hL
  · exact_mod_cast hU

/-- The actual ordinary Legendre consumer requires only the exact finite rational inputs. -/
theorem ordinary_derivative_band (n : ℕ) (a b c r H V eps L U : ℚ)
    (hr : 0≤r) (ha : c-r≤a) (hb : b≤c+r)
    (hH : budgetQ (ordinaryQ n).derivative.derivative c r≤H)
    (hV : |(ordinaryQ n).derivative.eval c-V|≤eps)
    (hL : L≤|V|-(eps+H*r)) (hU : |V|+(eps+H*r)≤U) :
    ∀ t∈Icc (a:ℝ) (b:ℝ),(L:ℝ)≤|(ordinary n).derivative.eval t| ∧
      |(ordinary n).derivative.eval t|≤(U:ℝ) := by
  simpa only [ordinaryQ_map] using
    rational_derivative_band (ordinaryQ n) a b c r H V eps L U hr ha hb hH hV hL hU

/-- Literal ordinary P4 over the rationals, with the same normalization as the real polynomial. -/
theorem ordinaryQ_four : ordinaryQ 4=C (35/8)*X^4-C (15/4)*X^2+C (3/8) := by
  apply Polynomial.funext
  intro x
  norm_num [ordinaryQ,Polynomial.shiftedLegendre,Finset.sum_range_succ,Nat.choose,
    Polynomial.eval_comp]
  ring

/-- The nonconstant second derivative exercises the centered quadratic budget. -/
theorem four_second : (ordinaryQ 4).derivative.derivative=C (105/2)*X^2-C (15/2) := by
  rw [ordinaryQ_four]
  norm_num [Polynomial.derivative_mul,Polynomial.derivative_pow]
  apply Polynomial.funext
  intro x
  norm_num
  ring

theorem four_first : (ordinaryQ 4).derivative=C (35/2)*X^3-C (15/2)*X := by
  rw [ordinaryQ_four]
  norm_num [Polynomial.derivative_mul,Polynomial.derivative_pow]
  apply Polynomial.funext
  intro x
  norm_num
  ring

/-- Exact finite quadratic budget, including its nonzero linear and quadratic radius terms. -/
theorem four_budget (c r : ℚ) : budgetQ (ordinaryQ 4).derivative.derivative c r=
    |(105*c^2-15)/2|+|105*c| *r+(105/2)*r^2 := by
  let q := (ordinaryQ 4).derivative.derivative.comp (C c+X)
  have hq : q=C ((105*c^2-15)/2)+C (105*c)*X+C (105/2)*X^2 := by
    dsimp only [q]
    rw [four_second]
    apply Polynomial.funext
    intro x
    simp
    ring
  have hd : q.natDegree=2 := by rw [hq];compute_degree <;> norm_num
  change (∑ k∈Finset.range (q.natDegree+1),|q.coeff k| *r^k)=_
  rw [hd,hq]
  norm_num [Finset.sum_range_succ]

def fourA : Fin 4 → ℚ := ![-7/8,-23/64,21/64,27/32]
def fourB : Fin 4 → ℚ := ![-27/32,-21/64,23/64,7/8]
def fourC : Fin 4 → ℚ := ![-55/64,-11/32,11/32,55/64]

/-- Four actual strict sign changes and disjoint open brackets, checked by exact rational arithmetic. -/
theorem four_data :
    (∀ i,(fourA i:ℝ)<(fourB i:ℝ)) ∧
    (∀ i,(ordinary 4).eval (fourA i:ℝ)*(ordinary 4).eval (fourB i:ℝ)<0) ∧
    Pairwise (fun i j => Disjoint (Ioo (fourA i:ℝ) (fourB i:ℝ))
      (Ioo (fourA j:ℝ) (fourB j:ℝ))) := by
  refine ⟨?_,?_,?_⟩
  · intro i
    fin_cases i <;> norm_num [fourA,fourB]
  · intro i
    rw [←ordinaryQ_map 4,eval_cast,eval_cast]
    have hs : (ordinaryQ 4).eval (fourA i)*(ordinaryQ 4).eval (fourB i)<0 := by
      rw [ordinaryQ_four]
      fin_cases i <;> norm_num [fourA,fourB]
    exact_mod_cast hs
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro x hx hy
    fin_cases i <;> fin_cases j <;>
      norm_num [fourA,fourB,Set.mem_Ioo] at hx hy <;>
      first | exact (hij rfl).elim | linarith

/-- The polynomial input bounds are discharged by literal finite rational checks. -/
theorem four_finite (i : Fin 4) :
    fourC i-1/64≤fourA i ∧ fourB i≤fourC i+1/64 ∧
    budgetQ (ordinaryQ 4).derivative.derivative (fourC i) (1/64)≤33 ∧
    1≤|(ordinaryQ 4).derivative.eval (fourC i)|-33*(1/64) ∧
    |(ordinaryQ 4).derivative.eval (fourC i)|+33*(1/64)≤6 := by
  rw [four_budget,four_first]
  fin_cases i <;> norm_num [fourA,fourB,fourC]

/-- The ACTUAL real P4 has a uniform positive derivative band on all four closed rational brackets. -/
theorem four_band (i : Fin 4) :
    ∀ t∈Icc (fourA i:ℝ) (fourB i:ℝ),
      1≤|(ordinary 4).derivative.eval t| ∧ |(ordinary 4).derivative.eval t|≤6 := by
  have h := four_finite i
  simpa using ordinary_derivative_band 4 (fourA i) (fourB i) (fourC i) (1/64) 33
    ((ordinaryQ 4).derivative.eval (fourC i)) 0 1 6 (by norm_num) h.1 h.2.1 h.2.2.1
    (by norm_num) (by simpa using h.2.2.2.1) (by simpa using h.2.2.2.2)

/-- The SAME actual four-root rule gets derived derivative-weight enclosures, with no supplied band. -/
theorem four_weights (i : Fin 4) :
    ThinPartVertexLegendreWeights.derivativeWeight 4
      (ThinPartVertexLegendreBrackets.roots 4 (fun j => (fourA j:ℝ))
        (fun j => (fourB j:ℝ)) four_data.1 four_data.2.1 i)∈
      Icc (1/18:ℝ) (128/15:ℝ) := by
  have hm := ThinPartVertexLegendreBrackets.roots_mem 4
    (fun j => (fourA j:ℝ)) (fun j => (fourB j:ℝ)) four_data.1 four_data.2.1 i
  have h := ThinPartVertexLegendreBrackets.root_weight_interval 4
    (fourA i:ℝ) (fourB i:ℝ) (7/8) 1 6 _ (by norm_num) (by norm_num)
    (by fin_cases i <;> norm_num [fourA]) (by fin_cases i <;> norm_num [fourB])
    (four_band i) ⟨hm.1.le,hm.2.le⟩
  norm_num at h
  exact h

/-- A nonzero rational center approximation is transported through the actual P4 real band. -/
theorem four_nonzero_center :
    |(ordinaryQ 4).derivative.eval (55/64)-37/8|=(19093/524288:ℚ) ∧
    ∀ t∈Icc (27/32:ℝ) (7/8),4≤|(ordinary 4).derivative.eval t| ∧
      |(ordinary 4).derivative.eval t|≤6 := by
  refine ⟨?_,?_⟩
  · rw [four_first];norm_num
  · simpa using ordinary_derivative_band 4 (27/32) (7/8) (55/64) (1/64) 33
      (37/8) (1/16) 4 6 (by norm_num) (by norm_num) (by norm_num)
      (by rw [four_budget];norm_num) (by rw [four_first];norm_num)
      (by norm_num) (by norm_num)

end Bolza.ThinPartVertexRationalBrackets
