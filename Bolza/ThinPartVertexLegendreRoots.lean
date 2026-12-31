/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartVertexLegendreQuadrature
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Data.Finset.Sort

/-! Actual interior roots from the Rodrigues seed and repeated Rolle.
No root list, root count or finite rule is supplied. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartVertexLegendreRoots
open Set Polynomial
open ThinPartVertexLegendreOrthogonality

/-- Distinct actual roots in the open seed interval. -/
def interiorRoots (p : ℝ[X]) : Finset ℝ :=
  p.roots.toFinset.filter (fun x => x ∈ Ioo (0:ℝ) 1)

/-- Endpoint zeros add one new interior derivative root by genuine Rolle. -/
theorem rolle_growth (p : ℝ[X]) (hp : p.derivative ≠ 0)
    (h0 : p.eval 0=0) (h1 : p.eval 1=0) :
    (interiorRoots p).card+1 ≤ (interiorRoots p.derivative).card := by
  classical
  have hp0 : p ≠ 0 := by intro h; simp [h] at hp
  let s := insert (0:ℝ) (insert 1 (interiorRoots p))
  have hs (x : ℝ) (hx : x ∈ s) : x ∈ Icc (0:ℝ) 1 ∧ p.eval x=0 := by
    simp only [s,Finset.mem_insert] at hx
    rcases hx with rfl | rfl | hx
    · exact ⟨by norm_num,h0⟩
    · exact ⟨by norm_num,h1⟩
    · have hx' := Finset.mem_filter.mp hx
      exact ⟨⟨hx'.2.1.le,hx'.2.2.le⟩,
        (Polynomial.mem_roots hp0).mp (Multiset.mem_toFinset.mp hx'.1)⟩
  have hcard : s.card ≤ (interiorRoots p.derivative).card+1 := by
    apply Finset.card_le_of_interleaved
    intro x hx y hy hxy hgap
    obtain ⟨z,hz,hd⟩ := exists_deriv_eq_zero hxy p.continuous.continuousOn
      ((hs x hx).2.trans (hs y hy).2.symm)
    refine ⟨z,?_,hz.1,hz.2⟩
    apply Finset.mem_filter.mpr
    refine ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr ?_),
      lt_of_le_of_lt (hs x hx).1.1 hz.1,lt_of_lt_of_le hz.2 (hs y hy).1.2⟩
    change p.derivative.eval z=0
    rw [←p.deriv]
    exact hd
  have hz : (0:ℝ) ∉ interiorRoots p := by simp [interiorRoots]
  have ho : (1:ℝ) ∉ interiorRoots p := by simp [interiorRoots]
  have hsize : s.card=(interiorRoots p).card+2 := by simp [s,hz,ho]
  omega

/-- No derivative through the Rodrigues order vanishes as a polynomial. -/
theorem seed_derivative_ne_zero (n k : ℕ) (hk : k≤n) :
    (derivative^[k]) (seed n) ≠ 0 := by
  intro hz
  have hn : (derivative^[n]) (seed n)=0 := by
    have he : n=(n-k)+k := (Nat.sub_add_cancel hk).symm
    calc
      (derivative^[n]) (seed n) = (derivative^[n-k]) ((derivative^[k]) (seed n)) := by
        conv_lhs => rw [he]
        rw [Function.iterate_add_apply]
        rw [Nat.sub_add_cancel hk]
      _ = 0 := by rw [hz]; simp
  rw [←shifted_rodrigues] at hn
  have he := congrArg (fun p : ℝ[X] => p.eval 0) hn
  simp only [Polynomial.eval_mul,Polynomial.eval_natCast,shifted_zero,
    mul_one,Polynomial.eval_zero] at he
  exact (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)) he

/-- Each Rolle step contributes one distinct root strictly between the endpoints. -/
theorem seed_derivative_root_count (n k : ℕ) (hk : k≤n) :
    k ≤ (interiorRoots ((derivative^[k]) (seed n))).card := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hi := ih (by omega)
    have hg := rolle_growth ((derivative^[k]) (seed n))
      (by simpa only [←Function.iterate_succ_apply'] using seed_derivative_ne_zero n (k+1) hk)
      (seed_boundary n k (by omega)).1 (seed_boundary n k (by omega)).2
    have he : ((derivative^[k]) (seed n)).derivative=(derivative^[k+1]) (seed n) :=
      (Function.iterate_succ_apply' _ _ _).symm
    rw [he] at hg
    omega

/-- A complete distinct actual ordinary root list exists for every degree,
including the empty degree-zero list. All nodes lie strictly inside[-1,1]. -/
theorem exists_root_list (n : ℕ) :
    ∃ x : Fin n → ℝ,Function.Injective x ∧
      (∀ i,(ordinary n).eval (x i)=0) ∧ (∀ i,x i∈Ioo (-1:ℝ) 1) := by
  classical
  obtain ⟨s,hsub,hcard⟩ := Finset.exists_subset_card_eq (seed_derivative_root_count n n le_rfl)
  let e : s ≃ Fin n := Finset.equivFinOfCardEq hcard
  let x : Fin n → ℝ := fun i => 1-2*(e.symm i).val
  refine ⟨x,?_,?_,?_⟩
  · intro i j hij
    have he : e.symm i=e.symm j := by
      apply Subtype.ext
      dsimp [x] at hij
      linarith
    exact e.symm.injective he
  · intro i
    have hi := Finset.mem_filter.mp (hsub (e.symm i).property)
    have hr := (Polynomial.mem_roots (seed_derivative_ne_zero n n le_rfl)).mp
      (Multiset.mem_toFinset.mp hi.1)
    change ((derivative^[n]) (seed n)).eval (e.symm i).val=0 at hr
    rw [←shifted_rodrigues] at hr
    simp only [Polynomial.eval_mul,Polynomial.eval_natCast] at hr
    have ht : (shifted n).eval (e.symm i).val=0 :=
      (mul_eq_zero.mp hr).resolve_left (by exact_mod_cast Nat.factorial_ne_zero n)
    rw [ordinary_eval]
    change (shifted n).eval ((1-(1-2*(e.symm i).val))/2)=0
    convert ht using 1
    congr 1
    ring
  · intro i
    have hi := (Finset.mem_filter.mp (hsub (e.symm i).property)).2
    dsimp [x]
    constructor <;> linarith [hi.1,hi.2]

/-- A mathematical node array; it is not a runtime floating-point record. -/
def nodes (n : ℕ) : Fin n → ℝ := Classical.choose (exists_root_list n)

theorem nodes_injective (n : ℕ) : Function.Injective (nodes n) :=
  (Classical.choose_spec (exists_root_list n)).1

theorem nodes_root (n : ℕ) (i : Fin n) : (ordinary n).eval (nodes n i)=0 :=
  (Classical.choose_spec (exists_root_list n)).2.1 i

theorem nodes_interior (n : ℕ) (i : Fin n) : nodes n i∈Ioo (-1:ℝ) 1 :=
  (Classical.choose_spec (exists_root_list n)).2.2 i

theorem nodes_mem (n : ℕ) (i : Fin n) : nodes n i∈Icc (-1:ℝ) 1 :=
  ⟨(nodes_interior n i).1.le,(nodes_interior n i).2.le⟩

/-- Positivity, mass, reflection and ordinary exactness now have no root-list premise. -/
theorem ordinary_rule (n : ℕ) (hn : 0<n) :
    (∀ i,0<ThinPartVertexLegendreQuadrature.weight n (nodes n) i) ∧
    (∑ i,ThinPartVertexLegendreQuadrature.weight n (nodes n) i=2) ∧
    (∀ i,nodes n (ThinPartVertexLegendreQuadrature.reflection n (nodes n)
      (nodes_injective n) (nodes_root n) i)= -nodes n i) ∧
    (∀ i,ThinPartVertexLegendreQuadrature.weight n (nodes n)
      (ThinPartVertexLegendreQuadrature.reflection n (nodes n) (nodes_injective n) (nodes_root n) i)=
      ThinPartVertexLegendreQuadrature.weight n (nodes n) i) ∧
    (∀ j<n,(∫ t in (-1:ℝ)..1,ThinPartVertexGaussModes.mode (2*j) t)=
      ThinPartVertexGaussModes.rule n (nodes n) (ThinPartVertexLegendreQuadrature.weight n (nodes n))
        (ThinPartVertexGaussModes.mode (2*j))) := by
  exact ThinPartVertexLegendreQuadrature.rule_of_roots n hn (nodes n) (nodes_injective n)
    (nodes_root n) (nodes_mem n)

end Bolza.ThinPartVertexLegendreRoots
