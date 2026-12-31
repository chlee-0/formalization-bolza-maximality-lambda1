/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYLegendreWeightEnclosures

/-! Turn the individual ordered Legendre brackets into one permutation
of the exact rule. The quadrature value is invariant under this ordering. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYLegendreOrderedRule

open Set
open ThinPartVertexLegendreRoots (nodes)
open ThinPartVertexLegendreQuadrature (weight)
open ThinPartVertexGaussModes (rule)
open ThinPartVertexGaussTensor (affine quadrature tensorRule)

/-- Ordered disjoint brackets identify a permutation of all the exact
nodes. The weight bound stays attached to its node. -/
theorem exists_ordered_rule {n : ℕ} (a b wl wh : Fin n → ℝ)
    (hsep : ∀ i j : Fin n, i < j → b i ≤ a j)
    (h : ∀ i : Fin n, ∃ j : Fin n, nodes n j ∈ Ioo (a i) (b i) ∧
      weight n (nodes n) j ∈ Icc (wl i) (wh i)) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, nodes n (σ i) ∈ Ioo (a i) (b i) ∧
      weight n (nodes n) (σ i) ∈ Icc (wl i) (wh i) := by
  choose p hp using h
  have hlt {i j : Fin n} (hij : i < j) : nodes n (p i) < nodes n (p j) :=
    ((hp i).1.2.trans_le (hsep i j hij)).trans (hp j).1.1
  have hinj : Function.Injective p := by
    intro i j he
    by_contra hne
    rcases lt_or_gt_of_ne hne with hij | hji
    · exact (ne_of_lt (hlt hij)) (congrArg (nodes n) he)
    · exact (ne_of_lt (hlt hji)) (congrArg (nodes n) he.symm)
  exact ⟨Equiv.ofBijective p ⟨hinj, Finite.surjective_of_injective hinj⟩, hp⟩

private theorem quadrature_perm {n : ℕ} (u v : ℝ) (x w : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) (f : ℝ → ℝ) :
    quadrature u v n (fun i => x (σ i)) (fun i => w (σ i)) f =
      quadrature u v n x w f := by
  unfold quadrature rule
  rw [Equiv.sum_comp σ (fun i => w i * f (affine u v (x i)))]

/-- Independently ordering both exact rules preserves the tensor sum. -/
theorem tensorRule_perm (f : ℝ × ℝ → ℝ) (u v c d : ℝ) {n m : ℕ}
    (x w : Fin n → ℝ) (y z : Fin m → ℝ)
    (σ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m)) :
    tensorRule f u v c d n m (fun i => x (σ i)) (fun i => w (σ i))
      (fun j => y (τ j)) (fun j => z (τ j)) = tensorRule f u v c d n m x w y z := by
  unfold tensorRule
  rw [quadrature_perm u v x w σ]
  congr 1
  funext s
  exact quadrature_perm c d y z τ (fun t => f (s, t))

end Bolza.KYBall.KYLegendreOrderedRule

#print axioms Bolza.KYBall.KYLegendreOrderedRule.exists_ordered_rule
#print axioms Bolza.KYBall.KYLegendreOrderedRule.tensorRule_perm
