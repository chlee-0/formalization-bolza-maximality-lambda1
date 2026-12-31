/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.List.Forall2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Real meaning of the trial node model. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Model
open scoped BigOperators

/-- Bounds on the magnitudes of the homogeneous layers before or after truncation. -/
def Bd (n : List Nat) (l : List ℝ) : Prop :=
  List.Forall₂ (fun (m : ℕ) (x : ℝ) => |x| ≤ m) n l
theorem Bd.sum {n l} (h : Bd n l) : |l.sum| ≤ (n.sum : ℕ) := by
  induction h with
  | nil => simp
  | cons a _ ih =>
    rw [List.sum_cons, List.sum_cons, Nat.cast_add]
    exact (abs_add_le _ _).trans (add_le_add a ih)

theorem Bd.take {n l} (h : Bd n l) (d : ℕ) : |l.sum - (l.take d).sum| ≤ ((n.drop d).sum : ℕ) := by
  induction h generalizing d with
  | nil => simp
  | cons a t ih => cases d with
    | zero => simpa using (Bd.sum (.cons a t))
    | succ d => simpa using ih d

/-- Values of `C⁺₁₁, C⁺₁₂, C⁺₂₂, J⁻` and the error `e` of the density at one node. -/
structure Nm where
  (a b d j e : ℝ)
/-- **The nodewise statement.** `c = (C₁₁, C₁₂, C₂₂, J)`: the cofactor matrix is below `C⁺`, and `0 ≤ J - J⁻ ≤ 2 e`. -/
structure Nm.ok (m : Nm) (c : ℝ × ℝ × ℝ × ℝ) : Prop where
  form : ∀ p q : ℝ, c.1 * p ^ 2 + 2 * c.2.1 * (p * q) + c.2.2.1 * q ^ 2 ≤ m.a * p ^ 2 + 2 * m.b * (p * q) + m.d * q ^ 2
  lo : 0 ≤ c.2.2.2 - m.j
  hi : c.2.2.2 - m.j ≤ 2 * m.e
  e0 : 0 ≤ m.e
theorem maj_ok {c₁ c₂ c₃ j a b d g e₁ e₂ e₃ e₄ : ℝ} (h1 : |c₁ - a| ≤ e₁) (h2 : |c₂ - b| ≤ e₂) (h3 : |c₃ - d| ≤ e₃) (h4 : |j - g| ≤ e₄) :
    Nm.ok ⟨a + (e₁ + e₂), b, d + (e₃ + e₂), g + -e₄, e₄⟩ (c₁, c₂, c₃, j) := by
  refine ⟨fun p q => ?_, ?_, ?_, (abs_nonneg _).trans h4⟩ <;> dsimp only
  · have a1 := mul_le_mul_of_nonneg_right (abs_le.1 h1).2 (sq_nonneg p)
    have a3 := mul_le_mul_of_nonneg_right (abs_le.1 h3).2 (sq_nonneg q)
    have a2 : 2 * (c₂ - b) * (p * q) ≤ e₂ * (p ^ 2 + q ^ 2) := by
      have e0 := (abs_nonneg _).trans h2
      have := abs_le.1 h2
      nlinarith [mul_nonneg (by linarith : 0 ≤ e₂ - (c₂ - b)) (sq_nonneg (p + q)), mul_nonneg (by linarith : 0 ≤ e₂ + (c₂ - b)) (sq_nonneg (p - q))]
    linarith
  · linarith [(abs_le.1 h4).1]
  · linarith [(abs_le.1 h4).2]

/-- a node: weight and functions -/
structure Nf where
  W : ℝ
  f : ℕ → ℝ
  x : ℕ → ℝ
  y : ℕ → ℝ

/-- the contribution of a node to the entry `(i, j)` -/
noncomputable def Nf.δ (v : Nf) (m : Nm) (i j : ℕ) : ℝ := v.W * (v.x i * v.x j * m.a + (v.x i * v.y j + v.y i * v.x j) * m.b + v.y i * v.y j * m.d - 383818 / 100000 * (v.f i * v.f j) * m.j)

/-- a node with its real values: cofactors and density, functions, node model -/
abbrev Qn := ((ℝ × ℝ × ℝ × ℝ) × Nf) × Nm
noncomputable def tΦ (l : List Qn) (i k : ℕ) : ℝ := (l.map fun q => q.1.2.δ q.2 i k).sum
noncomputable def tφ (l : List Qn) (k : ℕ) : ℝ := (l.map fun q => q.1.2.W * q.1.2.f k * q.2.j).sum
noncomputable def tU (l : List Qn) : ℝ := (l.map fun q => q.1.2.W * q.2.e).sum

/-- the quadratic polynomial of a list of ten integers -/
def qv (y : Fin 3 → ℝ) : List ℤ → ℝ
  | [a, b0, b1, b2, c00, c01, c02, c11, c12, c22] => a + b0 * y 0 + b1 * y 1 + b2 * y 2 + c00 * (y 0 * y 0) + c01 * (y 0 * y 1) + c02 * (y 0 * y 2) + c11 * (y 1 * y 1) + c12 * (y 1 * y 2) + c22 * (y 2 * y 2)
  | _ => 0

/-- entry of a lower triangle, symmetric in `i` and `j`; the indices start at `o` -/
def lk {α : Type} (d : α) (o : Nat) (t : List (List α)) (i j : Nat) : α := (t.getD (max i j - o) []).getD (min i j - o) d
theorem lk_symm {α : Type} (d : α) (o : ℕ) (t : List (List α)) (i j : ℕ) : lk d o t i j = lk d o t j i := by rw [lk, lk, max_comm, min_comm]

/-- value of the combination `∑ y_i f_(o+i)` -/
noncomputable def lc (o : ℕ) {n : ℕ} (y : Fin n → ℝ) (f : ℕ → ℝ) : ℝ := ∑ i, y i * f (o + i)
/-- one node of the trial deficit: weight times `(∂f)ᵀ C ∂f - Λ J (f - c)²` for the function `f = ∑ y_i f_(o+i)` -/
noncomputable def form (o : ℕ) {n : ℕ} (y : Fin n → ℝ) (c : ℝ) (q : (ℝ × ℝ × ℝ × ℝ) × Nf) : ℝ :=
  q.2.W * (q.1.1 * lc o y q.2.x ^ 2 + 2 * q.1.2.1 * (lc o y q.2.x * lc o y q.2.y) + q.1.2.2.1 * lc o y q.2.y ^ 2 - 383818 / 100000 * q.1.2.2.2 * (lc o y q.2.f - c) ^ 2)

/-- The cubic and quartic layers go into the absolute remainder when cutting to degree two. -/
theorem cut_error {ns : List ℕ} {ls : List ℝ} {r : ℕ} {f : ℝ}
    (hLayers : Bd ns ls) (hResidual : |2 ^ 40 * f - ls.sum| ≤ (r : ℝ)) :
    |f - (ls.take 3).sum / 2 ^ 40| ≤ (((ns.drop 3).sum + r : ℕ) : ℝ) / 2 ^ 40 := by
  have hTail := hLayers.take 3
  rw [show f - (ls.take 3).sum / 2 ^ 40 =
    ((2 ^ 40 * f - ls.sum) + (ls.sum - (ls.take 3).sum)) / 2 ^ 40 by ring,
    abs_div, abs_of_pos (show (0 : ℝ) < 2 ^ 40 by positivity), Nat.cast_add]
  have h := (abs_add_le (2 ^ 40 * f - ls.sum) (ls.sum - (ls.take 3).sum)).trans
    (add_le_add hResidual hTail)
  rw [add_comm (r : ℝ)] at h
  exact div_le_div_of_nonneg_right h (by positivity)

end Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Model
