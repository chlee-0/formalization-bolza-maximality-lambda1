/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum

/-! Rational endpoint rules for the closed boxes of the S33 coordinate check. -/

@[expose] public section
set_option autoImplicit false

namespace Bolza.S33PsiIntervalArithmetic

/-- An interval has rational endpoints and is interpreted in the reals. -/
structure Interval where
  lo : ℚ
  hi : ℚ

namespace Interval

def Contains (a : Interval) (x : ℝ) : Prop :=
  (a.lo : ℝ) ≤ x ∧ x ≤ (a.hi : ℝ)

def add (a b : Interval) : Interval :=
  ⟨a.lo + b.lo, a.hi + b.hi⟩

def neg (a : Interval) : Interval :=
  ⟨-a.hi, -a.lo⟩

def mul (a b : Interval) : Interval :=
  ⟨min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi)),
    max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi))⟩

def square (a : Interval) : Interval :=
  if 0 ≤ a.lo then ⟨a.lo ^ 2, a.hi ^ 2⟩
  else if a.hi ≤ 0 then ⟨a.hi ^ 2, a.lo ^ 2⟩
  else ⟨0, max (a.lo ^ 2) (a.hi ^ 2)⟩

/-- The containment theorem for the reciprocal requires a positive lower endpoint. -/
def reciprocal (a : Interval) : Interval :=
  ⟨1 / a.hi, 1 / a.lo⟩

def midpoint (a : Interval) : ℚ :=
  (a.lo + a.hi) / 2

def leftHalf (a : Interval) : Interval :=
  ⟨a.lo, a.midpoint⟩

def rightHalf (a : Interval) : Interval :=
  ⟨a.midpoint, a.hi⟩

/-- Outward endpoint rounding preserves containment. -/
theorem contains_weaken {a b : Interval} {x : ℝ} (hx : a.Contains x)
    (hlo : b.lo ≤ a.lo) (hhi : a.hi ≤ b.hi) : b.Contains x :=
  ⟨((Rat.cast_le (K := ℝ)).2 hlo).trans hx.1, hx.2.trans ((Rat.cast_le (K := ℝ)).2 hhi)⟩

theorem contains_add {a b : Interval} {x y : ℝ} (hx : a.Contains x) (hy : b.Contains y) :
    (a.add b).Contains (x + y) := by
  simpa only [Contains, add, Rat.cast_add] using
    And.intro (add_le_add hx.1 hy.1) (add_le_add hx.2 hy.2)

theorem contains_neg {a : Interval} {x : ℝ} (hx : a.Contains x) :
    a.neg.Contains (-x) := by
  simpa only [Contains, neg, Rat.cast_neg] using And.intro (neg_le_neg hx.2) (neg_le_neg hx.1)

private theorem scale_between {l u x k lo hi : ℝ} (hx : l ≤ x ∧ x ≤ u)
    (hl : lo ≤ k * l ∧ k * l ≤ hi) (hu : lo ≤ k * u ∧ k * u ≤ hi) :
    lo ≤ k * x ∧ k * x ≤ hi := by
  rcases le_total 0 k with hk | hk
  · exact ⟨hl.1.trans (mul_le_mul_of_nonneg_left hx.1 hk),
      (mul_le_mul_of_nonneg_left hx.2 hk).trans hu.2⟩
  · exact ⟨hu.1.trans (mul_le_mul_of_nonpos_left hx.2 hk),
      (mul_le_mul_of_nonpos_left hx.1 hk).trans hl.2⟩

/-- The four corner products bound the product throughout the rectangle. -/
theorem contains_mul {a b : Interval} {x y : ℝ} (hx : a.Contains x) (hy : b.Contains y) :
    (a.mul b).Contains (x * y) := by
  let c := a.mul b
  have cast_mem {v w : ℚ} (h : c.lo ≤ v * w ∧ v * w ≤ c.hi) :
      c.Contains ((v : ℝ) * (w : ℝ)) := by
    have h₁ := (Rat.cast_le (K := ℝ)).2 h.1
    have h₂ := (Rat.cast_le (K := ℝ)).2 h.2
    simpa only [Contains, Rat.cast_mul] using And.intro h₁ h₂
  have hll : c.Contains ((a.lo : ℝ) * (b.lo : ℝ)) :=
    cast_mem ⟨(min_le_left _ _).trans (min_le_left _ _),
      (le_max_left _ _).trans (le_max_left _ _)⟩
  have hlu : c.Contains ((a.lo : ℝ) * (b.hi : ℝ)) :=
    cast_mem ⟨(min_le_left _ _).trans (min_le_right _ _),
      (le_max_right _ _).trans (le_max_left _ _)⟩
  have hul : c.Contains ((a.hi : ℝ) * (b.lo : ℝ)) :=
    cast_mem ⟨(min_le_right _ _).trans (min_le_left _ _),
      (le_max_left _ _).trans (le_max_right _ _)⟩
  have huu : c.Contains ((a.hi : ℝ) * (b.hi : ℝ)) :=
    cast_mem ⟨(min_le_right _ _).trans (min_le_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  have hl : c.Contains ((a.lo : ℝ) * y) := scale_between hy hll hlu
  have hu : c.Contains ((a.hi : ℝ) * y) := scale_between hy hul huu
  have h : c.Contains (y * x) := scale_between hx
    (by simpa only [Contains, mul_comm] using hl) (by simpa only [Contains, mul_comm] using hu)
  simpa only [mul_comm] using h

/-- Squaring uses the exact zero lower endpoint when the input spans zero. -/
theorem contains_square {a : Interval} {x : ℝ} (hx : a.Contains x) :
    a.square.Contains (x ^ 2) := by
  by_cases hlo : 0 ≤ a.lo
  · have h : (0 : ℝ) ≤ (a.lo : ℝ) := by exact_mod_cast hlo
    simpa only [Contains, square, if_pos hlo, Rat.cast_pow] using
      And.intro (pow_le_pow_left₀ h hx.1 2) (pow_le_pow_left₀ (h.trans hx.1) hx.2 2)
  · by_cases hhi : a.hi ≤ 0
    · have h : (a.hi : ℝ) ≤ 0 := by exact_mod_cast hhi
      have h₁ := pow_le_pow_left₀ (neg_nonneg.mpr h) (neg_le_neg hx.2) 2
      have h₂ := pow_le_pow_left₀ (neg_nonneg.mpr (hx.2.trans h)) (neg_le_neg hx.1) 2
      simpa only [Contains, square, if_neg hlo, if_pos hhi, Rat.cast_pow, neg_sq] using
        And.intro h₁ h₂
    · simp only [Contains, square, if_neg hlo, if_neg hhi, Rat.cast_zero]
      refine ⟨sq_nonneg _, ?_⟩
      have hl := (Rat.cast_le (K := ℝ)).2 (le_max_left (a.lo ^ 2) (a.hi ^ 2))
      have hu := (Rat.cast_le (K := ℝ)).2 (le_max_right (a.lo ^ 2) (a.hi ^ 2))
      rw [Rat.cast_pow] at hl hu
      rcases le_total 0 x with hx0 | hx0
      · exact (pow_le_pow_left₀ hx0 hx.2 2).trans hu
      · have h := pow_le_pow_left₀ (neg_nonneg.mpr hx0) (neg_le_neg hx.1) 2
        rw [neg_sq, neg_sq] at h
        exact h.trans hl

theorem contains_reciprocal {a : Interval} {x : ℝ} (hx : a.Contains x) (hlo : 0 < a.lo) :
    a.reciprocal.Contains (1 / x) := by
  have h : (0 : ℝ) < (a.lo : ℝ) := by exact_mod_cast hlo
  simpa only [Contains, reciprocal, Rat.cast_div, Rat.cast_one] using
    And.intro (one_div_le_one_div_of_le (h.trans_le hx.1) hx.2) (one_div_le_one_div_of_le h hx.1)

/-- Integer square roots can supply the rational endpoints through these exact square checks. -/
theorem contains_sqrt {a b : Interval} {x : ℝ} (hx : a.Contains x)
    (ha : 0 ≤ a.lo) (hb₁ : 0 ≤ b.lo) (hb₂ : 0 ≤ b.hi)
    (hlo : b.lo ^ 2 ≤ a.lo) (hhi : a.hi ≤ b.hi ^ 2) :
    b.Contains (Real.sqrt x) := by
  have ha' : (0 : ℝ) ≤ (a.lo : ℝ) := by exact_mod_cast ha
  have hb₁' : (0 : ℝ) ≤ (b.lo : ℝ) := by exact_mod_cast hb₁
  have hb₂' : (0 : ℝ) ≤ (b.hi : ℝ) := by exact_mod_cast hb₂
  have hx0 := ha'.trans hx.1
  have hl : (b.lo : ℝ) ^ 2 ≤ (a.lo : ℝ) := by exact_mod_cast hlo
  have hu : (a.hi : ℝ) ≤ (b.hi : ℝ) ^ 2 := by exact_mod_cast hhi
  constructor
  · apply (sq_le_sq₀ hb₁' (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hx0]
    exact hl.trans hx.1
  · apply (sq_le_sq₀ (Real.sqrt_nonneg _) hb₂').mp
    rw [Real.sq_sqrt hx0]
    exact hx.2.trans hu

/-- The two halves cover the closed parent, including the shared midpoint. -/
theorem contains_bisect {a : Interval} {x : ℝ} (hx : a.Contains x) :
    a.leftHalf.Contains x ∨ a.rightHalf.Contains x := by
  rcases le_total x (a.midpoint : ℝ) with h | h
  · exact Or.inl ⟨hx.1, h⟩
  · exact Or.inr ⟨h, hx.2⟩

end Interval

abbrev Box := Fin 3 → Interval

namespace Box

def Contains (b : Box) (p : Fin 3 → ℝ) : Prop :=
  ∀ i, (b i).Contains (p i)

def half (b : Box) (i : Fin 3) (left : Bool) : Box :=
  fun j => if j = i then (if left then (b i).leftHalf else (b i).rightHalf) else b j

theorem halves_cover {b : Box} {p : Fin 3 → ℝ} (hp : b.Contains p) (i : Fin 3) :
    (b.half i true).Contains p ∨ (b.half i false).Contains p := by
  have lift (left : Bool) (h : (if left then (b i).leftHalf else (b i).rightHalf).Contains (p i)) :
      (b.half i left).Contains p := by
    intro j
    by_cases hj : j = i
    · subst j
      simpa [half] using h
    · simpa only [half, if_neg hj] using hp j
  rcases Interval.contains_bisect (hp i) with h | h
  · exact Or.inl (lift true (by simpa using h))
  · exact Or.inr (lift false (by simpa using h))

def OutsideDisk (b : Box) : Prop :=
  1 < (b 0).square.lo + (b 1).square.lo

theorem outside_disk {b : Box} {p : Fin 3 → ℝ} (hp : b.Contains p)
    (hd : p 0 ^ 2 + p 1 ^ 2 ≤ 1) (hout : b.OutsideDisk) : False := by
  have h := add_le_add (Interval.contains_square (hp 0)).1 (Interval.contains_square (hp 1)).1
  have hr : (1 : ℝ) < ((b 0).square.lo : ℝ) + ((b 1).square.lo : ℝ) := by
    change (1 : ℚ) < (b 0).square.lo + (b 1).square.lo at hout
    exact_mod_cast hout
  exact (not_lt_of_ge (h.trans hd)) hr

end Box

/-- Closed binary subdivisions need only record the split axis at each node. -/
inductive SplitTree where
  | leaf
  | bisect (axis : Fin 3) (left right : SplitTree)

namespace SplitTree

def Checked (leafOK : Box → Prop) (b : Box) : SplitTree → Prop
  | .leaf => b.OutsideDisk ∨ leafOK b
  | .bisect i left right => Checked leafOK (b.half i true) left ∧ Checked leafOK (b.half i false) right

/-- A verified leaf contains every point of the top box that satisfies the disk inequality. -/
theorem checked_cover {leafOK : Box → Prop} {p : Fin 3 → ℝ}
    (hd : p 0 ^ 2 + p 1 ^ 2 ≤ 1) (tree : SplitTree) (b : Box)
    (hp : b.Contains p) (h : Checked leafOK b tree) : ∃ leaf, leafOK leaf ∧ leaf.Contains p := by
  induction tree generalizing b with
  | leaf =>
    change b.OutsideDisk ∨ leafOK b at h
    rcases h with hOut | hLeaf
    · exact (Box.outside_disk hp hd hOut).elim
    · exact ⟨b, hLeaf, hp⟩
  | bisect i left right ihLeft ihRight =>
    change Checked leafOK (b.half i true) left ∧ Checked leafOK (b.half i false) right at h
    rcases Box.halves_cover hp i with hLeft | hRight
    · exact ihLeft _ hLeft h.1
    · exact ihRight _ hRight h.2

end SplitTree

end Bolza.S33PsiIntervalArithmetic

#print axioms Bolza.S33PsiIntervalArithmetic.Interval.contains_weaken
#print axioms Bolza.S33PsiIntervalArithmetic.Interval.contains_add
#print axioms Bolza.S33PsiIntervalArithmetic.Interval.contains_neg
#print axioms Bolza.S33PsiIntervalArithmetic.Interval.contains_mul
#print axioms Bolza.S33PsiIntervalArithmetic.Interval.contains_square
#print axioms Bolza.S33PsiIntervalArithmetic.Interval.contains_reciprocal
#print axioms Bolza.S33PsiIntervalArithmetic.Interval.contains_sqrt
#print axioms Bolza.S33PsiIntervalArithmetic.Interval.contains_bisect
#print axioms Bolza.S33PsiIntervalArithmetic.SplitTree.checked_cover
