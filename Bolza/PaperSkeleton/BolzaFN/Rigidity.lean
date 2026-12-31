/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BolzaFN.Distance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! A second approach to C7. Three systolic cuffs and a finite family of
lower bounds force a common sign and the exact symmetric half-twist. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BolzaFN

open Real
open Theta (Triple)

/-- The half-twist representatives are chosen around zero. -/
def Centered (r : Triple) : Prop := ∀ i, |r i| ≤ a / 2

/-- A second fold can be on either side of the origin. At zero both lifts work. -/
def Shift (v k : ℝ) : Prop := k = 0 ∨ (0 ≤ v ∧ k = -a) ∨ (v ≤ 0 ∧ k = a)

theorem Shift.reflect {v k : ℝ} (h : Shift (-v) k) : Shift v (-k) := by
  rcases h with h | ⟨h, rfl⟩ | ⟨h, rfl⟩
  · exact Or.inl (by rw [h, neg_zero])
  · exact Or.inr (Or.inr ⟨by linarith, neg_neg a⟩)
  · exact Or.inr (Or.inl ⟨by linarith, rfl⟩)

/-- In the selected development no parameter exceeds the actual half-cuff. -/
theorem Shift.in_range {v k : ℝ} (h : Shift v k) (hv : |v| ≤ a / 2) :
    |v + k| ≤ a := by
  obtain ⟨h₁, h₂⟩ := abs_le.mp hv
  rw [abs_le]
  rcases h with rfl | ⟨hp, rfl⟩ | ⟨hn, rfl⟩ <;> constructor <;> linarith [a_pos]

def Tests (r : Triple) : Prop :=
  ∀ i j, i ≠ j → ∀ k, Shift (r j) k → C ≤ F (r i) (r j + k)

theorem Tests.reflect {r : Triple} (h : Tests r) : Tests (fun i => -r i) := by
  intro i j hij k hk
  have hh := h i j hij (-k) (Shift.reflect hk)
  change C ≤ F (-r i) (-r j + k)
  rw [show -r j + k = -(r j + -k) by ring, F_neg]
  exact hh

theorem Tests.base {r : Triple} (h : Tests r) (i j : Fin 3) (hij : i ≠ j) :
    C ≤ F (r i) (r j) := by
  simpa only [add_zero] using h i j hij 0 (Or.inl rfl)

theorem Tests.nonneg {r : Triple} (h : Tests r) (hr : Centered r)
    (h0 : 0 ≤ r 0) : ∀ i, 0 ≤ r i := by
  intro i
  by_cases hi : i = 0
  · rwa [hi]
  by_contra! hn
  have he := opposite h0 (neg_nonneg.mpr hn.le) (abs_le.mp (hr 0)).2
    (show -r i ≤ a / 2 by linarith [(abs_le.mp (hr i)).1])
  rw [neg_neg] at he
  exact (h.base 0 i (Ne.symm hi)).not_gt he

/-- No pair can be at or below x with one strictly below. -/
theorem small_pair {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hl : u < x) (hr : v ≤ x) :
    F u v < C := by
  have h₁ := cosh_strictMonoOn hu x_pos.le hl
  have h₂ := cosh_strictMonoOn.monotoneOn hv x_pos.le hr
  have h₃ := mul_lt_mul_of_pos_left h₁ D_pos
  have hc : D * cosh u * cosh v < D * cosh x * cosh x :=
    (mul_lt_mul_of_pos_right h₃ (cosh_pos v)).trans_le
      (mul_le_mul_of_nonneg_left h₂ (mul_pos D_pos (cosh_pos x)).le)
  have hs : sinh u * sinh v ≤ sinh x * sinh x :=
    mul_le_mul (sinh_strictMono.monotone hl.le) (sinh_strictMono.monotone hr)
      (sinh_nonneg_iff.mpr hv) (sinh_nonneg_iff.mpr x_pos.le)
  exact lt_of_lt_of_eq (add_lt_add_of_lt_of_le hc hs) F_x

/-- An ordered large pair violates the shifted test. -/
theorem large_pair {u v : ℝ} (hx : x ≤ u) (huv : u ≤ v) (hv : v ≤ a / 2)
    (hlt : x < v) : F u (v + -a) < C := by
  have h₁ : cosh (a - u - v) < cosh (a - 2 * x) :=
    cosh_strictMonoOn (show 0 ≤ a - u - v by linarith)
      (show 0 ≤ a - 2 * x by linarith [x_lt_half]) (by linarith)
  have h₂ : cosh (a - v + u) ≤ cosh a :=
    cosh_strictMonoOn.monotoneOn (show 0 ≤ a - v + u by linarith [x_pos, a_pos])
      a_pos.le (by linarith)
  rw [F_decomp, show u + (v + -a) = -(a - u - v) by ring, cosh_neg,
    show u - (v + -a) = a - v + u by ring]
  exact lt_of_lt_of_eq (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h₁ P_pos)
    (mul_le_mul_of_nonneg_left h₂ Q_pos.le)) shifted_x

theorem Tests.not_both_large {r : Triple} (h : Tests r) (hr : Centered r)
    {i j : Fin 3} (hij : i ≠ j) (hi : x ≤ r i) (hj : x < r j) : False := by
  rcases le_total (r i) (r j) with he | he
  · have hb := h i j hij (-a) (Or.inr (Or.inl ⟨(x_pos.trans hj).le, rfl⟩))
    exact hb.not_gt (large_pair hi he (abs_le.mp (hr j)).2 hj)
  · have hb := h j i hij.symm (-a) (Or.inr (Or.inl ⟨x_pos.le.trans hi, rfl⟩))
    exact hb.not_gt (large_pair hj.le he (abs_le.mp (hr i)).2 (hj.trans_le he))

/-- A small cuff offset would force both of the other two offsets to be large. -/
theorem Tests.lower {r : Triple} (h : Tests r) (hr : Centered r) (hn : ∀ i, 0 ≤ r i)
    (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : x ≤ r i := by
  by_contra! hi
  have other (b : Fin 3) (hb : i ≠ b) : x < r b := by
    by_contra! hs
    exact (h.base i b hb).not_gt (small_pair (hn i) (hn b) hi hs)
  exact h.not_both_large hr hjk (other j hij).le (other k hik)

theorem Tests.unique_nonneg {r : Triple} (h : Tests r) (hr : Centered r)
    (h0 : 0 ≤ r 0) : ∀ i, r i = x := by
  have hn := h.nonneg hr h0
  have hmin (i : Fin 3) : x ≤ r i := by
    fin_cases i
    · exact h.lower hr hn 0 1 2 (by decide) (by decide) (by decide)
    · exact h.lower hr hn 1 0 2 (by decide) (by decide) (by decide)
    · exact h.lower hr hn 2 0 1 (by decide) (by decide) (by decide)
  intro i
  refine le_antisymm ?_ (hmin i)
  by_contra! hi
  by_cases hzero : i = 0
  · exact h.not_both_large hr (show (1 : Fin 3) ≠ i by rw [hzero]; decide) (hmin 1) hi
  · exact h.not_both_large hr (fun h => hzero h.symm) (hmin 0) hi

def twice (r : Triple) : Triple := fun i => 2 * r i

/-- No cyclic symmetry of the unknown surface is an assumption here. -/
theorem rigidity {r : Triple} (hr : Centered r) (h : Tests r) :
    ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ twice r = signed e := by
  rcases le_total 0 (r 0) with h0 | h0
  · refine ⟨1, Or.inl rfl, ?_⟩
    funext i
    change 2 * r i = 1 * (2 * x)
    rw [h.unique_nonneg hr h0 i, one_mul]
  · have hr' : Centered (fun i => -r i) := by
      intro i
      simpa only [abs_neg] using hr i
    refine ⟨-1, Or.inr rfl, ?_⟩
    funext i
    have he : -r i = x := h.reflect.unique_nonneg hr' (neg_nonneg.mpr h0) i
    change 2 * r i = -1 * (2 * x)
    linarith

end Bolza.PaperSkeleton.BolzaFN
