/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.ThetaFamily.Fold

/-- The cuff reflection in oriented arclength, with fold point `t / 2`. -/
def fold (ℓ t : ℝ) : AddCircle ℓ ≃ᵢ AddCircle ℓ where
  toEquiv :=
    { toFun := fun x => (t : AddCircle ℓ) - x
      invFun := fun x => (t : AddCircle ℓ) - x
      left_inv := fun x => sub_sub_self (t : AddCircle ℓ) x
      right_inv := fun x => sub_sub_self (t : AddCircle ℓ) x }
  isometry_toFun := Isometry.of_dist_eq fun x y => by
    change dist ((t : AddCircle ℓ) - x) ((t : AddCircle ℓ) - y) = dist x y
    rw [dist_comm x y, dist_eq_norm, dist_eq_norm]
    congr 1
    abel

theorem fold_coe (ℓ t x : ℝ) :
    fold ℓ t (x : AddCircle ℓ) = ((t - x : ℝ) : AddCircle ℓ) := rfl

private theorem coe_add_int_mul_period (ℓ x : ℝ) (n : ℤ) :
    ((x + (n : ℝ) * ℓ : ℝ) : AddCircle ℓ) = (x : AddCircle ℓ) := by
  rw [AddCircle.coe_add, ← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period,
    zsmul_zero, add_zero]

/-- One or more whole twists give literally the same boundary pairing. -/
theorem fold_add_period (ℓ t : ℝ) (n : ℤ) : fold ℓ (t + (n : ℝ) * ℓ) = fold ℓ t := by
  apply IsometryEquiv.ext
  intro x
  change ((t + (n : ℝ) * ℓ : ℝ) : AddCircle ℓ) - x = (t : AddCircle ℓ) - x
  rw [coe_add_int_mul_period]

/-- Changing the seam foot shifts both the source and target origins by `ℓ / 2`. -/
theorem fold_change_foot (ℓ t : ℝ) (x : AddCircle ℓ) :
    fold ℓ t (x + ((ℓ / 2 : ℝ) : AddCircle ℓ)) =
      fold ℓ t x + ((ℓ / 2 : ℝ) : AddCircle ℓ) := by
  let h : AddCircle ℓ := ((ℓ / 2 : ℝ) : AddCircle ℓ)
  have hh : h + h = 0 := by
    change ((ℓ / 2 : ℝ) : AddCircle ℓ) + ((ℓ / 2 : ℝ) : AddCircle ℓ) = 0
    rw [← AddCircle.coe_add, show ℓ / 2 + ℓ / 2 = ℓ by ring, AddCircle.coe_period]
  change (t : AddCircle ℓ) - (x + h) = (t : AddCircle ℓ) - x + h
  calc
    (t : AddCircle ℓ) - (x + h) = (t : AddCircle ℓ) - x - h := by abel
    _ = (t : AddCircle ℓ) - x + h := by
      rw [sub_eq_add_neg ((t : AddCircle ℓ) - x), neg_eq_of_add_eq_zero_right hh]

/-- Advancing the fold point by `s / 2` composes the old pairing with rotation by `s`. -/
theorem fold_add_twist (ℓ t s : ℝ) (x : AddCircle ℓ) :
    fold ℓ (t + s) x = (s : AddCircle ℓ) + fold ℓ t x := by
  change ((t + s : ℝ) : AddCircle ℓ) - x = (s : AddCircle ℓ) + ((t : AddCircle ℓ) - x)
  rw [AddCircle.coe_add]
  abel

theorem neg_fold (ℓ t : ℝ) (x : AddCircle ℓ) : -fold ℓ t x = fold ℓ (-t) (-x) := by
  change -((t : AddCircle ℓ) - x) = ((-t : ℝ) : AddCircle ℓ) - (-x)
  rw [AddCircle.coe_neg]
  abel

private theorem fixed_representative (ℓ t a : ℝ) (h : fold ℓ t (a : AddCircle ℓ) = a) :
    (a : AddCircle ℓ) = ((t / 2 : ℝ) : AddCircle ℓ) ∨
      (a : AddCircle ℓ) = ((t / 2 + ℓ / 2 : ℝ) : AddCircle ℓ) := by
  rw [fold_coe, ← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at h
  obtain ⟨n, hn⟩ := h
  let k : ℤ := n / 2
  have hk : n = 2 * k ∨ n = 2 * k + 1 := by
    dsimp [k]
    omega
  rcases hk with hk | hk
  · left
    rw [zsmul_eq_mul, hk] at hn
    simp only [Int.cast_mul, Int.cast_ofNat] at hn
    have ha : a = t / 2 + ((-k : ℤ) : ℝ) * ℓ := by
      simp only [Int.cast_neg]
      nlinarith only [hn]
    rw [ha, coe_add_int_mul_period]
  · right
    rw [zsmul_eq_mul, hk] at hn
    simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one] at hn
    have ha : a = (t / 2 + ℓ / 2) + ((-(k + 1) : ℤ) : ℝ) * ℓ := by
      simp only [Int.cast_neg, Int.cast_add, Int.cast_one]
      nlinarith only [hn]
    rw [ha, coe_add_int_mul_period]

/-- The two fixed points are at the stated half-twist and half-period offsets. -/
theorem fold_fixed_iff (ℓ t : ℝ) (x : AddCircle ℓ) :
    fold ℓ t x = x ↔
      x = ((t / 2 : ℝ) : AddCircle ℓ) ∨ x = ((t / 2 + ℓ / 2 : ℝ) : AddCircle ℓ) := by
  constructor
  · obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact fixed_representative ℓ t a
  · rintro (rfl | rfl)
    · rw [fold_coe, show t - t / 2 = t / 2 by ring]
    · have h : t - (t / 2 + ℓ / 2) = (t / 2 + ℓ / 2) + ((-1 : ℤ) : ℝ) * ℓ := by
        simp only [Int.cast_neg, Int.cast_one]
        ring
      rw [fold_coe, h, coe_add_int_mul_period]

theorem fold_fixed_distinct (ℓ t : ℝ) (hℓ : 0 < ℓ) :
    ((t / 2 : ℝ) : AddCircle ℓ) ≠ ((t / 2 + ℓ / 2 : ℝ) : AddCircle ℓ) := by
  intro h
  rw [AddCircle.coe_add] at h
  have hz : ((ℓ / 2 : ℝ) : AddCircle ℓ) = 0 :=
    add_left_cancel (h.symm.trans (add_zero _).symm)
  have hn := AddCircle.norm_half_period_eq ℓ
  rw [hz, norm_zero, abs_of_pos hℓ] at hn
  linarith

end Bolza.ThetaFamily.Fold
