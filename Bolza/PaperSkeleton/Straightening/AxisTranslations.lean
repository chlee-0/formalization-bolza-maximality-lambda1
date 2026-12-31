/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.Straightening.Carriers

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.Straightening.AxisTranslations

open Set Model ClosedGeodesics ClosedGeodesicsAxis Carriers
open scoped UpperHalfPlane

variable {X : Surface} {g : X.group}

/-- A primitive deck element generates the entire stabilizer of its axis. -/
def Primitive (g : X.group) : Prop :=
  g ≠ 1 ∧ ∀ k : X.group, (k : ℍ ≃ᵢ ℍ) '' carrier g = carrier g → ∃ n : ℤ, k = g ^ n

/-- The signed displacement in units of the selected period. -/
def Shifts (a : AxisData X g) (k : X.group) (s : ℝ) : Prop :=
  ∀ t : ℝ, (k : ℍ ≃ᵢ ℍ) (axisLift a t) = axisLift a (t + s)

theorem deck_eval_injective (X : Surface) (z : ℍ) :
    Function.Injective (fun k : X.group => (k : ℍ ≃ᵢ ℍ) z) := by
  intro k j he
  change (k : ℍ ≃ᵢ ℍ) z = (j : ℍ ≃ᵢ ℍ) z at he
  have hfix : ((j⁻¹ * k : X.group) : ℍ ≃ᵢ ℍ) z = z := by
    change (j : ℍ ≃ᵢ ℍ).symm ((k : ℍ ≃ᵢ ℍ) z) = z
    rw [he, IsometryEquiv.symm_apply_apply]
  have h := ThinPartAmbientCharts.localDisjoint_free X.group X.disjoint (j⁻¹ * k) z hfix
  exact (inv_mul_eq_one.mp h).symm

theorem shifts_generator (a : AxisData X g) : Shifts a g 1 :=
  fun t => (axisLift_add_one a t).symm

theorem shifts_mul (a : AxisData X g) {k j : X.group} {s r : ℝ}
    (hk : Shifts a k s) (hj : Shifts a j r) : Shifts a (k * j) (s + r) := by
  intro t
  change (k : ℍ ≃ᵢ ℍ) ((j : ℍ ≃ᵢ ℍ) (axisLift a t)) = _
  rw [hj t, hk (t + r), show t + r + s = t + (s + r) by ring]

theorem shifts_inv (a : AxisData X g) {k : X.group} {s : ℝ} (hk : Shifts a k s) :
    Shifts a k⁻¹ (-s) := by
  intro t
  apply (k : ℍ ≃ᵢ ℍ).injective
  change (k : ℍ ≃ᵢ ℍ) ((k : ℍ ≃ᵢ ℍ).symm (axisLift a t)) = _
  rw [IsometryEquiv.apply_symm_apply, hk (t + -s), show t + -s + s = t by ring]

theorem shifts_zpow (a : AxisData X g) {k : X.group} {s : ℝ}
    (hk : Shifts a k s) (n : ℤ) : Shifts a (k ^ n) ((n : ℝ) * s) := by
  induction n using Int.induction_on with
  | zero => simp [Shifts]
  | succ n ih =>
      rw [zpow_add_one, Int.cast_add, Int.cast_one, add_mul, one_mul]
      exact shifts_mul a ih hk
  | pred n ih =>
      rw [zpow_sub_one, Int.cast_sub, Int.cast_one, sub_mul, one_mul, sub_eq_add_neg]
      exact shifts_mul a ih (shifts_inv a hk)

theorem axisLift_add_int (a : AxisData X g) (t : ℝ) (n : ℤ) :
    axisLift a (t + (n : ℝ)) = ((g ^ n : X.group) : ℍ ≃ᵢ ℍ) (axisLift a t) := by
  simpa only [mul_one] using (shifts_zpow a (shifts_generator a) n t).symm

theorem shifts_image_eq (a : AxisData X g) {k : X.group} {s : ℝ} (hk : Shifts a k s) :
    (k : ℍ ≃ᵢ ℍ) '' axisCarrier a = axisCarrier a := by
  ext z
  constructor
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
    exact ⟨t + s, (hk t).symm⟩
  · rintro ⟨t, rfl⟩
    refine ⟨axisLift a (t - s), mem_range_self _, ?_⟩
    rw [hk (t - s), sub_add_cancel]

/-- The deck action on a preserved carrier is by translations. An axis
reflection would fix its midpoint, contradicting deck freeness. -/
theorem shifts_of_image_eq (a : AxisData X g) (k : X.group)
    (hk : (k : ℍ ≃ᵢ ℍ) '' axisCarrier a = axisCarrier a) : ∃ s : ℝ, Shifts a k s := by
  let e : ℍ ≃ᵢ ℍ := k
  have hmem (t : ℝ) : e (axisLift a t) ∈ axisCarrier a := by
    rw [← hk]
    exact mem_image_of_mem _ (mem_range_self t)
  obtain ⟨s, h₀⟩ := hmem 0
  obtain ⟨r, h₁⟩ := hmem 1
  have hd := e.dist_eq (axisLift a 1) (axisLift a 0)
  rw [← h₀, ← h₁, axisLift_dist, axisLift_dist, sub_zero, abs_one] at hd
  have hr : |r - s| = |(1 : ℝ)| := by
    rw [abs_one]
    exact mul_left_cancel₀ a.positive.ne' hd
  rcases abs_eq_abs.mp hr with hp | hm
  · have he : r = 1 + s := by linarith
    refine ⟨s, fun t => eq_of_two_axis_distances a (by linarith : s ≠ r) _ ?_ ?_⟩
    · nth_rw 1 [h₀]
      rw [e.dist_eq, axisLift_dist, axisLift_dist, show t + s - s = t - 0 by ring]
    · nth_rw 1 [h₁]
      rw [e.dist_eq, axisLift_dist, axisLift_dist, he, show t + s - (1 + s) = t - 1 by ring]
  · have he : r = s - 1 := by linarith
    have hf : e (axisLift a (s / 2)) = axisLift a (s / 2) := by
      apply eq_of_two_axis_distances a (by linarith : s ≠ r)
      · nth_rw 1 [h₀]
        rw [e.dist_eq, axisLift_dist, axisLift_dist,
          show s / 2 - s = -(s / 2 - 0) by ring, abs_neg]
      · nth_rw 1 [h₁]
        rw [e.dist_eq, axisLift_dist, axisLift_dist, he,
          show s / 2 - (s - 1) = -(s / 2 - 1) by ring, abs_neg]
    have h1 := ThinPartAmbientCharts.localDisjoint_free X.group X.disjoint k _ hf
    subst k
    exact ⟨0, by simp [Shifts]⟩

theorem commutes_of_stabilizes (a : AxisData X g) (k : X.group)
    (hk : (k : ℍ ≃ᵢ ℍ) '' carrier g = carrier g) : Commute k g := by
  rw [← axisCarrier_eq_carrier a] at hk
  obtain ⟨s, hs⟩ := shifts_of_image_eq a k hk
  have h₁ := shifts_mul a hs (shifts_generator a) 0
  have h₂ := shifts_mul a (shifts_generator a) hs 0
  apply deck_eval_injective X (axisLift a 0)
  change ((k * g : X.group) : ℍ ≃ᵢ ℍ) (axisLift a 0) =
    ((g * k : X.group) : ℍ ≃ᵢ ℍ) (axisLift a 0)
  rw [h₁, h₂, add_comm s]

end Bolza.PaperSkeleton.Straightening.AxisTranslations
