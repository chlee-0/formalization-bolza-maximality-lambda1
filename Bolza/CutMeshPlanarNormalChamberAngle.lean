/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PeakMarkedChart.AnnularSlit
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalChamberAngle

open Set Topology
open PeakMarkedChart.AnnularSlit (angle angle_eq_iff)

theorem chamber_angle_projection_continuous : Continuous angle :=
  (AddCircle.continuous_mk' (1 : ℝ)).comp continuous_subtypeVal

/-- Interpolate the inner angle with the original outer angle.
At every positive height this restores strict angular order. -/
def chamberAngle (g : unitInterval → unitInterval) (t x : unitInterval) : unitInterval :=
  ⟨(1 - t.val) * (g x).val + t.val * x.val,
    add_nonneg (mul_nonneg (sub_nonneg.mpr t.property.2) (g x).property.1)
      (mul_nonneg t.property.1 x.property.1),
    calc
      _ ≤ (1 - t.val) * 1 + t.val * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left (g x).property.2 (sub_nonneg.mpr t.property.2))
          (mul_le_mul_of_nonneg_left x.property.2 t.property.1)
      _ = 1 := by rw [mul_one, mul_one, sub_add_cancel]⟩

theorem chamberAngle_continuous (g : unitInterval → unitInterval) (hg : Continuous g) :
    Continuous (fun z : unitInterval × unitInterval => chamberAngle g z.1 z.2) := by
  have ht : Continuous (fun z : unitInterval × unitInterval => z.1.val) :=
    continuous_subtypeVal.comp continuous_fst
  have hx : Continuous (fun z : unitInterval × unitInterval => z.2.val) :=
    continuous_subtypeVal.comp continuous_snd
  have h : Continuous (fun z : unitInterval × unitInterval => (g z.2).val) :=
    continuous_subtypeVal.comp (hg.comp continuous_snd)
  exact (((continuous_const.sub ht).mul h).add (ht.mul hx)).subtype_mk _

theorem chamberAngle_at_outer (g : unitInterval → unitInterval) (x : unitInterval) :
    chamberAngle g 1 x = x := by
  apply Subtype.ext
  change (1 - 1) * (g x).val + 1 * x.val = x.val
  rw [sub_self, zero_mul, one_mul, zero_add]

theorem chamberAngle_at_inner (g : unitInterval → unitInterval) (x : unitInterval) :
    chamberAngle g 0 x = g x := by
  apply Subtype.ext
  change (1 - 0) * (g x).val + 0 * x.val = (g x).val
  rw [sub_zero, one_mul, zero_mul, add_zero]

private theorem chamberAngle_endpoints (g : unitInterval → unitInterval)
    (g₀ : g 0 = 0) (g₁ : g 1 = 1) (t : unitInterval) :
    chamberAngle g t 0 = 0 ∧ chamberAngle g t 1 = 1 := by
  constructor <;> apply Subtype.ext
  · change (1 - t.val) * (g 0).val + t.val * 0 = 0
    rw [g₀]
    change (1 - t.val) * 0 + t.val * 0 = 0
    rw [mul_zero, mul_zero, add_zero]
  · change (1 - t.val) * (g 1).val + t.val * 1 = 1
    rw [g₁]
    change (1 - t.val) * 1 + t.val * 1 = 1
    rw [mul_one, mul_one, sub_add_cancel]

theorem chamberAngle_strict (g : unitInterval → unitInterval)
    (hm : Monotone g) (t : unitInterval) (ht : t ≠ 0) : StrictMono (chamberAngle g t) := by
  intro x y h
  have ht' : 0 < t.val := lt_of_le_of_ne t.property.1 (fun h => ht (Subtype.ext h.symm))
  have h₁ : (1 - t.val) * (g x).val ≤ (1 - t.val) * (g y).val :=
    mul_le_mul_of_nonneg_left (hm h.le) (sub_nonneg.mpr t.property.2)
  have h₂ : t.val * x.val < t.val * y.val := mul_lt_mul_of_pos_left h ht'
  exact add_lt_add_of_le_of_lt h₁ h₂

theorem chamberAngle_surjective (g : unitInterval → unitInterval) (hg : Continuous g)
    (g₀ : g 0 = 0) (g₁ : g 1 = 1) (t : unitInterval) : Function.Surjective (chamberAngle g t) := by
  let f (x : unitInterval) : ℝ := (chamberAngle g t x).val
  have hc : Continuous f := continuous_subtypeVal.comp
    ((chamberAngle_continuous g hg).comp (continuous_const.prodMk continuous_id))
  have h₀ : (0 : ℝ) ∈ range f := ⟨0, congrArg Subtype.val (chamberAngle_endpoints g g₀ g₁ t).1⟩
  have h₁ : (1 : ℝ) ∈ range f := ⟨1, congrArg Subtype.val (chamberAngle_endpoints g g₀ g₁ t).2⟩
  intro z
  obtain ⟨x, hx⟩ := (isPreconnected_range hc).ordConnected.out h₀ h₁ z.property
  exact ⟨x, Subtype.ext hx⟩

theorem chamberAngle_positive_fibre (g : unitInterval → unitInterval) (hm : Monotone g)
    (g₀ : g 0 = 0) (g₁ : g 1 = 1) (t : unitInterval) (ht : t ≠ 0) (x y : unitInterval) :
    angle (chamberAngle g t x) = angle (chamberAngle g t y) ↔ angle x = angle y := by
  obtain ⟨h₀, h₁⟩ := chamberAngle_endpoints g g₀ g₁ t
  have hi := (chamberAngle_strict g hm t ht).injective
  rw [angle_eq_iff, angle_eq_iff]
  constructor
  · rintro (h | ⟨hx, hy⟩ | ⟨hx, hy⟩)
    · exact Or.inl (hi h)
    · exact Or.inr (Or.inl ⟨hi (hx.trans h₀.symm), hi (hy.trans h₁.symm)⟩)
    · exact Or.inr (Or.inr ⟨hi (hx.trans h₁.symm), hi (hy.trans h₀.symm)⟩)
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨h₀, h₁⟩)
    · exact Or.inr (Or.inr ⟨h₁, h₀⟩)

end Bolza.CutMeshPlanarNormalChamberAngle
