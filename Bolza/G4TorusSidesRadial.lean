/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace Bolza.G4TorusSidesRadial

private theorem denominator_pos {c : ℝ} (hc : 0 < c) (t : unitInterval) :
    0 < c * (t : ℝ) + (1 - (t : ℝ)) := by
  have ht : 0 ≤ (t : ℝ) := t.property.1
  have ht' : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.property.2
  rcases eq_or_lt_of_le ht with he | hp
  · rw [← he]
    simp
  · exact add_pos_of_pos_of_nonneg (mul_pos hc hp) ht'

private noncomputable def radial {c : ℝ} (hc : 0 < c) (t : unitInterval) : unitInterval :=
  ⟨c * (t : ℝ) / (c * (t : ℝ) + (1 - (t : ℝ))),
    div_nonneg (mul_nonneg hc.le t.property.1) (denominator_pos hc t).le,
    (div_le_iff₀ (denominator_pos hc t)).mpr (by
      rw [one_mul]
      exact le_add_of_nonneg_right (sub_nonneg.mpr t.property.2))⟩

private theorem radial_continuous {c : ℝ} (hc : 0 < c) : Continuous (radial hc) := by
  have hct : Continuous (fun t : unitInterval => c * (t : ℝ)) :=
    continuous_const.mul continuous_subtypeVal
  have hd : Continuous (fun t : unitInterval => c * (t : ℝ) + (1 - (t : ℝ))) :=
    hct.add (continuous_const.sub continuous_subtypeVal)
  exact (hct.div hd (fun t => (denominator_pos hc t).ne')).subtype_mk _

private theorem radial_inverse {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (hdc : d * c = 1) :
    Function.LeftInverse (radial hd) (radial hc) := by
  intro t
  have hnum : d * (radial hc t : ℝ) =
      (t : ℝ) / (c * (t : ℝ) + (1 - (t : ℝ))) := by
    change d * (c * (t : ℝ) / (c * (t : ℝ) + (1 - (t : ℝ)))) = _
    rw [← mul_div_assoc, ← mul_assoc, hdc, one_mul]
  apply Subtype.ext
  change d * (radial hc t : ℝ) /
    (d * (radial hc t : ℝ) + (1 - (radial hc t : ℝ))) = (t : ℝ)
  apply (div_eq_iff (denominator_pos hd (radial hc t)).ne').mpr
  rw [hnum]
  let u : ℝ := t
  let D : ℝ := c * u + (1 - u)
  have hD : D ≠ 0 := (denominator_pos hc t).ne'
  change u / D = u * (u / D + (1 - c * u / D))
  have htail : 1 - c * u / D = (1 - u) / D := by
    calc
      1 - c * u / D = D / D - c * u / D := by rw [div_self hD]
      _ = (D - c * u) / D := (sub_div D (c * u) D).symm
      _ = (1 - u) / D := by
        rw [show D - c * u = 1 - u by dsimp only [D]; ring]
  have hsum : u + (1 - u) = 1 := by ring
  rw [htail, ← add_div, hsum, mul_one_div]

private noncomputable def radialHomeomorph {c : ℝ} (hc : 0 < c) :
    unitInterval ≃ₜ unitInterval where
  toFun := radial hc
  invFun := radial (inv_pos.mpr hc)
  left_inv := radial_inverse hc (inv_pos.mpr hc) (inv_mul_cancel₀ hc.ne')
  right_inv := radial_inverse (inv_pos.mpr hc) hc (mul_inv_cancel₀ hc.ne')
  continuous_toFun := radial_continuous hc
  continuous_invFun := radial_continuous (inv_pos.mpr hc)

/-- An interval homeomorphism carrying one interior level to another
and fixing the two ends. -/
theorem exists_radial_move (s t : unitInterval)
    (hs₀ : 0 < (s : ℝ)) (hs₁ : (s : ℝ) < 1)
    (ht₀ : 0 < (t : ℝ)) (ht₁ : (t : ℝ) < 1) :
    ∃ R : unitInterval ≃ₜ unitInterval, R 0 = 0 ∧ R 1 = 1 ∧ R s = t := by
  let c : ℝ := (t : ℝ) * (1 - (s : ℝ)) / ((s : ℝ) * (1 - (t : ℝ)))
  have hn := mul_pos hs₀ (sub_pos.mpr ht₁)
  have hc : 0 < c := div_pos (mul_pos ht₀ (sub_pos.mpr hs₁)) hn
  refine ⟨radialHomeomorph hc, Subtype.ext ?_, Subtype.ext ?_, Subtype.ext ?_⟩
  · change c * 0 / (c * 0 + (1 - 0)) = (0 : ℝ)
    simp
  · change c * 1 / (c * 1 + (1 - 1)) = (1 : ℝ)
    simp [hc.ne']
  · change c * (s : ℝ) / (c * (s : ℝ) + (1 - (s : ℝ))) = (t : ℝ)
    apply (div_eq_iff (denominator_pos hc s).ne').mpr
    dsimp only [c]
    field_simp [hn.ne'] <;> ring

end Bolza.G4TorusSidesRadial
