/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalWindowExtension

open Set Topology

private theorem split_around_interval {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    (projIcc a b hab x).val + min (x - a) 0 + max (x - b) 0 = x := by
  rw [coe_projIcc]
  by_cases hxa : x ≤ a
  · rw [min_eq_right (hxa.trans hab), max_eq_left hxa, min_eq_left (sub_nonpos.mpr hxa),
        max_eq_right (sub_nonpos.mpr (hxa.trans hab))]
    linarith
  · by_cases hbx : b ≤ x
    · rw [min_eq_left hbx, max_eq_right hab, min_eq_right (sub_nonneg.mpr (hab.trans hbx)),
          max_eq_left (sub_nonneg.mpr hbx)]
      linarith
    · have hax := le_of_not_ge hxa
      have hxb := le_of_not_ge hbx
      rw [min_eq_right hxb, max_eq_right hax, min_eq_right (sub_nonneg.mpr hax),
        max_eq_right (sub_nonpos.mpr hxb), add_zero, add_zero]

private theorem strictMono_joined_tails {a b k l : ℝ} (hab : a ≤ b) (hk : 0 < k) (hl : 0 < l)
    (f : ↥(Icc a b) → ℝ) (hf : StrictMono f) :
    StrictMono (fun x => f (projIcc a b hab x) + k * min (x - a) 0 + l * max (x - b) 0) := by
  intro x y hxy
  have hM := hf.monotone (monotone_projIcc hab hxy.le)
  have hL : k * min (x - a) 0 ≤ k * min (y - a) 0 :=
    mul_le_mul_of_nonneg_left (min_le_min (sub_le_sub_right hxy.le _) le_rfl) hk.le
  have hR : l * max (x - b) 0 ≤ l * max (y - b) 0 :=
    mul_le_mul_of_nonneg_left (max_le_max (sub_le_sub_right hxy.le _) le_rfl) hl.le
  by_contra! h
  change f (projIcc a b hab y) + k * min (y - a) 0 + l * max (y - b) 0 ≤
    f (projIcc a b hab x) + k * min (x - a) 0 + l * max (x - b) 0 at h
  have hM' : f (projIcc a b hab x) = f (projIcc a b hab y) := by linarith only [h, hM, hL, hR]
  have hL' : k * min (x - a) 0 = k * min (y - a) 0 := by linarith only [h, hM, hL, hR]
  have hR' : l * max (x - b) 0 = l * max (y - b) 0 := by linarith only [h, hM, hL, hR]
  have hm := congrArg Subtype.val (hf.injective hM')
  have hleft := mul_left_cancel₀ hk.ne' hL'
  have hright := mul_left_cancel₀ hl.ne' hR'
  exact hxy.ne ((split_around_interval hab x).symm.trans (by
    rw [hm, hleft, hright, split_around_interval hab y]))

/-- Extend the increasing map of an interior interval to the full slot,
using affine tails that fix the unit-interval endpoints. -/
theorem exists_unitInterval_extension {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (f : ↥(Icc a b) → ℝ) (hf : Continuous f) (hm : StrictMono f)
    (hf₀ : 0 < f ⟨a, le_rfl, hab.le⟩) (hf₁ : f ⟨b, hab.le, le_rfl⟩ < 1) :
    ∃ g : unitInterval ≃ₜ unitInterval, g 0 = 0 ∧ g 1 = 1 ∧
      ∀ x : ↥(Icc a b), (g ⟨x.val, ha.le.trans x.property.1, x.property.2.trans hb.le⟩).val = f x := by
  let k := f ⟨a, le_rfl, hab.le⟩ / a
  let l := (1 - f ⟨b, hab.le, le_rfl⟩) / (1 - b)
  let G (x : ℝ) := f (projIcc a b hab.le x) + k * min (x - a) 0 + l * max (x - b) 0
  have hk : 0 < k := div_pos hf₀ ha
  have hl : 0 < l := div_pos (sub_pos.mpr hf₁) (sub_pos.mpr hb)
  have hks : k * a = f ⟨a, le_rfl, hab.le⟩ := div_mul_cancel₀ _ ha.ne'
  have hls : l * (1 - b) = 1 - f ⟨b, hab.le, le_rfl⟩ := div_mul_cancel₀ _ (sub_pos.mpr hb).ne'
  have hGm : StrictMono G := strictMono_joined_tails hab.le hk hl f hm
  have hGc : Continuous G := ((hf.comp continuous_projIcc).add
    (continuous_const.mul ((continuous_id.sub continuous_const).min continuous_const))).add
    (continuous_const.mul ((continuous_id.sub continuous_const).max continuous_const))
  have hG₀ : G 0 = 0 := by
    change f (projIcc a b hab.le 0) + k * min (0 - a) 0 + l * max (0 - b) 0 = 0
    rw [projIcc_of_le_left hab.le ha.le, zero_sub, zero_sub, min_eq_left (neg_nonpos.mpr ha.le),
        max_eq_right (neg_nonpos.mpr (ha.le.trans hab.le)), mul_neg, hks, mul_zero, add_zero, add_neg_cancel]
  have hG₁ : G 1 = 1 := by
    change f (projIcc a b hab.le 1) + k * min (1 - a) 0 + l * max (1 - b) 0 = 1
    rw [projIcc_of_right_le hab.le hb.le, min_eq_right (sub_nonneg.mpr (hab.le.trans hb.le)),
        max_eq_left (sub_nonneg.mpr hb.le), mul_zero, add_zero, hls]
    linarith
  let F (x : unitInterval) : unitInterval :=
    ⟨G x.val, by rw [← hG₀]; exact hGm.monotone x.property.1,
      by rw [← hG₁]; exact hGm.monotone x.property.2⟩
  have hFi : Function.Injective F := fun _ _ h => Subtype.ext (hGm.injective (congrArg Subtype.val h))
  have hFs : Function.Surjective F := by
    intro y
    have hy : y.val ∈ Icc (G 0) (G 1) := by rw [hG₀, hG₁]; exact y.property
    obtain ⟨x, hx, he⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 1 from zero_le_one) hGc.continuousOn hy
    exact ⟨⟨x, hx⟩, Subtype.ext he⟩
  let g := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F ⟨hFi, hFs⟩)
    ((hGc.comp continuous_subtypeVal).subtype_mk _)
  refine ⟨g, Subtype.ext hG₀, Subtype.ext hG₁, fun x => ?_⟩
  change f (projIcc a b hab.le x.val) + k * min (x.val - a) 0 + l * max (x.val - b) 0 = f x
  rw [projIcc_val, min_eq_right (sub_nonneg.mpr x.property.1), max_eq_right (sub_nonpos.mpr x.property.2),
    mul_zero, mul_zero, add_zero, add_zero]

end Bolza.CutMeshPlanarNormalWindowExtension
