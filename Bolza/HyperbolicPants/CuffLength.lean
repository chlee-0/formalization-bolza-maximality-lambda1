/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperbolicPants.CuffPath
public import Mathlib.Topology.EMetricSpace.BoundedVariation

@[expose] public section
noncomputable section

namespace Bolza.HyperbolicPants.CuffLength
open Set
open scoped ENNReal BigOperators
open HyperbolicPolygons.Hexagon Gluing CuffPath

theorem cuff_dist_left (H : RightAngledHexagon) (i : Fin 3) {t u : unitInterval}
    (ht : (t : ℝ) ≤ 1 / 2) (hu : (u : ℝ) ≤ 1 / 2) :
    dist (cuff H i t) (cuff H i u) = 2 * H.length (cuffIndex i) * |(t : ℝ) - u| := by
  rw [cuff_apply_left H i t ht, cuff_apply_left H i u hu, leftHalf_dist]
  change H.length (cuffIndex i) * |2 * (t : ℝ) - 2 * (u : ℝ)| = _
  rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  ring

theorem cuff_dist_right (H : RightAngledHexagon) (i : Fin 3) {t u : unitInterval}
    (ht : 1 / 2 ≤ (t : ℝ)) (hu : 1 / 2 ≤ (u : ℝ)) :
    dist (cuff H i t) (cuff H i u) = 2 * H.length (cuffIndex i) * |(t : ℝ) - u| := by
  rw [cuff_apply_right H i t ht, cuff_apply_right H i u hu, rightHalf_dist]
  change H.length (cuffIndex i) * |(2 * (t : ℝ) - 1) - (2 * (u : ℝ) - 1)| = _
  rw [show (2 * (t : ℝ) - 1) - (2 * (u : ℝ) - 1) = 2 * ((t : ℝ) - u) by ring,
    abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  ring

private theorem interval_variation {X : Type*} [MetricSpace X] (f : unitInterval → X)
    (k : ℝ) (hk : 0 ≤ k) (a b : unitInterval)
    (h : ∀ t ∈ Icc a b, ∀ u ∈ Icc a b, dist (f t) (f u) = k * |(t : ℝ) - u|) :
    eVariationOn f (Icc a b) = ENNReal.ofReal (k * ((b : ℝ) - a)) := by
  let g : unitInterval → ℝ := fun t => k * (t : ℝ)
  have hm : Monotone g := fun t u htu => mul_le_mul_of_nonneg_left htu hk
  calc
    eVariationOn f (Icc a b) = eVariationOn g (Icc a b) := by
      unfold eVariationOn
      apply iSup_congr
      intro p
      apply Finset.sum_congr rfl
      intro j _
      rw [edist_dist, edist_dist, h _ (p.2.property.2 _) _ (p.2.property.2 _)]
      congr 1
      rw [Real.dist_eq]
      change k * |(p.2.val (j + 1) : ℝ) - (p.2.val j : ℝ)| =
        |k * (p.2.val (j + 1) : ℝ) - k * (p.2.val j : ℝ)|
      rw [← mul_sub, abs_mul, abs_of_nonneg hk]
    _ = ENNReal.ofReal (k * ((b : ℝ) - a)) := by
      have hm' : MonotoneOn g (univ : Set unitInterval) := hm.monotoneOn univ
      have he := hm'.eVariationOn_eq (mem_univ a) (mem_univ b)
      simpa only [univ_inter, g, mul_sub] using he

/-- The actual metric length of the standard closed cuff. -/
theorem cuff_variation (H : RightAngledHexagon) (i : Fin 3) :
    eVariationOn (cuff H i : unitInterval → Pants H) univ =
      ENNReal.ofReal (2 * H.length (cuffIndex i)) := by
  let halfTime : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  have hk : 0 ≤ 2 * H.length (cuffIndex i) :=
    mul_nonneg (by norm_num) (H.length_pos (cuffIndex i)).le
  have hsplit := eVariationOn.Icc_add_Icc
    (cuff H i : unitInterval → Pants H) (s := univ)
      (show (0 : unitInterval) ≤ halfTime by exact halfTime.property.1)
      (show halfTime ≤ (1 : unitInterval) by exact halfTime.property.2)
      (mem_univ halfTime)
  simp only [univ_inter, ← unitInterval.univ_eq_Icc] at hsplit
  have hleft := interval_variation (cuff H i : unitInterval → Pants H) _ hk 0 halfTime
    (fun _ ht _ hu => cuff_dist_left H i ht.2 hu.2)
  have hright := interval_variation (cuff H i : unitInterval → Pants H) _ hk halfTime 1
    (fun _ ht _ hu => cuff_dist_right H i ht.1 hu.1)
  rw [← hsplit, hleft, hright]
  change ENNReal.ofReal (2 * H.length (cuffIndex i) * (1 / 2 - 0)) +
    ENNReal.ofReal (2 * H.length (cuffIndex i) * (1 - 1 / 2)) = _
  rw [← ENNReal.ofReal_add (mul_nonneg hk (by norm_num)) (mul_nonneg hk (by norm_num))]
  congr 1
  ring

end Bolza.HyperbolicPants.CuffLength
