/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2EOctagonBelyiSide.DiskModel
public import Bolza.R2EOctagonBelyiSide.SectorCell
public import Bolza.R2EOctagonBelyiSide.SectorMirrorGluing
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Folding the sector along the center–midpoint ray gives the closed model triangle. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.R2EOctagonBelyiSide.SectorFold

open Set Topology
open scoped UpperHalfPlane
open Bolza.R2AOctagonGenerators.MatrixBase (a u)
open Bolza.R2EOctagonBelyiSide.CompactBisectors (modulusSq modulusSq_eq)
open Bolza.R2EOctagonBelyiSide.DiskModel (triangle mem_triangle_frontier_iff)
open Bolza.R2EOctagonBelyiSide.SectorCell (side_span_pos)
open Bolza.R2EOctagonBelyiSide.SectorDistance (horizontal_bound modulusSq_ge_one)
open Bolza.R2EOctagonBelyiSide.SectorMirrorGluing (boundary)
open Bolza.R2EOctagonBelyiSide.SectorReflection (mirror mirror_re mirror_modulusSq)
open Bolza.R2EOctagonBelyiSide.SectorVertices (point_eq_of_modulusSq_re vertex_modulusSq vertex_horizontal)
open Bolza.R2EOctagonBelyiSide.TriangleSector (doubledSector)
open Bolza.R2EOctagonBelyiSide.Vertex (vertex)
open ThinPartNativeHalfspaces (coordinates fromCoordinates coordinates_from)

local notation "span" => u ^ 2 - 1

private theorem a_pos : 0 < a := by unfold a; positivity

private theorem a_times_slope : a * (Real.sqrt 2 - 1) = 1 := by
  unfold a
  linear_combination Bolza.BolzaQuaternionOrder.sqrt2_mul

def fold (z : ℍ) : ℂ := ⟨a * |2 * z.re| / span, (modulusSq z - 1) / span⟩

theorem fold_continuous : Continuous fold := by
  have hx : Continuous (fun z : ℍ => 2 * z.re) := continuous_const.mul UpperHalfPlane.continuous_re
  have hS : Continuous modulusSq := Complex.continuous_normSq.comp UpperHalfPlane.continuous_coe
  exact Complex.equivRealProdCLM.symm.continuous.comp
    (((continuous_const.mul hx.abs).div_const span).prodMk ((hS.sub continuous_const).div_const span))

theorem fold_mem_triangle {z : ℍ} (hz : z ∈ doubledSector) : fold z ∈ triangle := by
  have h := horizontal_bound hz
  rw [abs_mul, abs_of_pos a_pos] at h
  change 0 ≤ a * |2 * z.re| / span ∧ a * |2 * z.re| / span ≤ (modulusSq z - 1) / span ∧
    (modulusSq z - 1) / span ≤ 1
  refine ⟨div_nonneg (mul_nonneg a_pos.le (abs_nonneg _)) side_span_pos.le,
    (div_le_div_iff_of_pos_right side_span_pos).mpr h, ?_⟩
  exact (div_le_iff₀ side_span_pos).mpr (by simpa only [one_mul] using sub_le_sub_right hz.2 1)

@[simp] theorem fold_mirror (z : ℍ) : fold (mirror z) = fold z := by
  apply Complex.ext <;> simp [fold, mirror_re, mirror_modulusSq]

theorem fold_eq_iff (z w : ℍ) : fold z = fold w ↔ z = w ∨ mirror z = w := by
  constructor
  · intro he
    have hx := congrArg Complex.re he
    have hy := congrArg Complex.im he
    change a * |2 * z.re| / span = a * |2 * w.re| / span at hx
    change (modulusSq z - 1) / span = (modulusSq w - 1) / span at hy
    have hy' := (div_left_inj' side_span_pos.ne').mp hy
    have hmod : modulusSq z = modulusSq w := by linarith only [hy']
    have hx' := mul_left_cancel₀ a_pos.ne' ((div_left_inj' side_span_pos.ne').mp hx)
    have hsq := congrArg (fun t : ℝ => t ^ 2) hx'
    change |2 * z.re| ^ 2 = |2 * w.re| ^ 2 at hsq
    rw [sq_abs, sq_abs] at hsq
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hh | hh
    · exact Or.inl (point_eq_of_modulusSq_re hmod (by linarith only [hh]))
    · exact Or.inr (point_eq_of_modulusSq_re ((mirror_modulusSq z).trans hmod) (by
        rw [mirror_re]
        linarith only [hh]))
  · rintro (rfl | h)
    · rfl
    · rw [← h, fold_mirror]

private theorem fold_re_eq_zero (z : ℍ) : (fold z).re = 0 ↔ z.re = 0 := by
  change a * |2 * z.re| / span = 0 ↔ z.re = 0
  rw [div_eq_iff side_span_pos.ne', zero_mul]
  constructor
  · intro he
    have h := abs_eq_zero.mp ((mul_eq_zero.mp he).resolve_left a_pos.ne')
    linarith only [h]
  · intro he
    simp [he]

private theorem fold_re_eq_im (z : ℍ) :
    (fold z).re = (fold z).im ↔ |2 * z.re| = (Real.sqrt 2 - 1) * (modulusSq z - 1) := by
  change a * |2 * z.re| / span = (modulusSq z - 1) / span ↔ _
  have hc : a * ((Real.sqrt 2 - 1) * (modulusSq z - 1)) = modulusSq z - 1 := by
    rw [← mul_assoc, a_times_slope, one_mul]
  rw [div_left_inj' side_span_pos.ne']
  exact ⟨fun h => mul_left_cancel₀ a_pos.ne' (h.trans hc.symm),
    fun h => (congrArg (fun x : ℝ => a * x) h).trans hc⟩

private theorem fold_im_eq_one (z : ℍ) : (fold z).im = 1 ↔ modulusSq z = u ^ 2 := by
  change (modulusSq z - 1) / span = 1 ↔ _
  rw [div_eq_iff side_span_pos.ne', one_mul]
  constructor <;> intro h <;> linarith only [h]

theorem fold_frontier_iff {z : ℍ} (hz : z ∈ doubledSector) :
    fold z ∈ frontier triangle ↔ z.re = 0 ∨ boundary z := by
  rw [mem_triangle_frontier_iff (fold_mem_triangle hz), fold_re_eq_zero, fold_re_eq_im,
    fold_im_eq_one] <;> rfl

private def sideWidth : ℝ := span / (2 * a)

private theorem width_pos : 0 < sideWidth := div_pos side_span_pos (mul_pos (by norm_num) a_pos)

private theorem width_scale : 2 * a * sideWidth = span := by
  rw [sideWidth, mul_comm, div_mul_cancel₀ _ (mul_ne_zero (by norm_num) a_pos.ne')]

private theorem width_sq_lt : sideWidth ^ 2 < u ^ 2 := by
  have he : sideWidth = -vertex.re := by
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) a_pos.ne')
    linear_combination width_scale + vertex_horizontal
  rw [he, neg_sq]
  have hv := vertex_modulusSq
  rw [modulusSq_eq] at hv
  linarith only [hv, sq_pos_of_pos vertex.im_pos]

private theorem unfolded_point_admitted {p : ℂ} (hp : p ∈ triangle) :
    (sideWidth * p.re) ^ 2 < 1 + span * p.im := by
  have hi := hp.1.trans hp.2.1
  have hre2 := (sq_le_sq₀ hp.1 hi).mpr hp.2.1
  have him2 : p.im ^ 2 ≤ p.im := by
    simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left hp.2.2 hi
  have hsq : (sideWidth * p.re) ^ 2 ≤ sideWidth ^ 2 * p.im := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (hre2.trans him2) (sq_nonneg _)
  by_cases h0 : p.im = 0
  · exact hsq.trans_lt (by rw [h0]; norm_num)
  · calc
      _ ≤ sideWidth ^ 2 * p.im := hsq
      _ < u ^ 2 * p.im :=
        mul_lt_mul_of_pos_right width_sq_lt (lt_of_le_of_ne hi (fun he => h0 he.symm))
      _ ≤ _ := by linarith only [hp.2.2]

theorem fold_surjective_positive (p : triangle) :
    ∃ z ∈ doubledSector, 0 ≤ z.re ∧ fold z = (p : ℂ) := by
  let c := (p : ℂ)
  have hc : c ∈ triangle := p.property
  let P : ℝ × ℝ := (sideWidth * c.re, 1 + span * c.im)
  let z := fromCoordinates P (unfolded_point_admitted hc)
  have hcoord : coordinates z = P := coordinates_from _ _
  have hx : z.re = sideWidth * c.re := congrArg Prod.fst hcoord
  have hy : modulusSq z = 1 + span * c.im := (modulusSq_eq z).trans (congrArg Prod.snd hcoord)
  have hR : 0 ≤ z.re := by
    rw [hx]
    exact mul_nonneg width_pos.le hc.1
  have hA : a * |2 * z.re| = span * c.re := by
    rw [abs_of_nonneg (mul_nonneg (by norm_num) hR), hx]
    linear_combination c.re * width_scale
  have hB : a * ((Real.sqrt 2 - 1) * (modulusSq z - 1)) = span * c.im := by
    rw [← mul_assoc, a_times_slope, one_mul, hy]
    ring
  have hz : z ∈ doubledSector := by
    constructor
    · have hm := mul_le_mul_of_nonneg_left hc.2.1 side_span_pos.le
      exact (mul_le_mul_iff_of_pos_left a_pos).mp (by rwa [hA, hB])
    · rw [hy]
      linarith only [mul_le_mul_of_nonneg_left hc.2.2 side_span_pos.le]
  refine ⟨z, hz, hR, Complex.ext ?_ ?_⟩
  · change a * |2 * z.re| / span = c.re
    rw [hA, mul_comm, mul_div_cancel_right₀ _ side_span_pos.ne']
  · change (modulusSq z - 1) / span = c.im
    rw [hy, show 1 + span * c.im - 1 = c.im * span by ring,
      mul_div_cancel_right₀ _ side_span_pos.ne']

end Bolza.R2EOctagonBelyiSide.SectorFold
