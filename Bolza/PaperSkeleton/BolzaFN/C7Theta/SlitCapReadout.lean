/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitCapInterior
import Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitBankInversion
import Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitStrictBank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitCapReadout

open Set Complex
open BranchMarks (quotientMap)
open SlitSphericalCaps (height)
open SlitIndexedCap (chart chart_height)
open SlitLocalRadicand (offset offset_pos denominator_ne_zero localX)
open SlitLocalCapFormula (radiusSq radiusSq_bounds local_mem_cap)
open SlitLocalCapChart (disk disk_subset_unit)
open SlitQuadraticCover (point)
open SlitQuadraticSegment (angle angle_normSq radius_mul_angle)
open SlitRadialGap (gap gap_nonneg)
open SlitCapRadial (capGap capGap_pos normSq_point_le_iff)
open SlitCapPolar (outerBank outerBankChart bound)
open SlitBankInversion (bankMap inverse_quotient)

private theorem capGap_le_iff {r R : ℝ} (hr : 1 ≤ r) (hR : offset ^ 2 < R)
    {u : ℂ} (hu : normSq u = 1) :
    capGap offset R u ≤ gap r ↔ R ≤ normSq (point (offset : ℂ) ((r : ℂ) * u)).1 := by
  have hb := capGap_pos offset_pos hR hu
  have hroot : 0 < Real.sqrt (R / offset ^ 2 - u.re ^ 2) := by
    unfold capGap at hb
    linarith only [hb]
  have hB : capGap offset R u ^ 2 = 4 * (R / offset ^ 2 - u.re ^ 2) := by
    rw [capGap, mul_pow, Real.sq_sqrt (Real.sqrt_pos.mp hroot).le,
      show (2 : ℝ) ^ 2 = 4 by norm_num]
  rw [← sq_le_sq₀ hb.le (gap_nonneg hr), hB,
    SlitQuadraticRadius.normSq_point_first offset r (zero_lt_one.trans_le hr).ne' hu]
  change 4 * (R / offset ^ 2 - u.re ^ 2) ≤ (gap r) ^ 2 ↔
    R ≤ offset ^ 2 * (u.re ^ 2 + (gap r / 2) ^ 2)
  have hdiv : R / offset ^ 2 ≤ u.re ^ 2 + (gap r / 2) ^ 2 ↔
      R ≤ offset ^ 2 * (u.re ^ 2 + (gap r / 2) ^ 2) := by
    rw [div_le_iff₀ (sq_pos_of_pos offset_pos), mul_comm (u.re ^ 2 + (gap r / 2) ^ 2)]
  rw [← hdiv]
  constructor <;> intro h <;> nlinarith only [h]

private theorem bank_height_formula {D : ℝ} (hD : 3 / 4 ≤ D) (h₁ : D < 1)
    (i : Fin 3) (k : Bool) (w : outerBank D) :
    height i (quotientMap (bankMap hD h₁ i k w)) =
      height 0 (SphereMarking.lineHomeomorph (localX (point (offset : ℂ) w.val.val.val).1 : OnePoint ℂ)) := by
  have hx := chart_height hD h₁ i w.val
  have hq := SlitLocalCoverChart.parameterChart_quotient hD h₁ w.val
  cases k
  · exact hx.trans (congrArg (height 0) hq)
  · exact (congrArg (height i) (inverse_quotient hD h₁ i w.val)).trans
      (hx.trans (congrArg (height 0) hq))

private theorem level_iff_radial_le {D d : ℝ} (hD : 3 / 4 ≤ D) (h₁ : D < 1)
    (hd : 0 < d) (hd₁ : d < 1) (i : Fin 3) (k : Bool) (w : outerBank D) :
    d ≤ height i (quotientMap (bankMap hD h₁ i k w)) ↔
      gap ‖w.val.val.val‖ ≤ capGap offset (radiusSq d) (angle w.val.val.val) := by
  have h₀ : 0 < D := (by norm_num : (0 : ℝ) < 3 / 4).trans_le hD
  have hden := denominator_ne_zero (disk_subset_unit h₀ h₁ w.val.property)
  rw [bank_height_formula hD h₁ i k w]
  change SphereMarking.lineHomeomorph (localX (point (offset : ℂ) w.val.val.val).1 : OnePoint ℂ)
      ∈ SlitSphericalCaps.cap d 0 ↔ _
  rw [local_mem_cap _ hden hd.le]
  have hr := normSq_point_le_iff offset_pos w.property (radiusSq_bounds hd hd₁).1
    (angle_normSq w.val.val.property)
  rw [radius_mul_angle w.val.val.property] at hr
  exact hr

private theorem radial_le_level {D d : ℝ} (hD : 3 / 4 ≤ D) (h₁ : D < 1)
    (hd : 0 < d) (hd₁ : d < 1) (i : Fin 3) (k : Bool) (w : outerBank D) :
    height i (quotientMap (bankMap hD h₁ i k w)) ≤ d ↔
      capGap offset (radiusSq d) (angle w.val.val.val) ≤ gap ‖w.val.val.val‖ := by
  have h₀ : 0 < D := (by norm_num : (0 : ℝ) < 3 / 4).trans_le hD
  have hden := denominator_ne_zero (disk_subset_unit h₀ h₁ w.val.property)
  rw [bank_height_formula hD h₁ i k w, SlitCapInterior.local_height_le_iff hd hden]
  have hr := capGap_le_iff w.property (radiusSq_bounds hd hd₁).1
    (angle_normSq w.val.val.property)
  rw [radius_mul_angle w.val.val.property] at hr
  exact hr.symm

/-- A lower bound on cap height is an upper bound on radial gap. -/
theorem height_ge_iff {D d : ℝ} (hD : 3 / 4 ≤ D) (h₁ : D < 1)
    (hd : 0 < d) (hd₁ : d < 1) (i : Fin 3) (k : Bool) (w : outerBank D) :
    let p := outerBankChart ((by norm_num : (0 : ℝ) < 3 / 4).trans_le hD) h₁ w
    d ≤ height i (quotientMap (bankMap hD h₁ i k w)) ↔ p.val.2 ≤ bound d p.val.1 := by
  intro p
  have h := SlitStrictBank.outerBankChart_val ((by norm_num : (0 : ℝ) < 3 / 4).trans_le hD) h₁ w
  change _ ↔ p.val.2 ≤ capGap offset (radiusSq d) p.val.1.val
  rw [h.1, h.2]
  exact level_iff_radial_le hD h₁ hd hd₁ i k w

/-- An upper bound on cap height is a lower bound on radial gap. -/
theorem height_le_iff {D d : ℝ} (hD : 3 / 4 ≤ D) (h₁ : D < 1)
    (hd : 0 < d) (hd₁ : d < 1) (i : Fin 3) (k : Bool) (w : outerBank D) :
    let p := outerBankChart ((by norm_num : (0 : ℝ) < 3 / 4).trans_le hD) h₁ w
    height i (quotientMap (bankMap hD h₁ i k w)) ≤ d ↔ bound d p.val.1 ≤ p.val.2 := by
  intro p
  have h := SlitStrictBank.outerBankChart_val ((by norm_num : (0 : ℝ) < 3 / 4).trans_le hD) h₁ w
  change _ ↔ capGap offset (radiusSq d) p.val.1.val ≤ p.val.2
  rw [h.1, h.2]
  exact radial_le_level hD h₁ hd hd₁ i k w

end Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitCapReadout
