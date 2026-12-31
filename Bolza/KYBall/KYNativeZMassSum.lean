/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZMassExport
import Bolza.KYBall.KYNativeZTotalQuadrature
import Bolza.KYBall.KYNativeZRuleBudget
import Bolza.KYBall.KleinDiskCoframe
import Bolza.KYBall.OctagonTrialColumns

/-! Exact finite-sum bounds for the mass table. The ordered
Legendre rules supply both sets of weight bounds. Sample enclosure for the
physical integrand remains a hypothesis. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.KYNativeZMassSum

open Set
open scoped BigOperators
open ThinPartFermi (Plane)
open ThinPartVertexGaussTensor (affine tensorRule tensorRule_sum)
open ThinPartVertexLegendreRoots (nodes ordinary_rule)
open ThinPartVertexLegendreQuadrature (weight)
open KYLegendreDyadicRows (radius)
open KYLegendreLiteralSymmetry (Fits Ordered lower upper)
open KYLegendreOrderedRule (tensorRule_perm)
open KYNativeZMassExport

abbrev Samples := Fin 23 → Fin 11 → ℚ

private def translate (z : ℂ) : ℂ :=
  let v : ℂ := ((Real.sqrt (Real.sqrt 2 - 1) : ℝ) : ℂ)
  (z - v) / (1 - v * z)

private def turn (z : ℂ) : ℂ := ((Real.sqrt 2 / 2 : ℝ) : ℂ) * (1 - Complex.I) * z

private def diskTrial (z : ℂ) : ℝ :=
  OctagonTrialColumns.trialZ (KleinDiskCoframe.diskToKlein z)

/-- The mass row `m2` is the average of the three literal unnormalized trial
squares, multiplied by the area density for 96 copies. -/
def massIntegrand (C : ℝ) (p : Plane) : ℝ :=
  let z := KYNativeZChart.disk C p.1 p.2
  96 * KYNativeZArea.density C p.1 p.2 *
    ((diskTrial (translate z)) ^ 2 + (diskTrial (translate (turn z))) ^ 2 +
      (diskTrial z) ^ 2) / 3

def nodeBox (i : Fin 23) (j : Fin 11) : Set Plane :=
  Icc ((boxes23 i).nodeLo : ℝ) ((boxes23 i).nodeHi : ℝ) ×ˢ
    Icc ((boxes11 j).nodeLo : ℝ) ((boxes11 j).nodeHi : ℝ)

/-- Physical intervals for the actual integrand on all the original node boxes. -/
def ValuesEnclosed (C : ℝ) (lo hi : Samples) : Prop :=
  ∀ i j, ∀ p ∈ nodeBox i j, massIntegrand C p ∈ Icc (lo i j : ℝ) (hi i j : ℝ)

/-- Sample enclosure at the leftmost q and t nodes. -/
theorem first_value_required (C : ℝ) (lo hi : Samples) (h : ValuesEnclosed C lo hi) :
    ∀ p ∈ nodeBox 0 0, massIntegrand C p ∈ Icc (lo 0 0 : ℝ) (hi 0 0 : ℝ) :=
  h 0 0

private theorem node_of_inclusion {e : Box} {r : KYLegendreDyadicRows.Row} {x : ℝ}
    (h : IncludesNode e r) (hx : x ∈ Ioo (lower r) (upper r)) :
    affine 0 1 x ∈ Icc (e.nodeLo : ℝ) (e.nodeHi : ℝ) := by
  have hl : (e.a : ℝ) * 2 ^ 32 ≤ (r.c : ℝ) - 1 := by exact_mod_cast h.1
  have hu : (r.c : ℝ) + 1 ≤ (e.b : ℝ) * 2 ^ 32 := by exact_mod_cast h.2
  have hD : (0 : ℝ) < (KYNativeZMassExport.rootDen : ℝ) := by
    norm_num [KYNativeZMassExport.rootDen]
  have hR : (0 : ℝ) < (KYLegendreDyadicRows.rootDen : ℝ) := by
    norm_num [KYLegendreDyadicRows.rootDen]
  have hscale : (KYLegendreDyadicRows.rootDen : ℝ) =
      2 ^ 32 * (KYNativeZMassExport.rootDen : ℝ) := by
    norm_num [KYLegendreDyadicRows.rootDen, KYNativeZMassExport.rootDen]
  have shift (a : ℤ) :
      (a : ℝ) / (KYNativeZMassExport.rootDen : ℝ) =
        (a : ℝ) * 2 ^ 32 / (KYLegendreDyadicRows.rootDen : ℝ) := by
    rw [hscale]
    field_simp [hD.ne'] <;> ring
  have hc (a : ℤ) : ((r.center : ℝ) + (a : ℝ) * (radius : ℝ)) =
      ((r.c : ℝ) + (a : ℝ)) / (KYLegendreDyadicRows.rootDen : ℝ) := by
    simp only [KYLegendreDyadicRows.Row.center, KYLegendreDyadicRows.radius,
      Rat.cast_div, Rat.cast_intCast, Rat.cast_one, ← mul_div_assoc, mul_one, add_div]
  have hlow : (e.a : ℝ) / (KYNativeZMassExport.rootDen : ℝ) ≤ lower r := by
    rw [shift, lower, sub_eq_add_neg,
      show - (KYLegendreDyadicRows.radius : ℝ) = ((-1 : ℤ) : ℝ) *
        (KYLegendreDyadicRows.radius : ℝ) by norm_num, hc]
    exact div_le_div_of_nonneg_right (by simpa only [Int.cast_neg, Int.cast_one, ← sub_eq_add_neg]
      using hl) hR.le
  have hhigh : upper r ≤ (e.b : ℝ) / (KYNativeZMassExport.rootDen : ℝ) := by
    rw [shift, upper, show (KYLegendreDyadicRows.radius : ℝ) = ((1 : ℤ) : ℝ) *
      (KYLegendreDyadicRows.radius : ℝ) by norm_num, hc]
    exact div_le_div_of_nonneg_right (by simpa only [Int.cast_one] using hu) hR.le
  have hLo := hlow.trans hx.1.le
  have hHi := hx.2.le.trans hhigh
  simp only [Box.nodeLo, Box.nodeHi, Rat.cast_div, Rat.cast_mul, Rat.cast_add, Rat.cast_intCast,
    Rat.cast_ofNat, Int.cast_add, affine, sub_zero, zero_add, mem_Icc]
  have hnorm (a : ℤ) : ((KYNativeZMassExport.rootDen : ℝ) + (a : ℝ)) /
      (2 * (KYNativeZMassExport.rootDen : ℝ)) =
        (1 / 2 : ℝ) * ((a : ℝ) / (KYNativeZMassExport.rootDen : ℝ)) + 1 / 2 := by
    field_simp [hD.ne'] <;> ring
  rw [hnorm e.a, hnorm e.b]
  constructor <;> linarith only [hLo, hHi]

def physicalWeight (n : ℕ) (σ : Equiv.Perm (Fin n)) (i : Fin n) : ℝ :=
  weight n (nodes n) (σ i) / 2

/-- The ordered rule provides its own weight enclosure on [0,1]. -/
theorem ordered_weight_mem (n : ℕ) (rows : Fin n → KYLegendreDyadicRows.Row)
    (σ : Equiv.Perm (Fin n)) (h : Ordered n rows σ) (i : Fin n) :
    physicalWeight n σ i ∈ Icc (physicalWeightLo (rows i) : ℝ)
      (physicalWeightHi (rows i) : ℝ) := by
  have hL := div_le_div_of_nonneg_right (h.1 i).2.1 (by norm_num : (0 : ℝ) ≤ 2)
  have hU := div_le_div_of_nonneg_right (h.1 i).2.2 (by norm_num : (0 : ℝ) ≤ 2)
  simpa only [physicalWeightLo, physicalWeightHi, Rat.cast_div, Rat.cast_ofNat,
    physicalWeight, mem_Icc] using And.intro hL hU

private def prodLo (i : Fin 23) (j : Fin 11) : ℚ :=
  max 0 (physicalWeightLo (KYLegendreLiteral23Data.rows i)) *
    max 0 (physicalWeightLo (KYLegendreLiteral11.rows j))

private def prodHi (i : Fin 23) (j : Fin 11) : ℚ :=
  physicalWeightHi (KYLegendreLiteral23Data.rows i) *
    physicalWeightHi (KYLegendreLiteral11.rows j)

def contribLo (i : Fin 23) (j : Fin 11) (a : ℚ) : ℚ :=
  min (prodLo i j * a) (prodHi i j * a)

def contribHi (i : Fin 23) (j : Fin 11) (b : ℚ) : ℚ :=
  max (prodLo i j * b) (prodHi i j * b)

/-- Exact endpoint arithmetic required to attach each exported subtotal
to the individual sample intervals. -/
def PartialBounds (lo hi : Samples) : Prop :=
  ∀ i, partialLo i ≤ (∑ j, contribLo i j (lo i j)) ∧
    (∑ j, contribHi i j (hi i j)) ≤ partialHi i

/-- The literal sample endpoints satisfy all 23 subtotal inequalities. -/
theorem sample_partial_bounds : PartialBounds sampleLo sampleHi := by
  intro i
  fin_cases i <;> decide +kernel

private theorem scale_mem {w wl wu x lo hi : ℝ} (hw₀ : 0 ≤ w)
    (hw : w ∈ Icc wl wu) (hx : x ∈ Icc lo hi) :
    w * x ∈ Icc (min (wl * lo) (wu * lo)) (max (wl * hi) (wu * hi)) := by
  constructor
  · apply le_trans _ (mul_le_mul_of_nonneg_left hx.1 hw₀)
    rcases le_or_gt 0 lo with hl | hl
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right hw.1 hl)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right hw.2 hl.le)
  · apply (mul_le_mul_of_nonneg_left hx.2 hw₀).trans
    rcases le_or_gt 0 hi with hh | hh
    · exact (mul_le_mul_of_nonneg_right hw.2 hh).trans (le_max_right _ _)
    · exact (mul_le_mul_of_nonpos_right hw.1 hh.le).trans (le_max_left _ _)

private theorem contribution (C : ℝ) (σ : Equiv.Perm (Fin 23)) (τ : Equiv.Perm (Fin 11))
    (hσ : Ordered 23 KYLegendreLiteral23Data.rows σ) (hτ : Ordered 11 KYLegendreLiteral11.rows τ)
    (lo hi : Samples) (hv : ValuesEnclosed C lo hi)
    (i : Fin 23) (j : Fin 11) :
    physicalWeight 23 σ i * physicalWeight 11 τ j * massIntegrand C
      (affine 0 1 (nodes 23 (σ i)), affine 0 1 (nodes 11 (τ j))) ∈
        Icc (contribLo i j (lo i j) : ℝ) (contribHi i j (hi i j) : ℝ) := by
  have hp (i : Fin 23) : 0 ≤ physicalWeight 23 σ i :=
    div_nonneg ((ordinary_rule 23 (by norm_num)).1 (σ i)).le (by norm_num)
  have hq (j : Fin 11) : 0 ≤ physicalWeight 11 τ j :=
    div_nonneg ((ordinary_rule 11 (by norm_num)).1 (τ j)).le (by norm_num)
  have h1 := ordered_weight_mem 23 _ σ hσ i
  have h2 := ordered_weight_mem 11 _ τ hτ j
  have hprod : physicalWeight 23 σ i * physicalWeight 11 τ j ∈
      Icc (prodLo i j : ℝ) (prodHi i j : ℝ) := by
    simp only [prodLo, prodHi, Rat.cast_mul, Rat.cast_max, Rat.cast_zero, mem_Icc]
    exact ⟨mul_le_mul (max_le (hp i) h1.1) (max_le (hq j) h2.1) (le_max_left _ _) (hp i),
      mul_le_mul h1.2 h2.2 (hq j) ((hp i).trans h1.2)⟩
  have hnode : (affine 0 1 (nodes 23 (σ i)), affine 0 1 (nodes 11 (τ j))) ∈ nodeBox i j :=
    ⟨node_of_inclusion (nodes23_included i) (hσ.1 i).1,
      node_of_inclusion (nodes11_included j) (hτ.1 j).1⟩
  have hs := hv i j _ hnode
  simpa only [contribLo, contribHi, Rat.cast_min, Rat.cast_max, Rat.cast_mul] using
    scale_mem (mul_nonneg (hp i) (hq j)) hprod hs

def exactSum (C : ℝ) : ℝ :=
  tensorRule (massIntegrand C) 0 1 0 1 23 11 (nodes 23) (weight 23 (nodes 23))
    (nodes 11) (weight 11 (nodes 11))

private theorem exactSum_eq (C : ℝ) (σ : Equiv.Perm (Fin 23)) (τ : Equiv.Perm (Fin 11)) :
    exactSum C = ∑ i, ∑ j, physicalWeight 23 σ i * physicalWeight 11 τ j *
      massIntegrand C (affine 0 1 (nodes 23 (σ i)), affine 0 1 (nodes 11 (τ j))) := by
  unfold exactSum
  rw [← tensorRule_perm (massIntegrand C) 0 1 0 1
    (nodes 23) (weight 23 (nodes 23)) (nodes 11) (weight 11 (nodes 11)) σ τ, tensorRule_sum]
  simp only [sub_zero, Finset.mul_sum, physicalWeight]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The exported 64-bit subtotals enclose the exact mass quadrature once
the physical sample intervals are attached. -/
theorem exactSum_mem (C : ℝ) (σ : Equiv.Perm (Fin 23)) (τ : Equiv.Perm (Fin 11))
    (hσ : Ordered 23 KYLegendreLiteral23Data.rows σ) (hτ : Ordered 11 KYLegendreLiteral11.rows τ)
    (lo hi : Samples) (hv : ValuesEnclosed C lo hi)
    (hb : PartialBounds lo hi) : exactSum C ∈ Icc (totalLo : ℝ) (totalHi : ℝ) := by
  have hlo (i : Fin 23) : (partialLo i : ℝ) ≤
      ∑ j, (contribLo i j (lo i j) : ℝ) := by exact_mod_cast (hb i).1
  have hhi (i : Fin 23) : (∑ j, (contribHi i j (hi i j) : ℝ)) ≤
      (partialHi i : ℝ) := by exact_mod_cast (hb i).2
  have h₁ : (∑ i, (partialLo i : ℝ)) = (totalLo : ℝ) := by
    simp only [partialLo, totalLo, Rat.cast_div, Rat.cast_intCast, ← Finset.sum_div,
      ← Int.cast_sum, partial_totals.1]
  have h₂ : (∑ i, (partialHi i : ℝ)) = (totalHi : ℝ) := by
    simp only [partialHi, totalHi, Rat.cast_div, Rat.cast_intCast, ← Finset.sum_div,
      ← Int.cast_sum, partial_totals.2]
  rw [exactSum_eq C σ τ, ← h₁, ← h₂]
  exact ⟨Finset.sum_le_sum fun i _ => (hlo i).trans (Finset.sum_le_sum fun j _ =>
      (contribution C σ τ hσ hτ lo hi hv i j).1),
    Finset.sum_le_sum fun i _ => (Finset.sum_le_sum fun j _ =>
      (contribution C σ τ hσ hτ lo hi hv i j).2).trans (hhi i)⟩

def qOrder : Equiv.Perm (Fin 23) := Classical.choose KYLegendreLiteral23.ordered

def tOrder : Equiv.Perm (Fin 11) := Classical.choose KYLegendreLiteral11.ordered

/-- The checked ordered rules and exact subtotal arithmetic enclose the
mass sum given the physical evaluation of the literal samples. -/
theorem exactSum_mem_of_export (C : ℝ) (hv : ValuesEnclosed C sampleLo sampleHi) :
    exactSum C ∈ Icc (totalLo : ℝ) (totalHi : ℝ) :=
  exactSum_mem C qOrder tOrder (Classical.choose_spec KYLegendreLiteral23.ordered)
    (Classical.choose_spec KYLegendreLiteral11.ordered) sampleLo sampleHi hv sample_partial_bounds

/-- The exported interval and the admitted mass rule budget give the raw
mass tolerance used by KYNativeZRowArithmetic. The native-to-square rule
error is supplied by KYNativeZTotalQuadrature.total_integral_error. -/
theorem mass_tolerance {mass C : ℝ}
    (hRule : |mass - exactSum C| ≤ KYNativeZQuadrature.sliceError 23 2 3573 +
      KYNativeZQuadrature.sliceError 11 3 352.5)
    (hSum : exactSum C ∈ Icc (totalLo : ℝ) (totalHi : ℝ)) :
    |mass - 2.796507| ≤ 0.0000500272 := by
  apply KYNativeZRuleBudget.raw_deviation hRule _ KYNativeZRuleBudget.rule_budgets.2.1
  rw [abs_le]
  have hlo : (2.796507 : ℝ) - 1 / 20000 ≤ (totalLo : ℝ) := by
    norm_num [totalLo, total, KYNativeZMassExport.rootDen]
  have hhi : (totalHi : ℝ) ≤ (2.796507 : ℝ) + 1 / 20000 := by
    norm_num [totalHi, total, KYNativeZMassExport.rootDen]
  exact ⟨by linarith only [hlo, hSum.1], by linarith only [hhi, hSum.2]⟩

/-- Attach the analytic rule error using the same 96-copy integrand. The
native integral identity is the output of total_integral once the physical
pullback agreement is supplied. -/
theorem mass_sq_tolerance {m C : ℝ}
    (hMass : m ^ 2 = ThinPartVertexGaussTensor.tensorIntegral (massIntegrand C) 0 1 0 1)
    (hg : ContinuousOn (massIntegrand C) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (Sq : ∀ t ∈ Icc (0 : ℝ) 1,
      KYNativeZQuadrature.Slice (fun q => massIntegrand C (q, t)) 2 3573)
    (St : ∀ q ∈ Icc (0 : ℝ) 1,
      KYNativeZQuadrature.Slice (fun t => massIntegrand C (q, t)) 3 352.5)
    (hSum : exactSum C ∈ Icc (totalLo : ℝ) (totalHi : ℝ)) :
    |m ^ 2 - 2.796507| ≤ 0.0000500272 := by
  apply mass_tolerance _ hSum
  rw [hMass]
  exact KYNativeZTotalQuadrature.gauss_23_11_at_three (massIntegrand C) hg
    (by norm_num) (by norm_num) Sq St

end Bolza.KYBall.KYNativeZMassSum
