/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZNineRowsSound
import Bolza.KYBall.KYNativeZNineValueTrace
import Bolza.KYBall.KYNativeZSumTable
import Bolza.KYBall.KYNativeZN2FiniteSum

/-! From the 253 node checks of `nineBox` to the seven Gauss sums F2, alpha, SG, SF, U2, RU2, Q1 with their tolerances.
The functions are the real parts of the complex rows of the rule error.
The proof consumes the checked sample tables as explicit inputs. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.KYNativeZNineSums

open Complex Set
open scoped BigOperators
open ThinPartFermi (Plane)
open S33PsiIntervalArithmetic (Interval)
open ThinPartVertexLegendreRoots (nodes)
open ThinPartVertexLegendreQuadrature (weight)
open ThinPartVertexGaussTensor (tensorRule)
open KYNativeZMassSum (nodeBox contribLo contribHi)
open KYNativeZMassBox (qBox tBox scaleBox)
open KYNativeZNineBox (nineBox fiveSide nineSide inside inside_contains)
open KYNativeZNineRowsSound (nodeValues nineBox_contains fieldFactor_real)
open KYNativeZDerivativeChart (sg ru2 q1 alpha)
open KYNativeZNineValueAnalytic (f2C sfC u2C valueRows_real)
open Bolza.Ac0060KyNineIntegrands (n2 n2C n2C_real fieldFactor)
open KYNativeZChart (branch disk)
open KYNativeZSumTable (Table)

/-! ### One node -/

/-- The check of one node, for the nine samples in the order F2, m2, n2, alpha, SG, SF, U2, RU2, Q1. -/
def nodeCheck (i : Fin 23) (j : Fin 11) (s : List (ℤ × ℤ)) : Bool :=
  fiveSide (qBox i) (tBox j) scaleBox && nineSide (qBox i) (tBox j) scaleBox &&
    inside (nineBox (qBox i) (tBox j) scaleBox) s

theorem q_unit : ∀ i : Fin 23, 0 ≤ (qBox i).lo ∧ (qBox i).hi ≤ 1 := by decide +kernel

theorem t_unit : ∀ j : Fin 11, 0 ≤ (tBox j).lo ∧ (tBox j).hi ≤ 1 := by decide +kernel

theorem node_mem {i : Fin 23} {j : Fin 11} {p : Plane} (hp : p ∈ nodeBox i j) :
    (qBox i).Contains p.1 ∧ (tBox j).Contains p.2 ∧ p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ Icc (0 : ℝ) 1 := by
  have hq : (qBox i).Contains p.1 := S33PsiDyadicRounding.contains_roundOut hp.1
  have ht : (tBox j).Contains p.2 := S33PsiDyadicRounding.contains_roundOut hp.2
  exact ⟨hq, ht,
    ⟨(by exact_mod_cast (q_unit i).1 : (0 : ℝ) ≤ ((qBox i).lo : ℝ)).trans hq.1, hq.2.trans (by exact_mod_cast (q_unit i).2)⟩,
    ⟨(by exact_mod_cast (t_unit j).1 : (0 : ℝ) ≤ ((tBox j).lo : ℝ)).trans ht.1, ht.2.trans (by exact_mod_cast (t_unit j).2)⟩⟩

abbrev Scale (c : ℝ) : Prop := c ∈ Icc (3125365948503 / 10 ^ 12 : ℝ) (3125365953051 / 10 ^ 12)

theorem three_le {c : ℝ} (hc : Scale c) : 3 ≤ c := (by norm_num : (3 : ℝ) ≤ 3125365948503 / 10 ^ 12).trans hc.1

theorem node_values {c : ℝ} (hc : Scale c) {i : Fin 23} {j : Fin 11} {s : List (ℤ × ℤ)} (h : nodeCheck i j s = true)
    {p : Plane} (hp : p ∈ nodeBox i j) :
    List.Forall₂ (fun (s : ℤ × ℤ) (x : ℝ) => (((s.1 : ℚ) / 1048576 : ℚ) : ℝ) ≤ x ∧ x ≤ (((s.2 : ℚ) / 1048576 : ℚ) : ℝ)) s
      (nodeValues c p.1 p.2) := by
  simp only [nodeCheck, Bool.and_eq_true] at h
  obtain ⟨hq, ht, hq01, ht01⟩ := node_mem hp
  have hs : scaleBox.Contains c := by
    apply S33PsiDyadicRounding.contains_roundOut
    simpa only [Interval.Contains, Set.mem_Icc, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat] using hc
  exact inside_contains (nineBox_contains hq ht hs (by linarith [three_le hc]) hq01 ht01 h.1.1 h.1.2) h.2

/-! ### The values are the real parts of the complex rows -/

theorem n2_eq {c q t : ℝ} (hc : 3 ≤ c) (hq : q ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    n2 c q t = 96 * KYNativeZArea.density c q t * (2 * normSq (fieldFactor c q t) * (1 + normSq (branch q t)) ^ 2) * (1 / 3) := by
  have hc₀ : 0 ≤ c := (by norm_num : (0 : ℝ) ≤ 3).trans hc
  have hz : ‖disk c q t‖ ≤ 1 := (KYNativeZDiskUniform.disk_norm_le hc hq ht).trans (by norm_num)
  rw [n2, KYFrobeniusClosedField.closedEta_norm_sum _ _ hz, fieldFactor_real hc₀ hq ht, map_mul, map_pow, map_pow, normSq_ofReal]
  simp only [normSq_eq_norm_sq]
  ring

/-- The seven rows in the form of the complex extensions. -/
structure Rows (c : ℝ) (p : Plane) (F2 al SG SF U2 RU2 Q1 : ℝ) : Prop where
  F2 : (f2C c p.1 p.2).re = F2
  alpha : (alpha c p.1 p.2).re = al
  SG : (sg c p.1 p.2).re = SG
  SF : (sfC (n2C c p.1 p.2) c p.1 p.2).re = SF
  U2 : (u2C c p.1 p.2).re = U2
  RU2 : (ru2 c p.1 p.2).re = RU2
  Q1 : (q1 c p.1 p.2).re = Q1

theorem rows_of_values {c : ℝ} (hc : 3 ≤ c) {p : Plane} (hq : p.1 ∈ Icc (0 : ℝ) 1) (ht : p.2 ∈ Icc (0 : ℝ) 1) :
    ∃ F2 m2 n2 al SG SF U2 RU2 Q1, nodeValues c p.1 p.2 = [F2, m2, n2, al, SG, SF, U2, RU2, Q1] ∧
      Rows c p F2 al SG SF U2 RU2 Q1 := by
  obtain ⟨h₁, h₂, h₃⟩ := valueRows_real hc hq ht (n2 c p.1 p.2)
  refine ⟨_, _, _, _, _, _, _, _, _, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h₁, ofReal_re]
  · rw [KYNativeZDerivativeChartTrace.alpha_real hc hq ht, ofReal_re]
  · rw [KYNativeZDerivativeChartTrace.sg_real hc hq ht, ofReal_re]
  · rw [n2C_real hc hq ht, h₂, ofReal_re, n2_eq hc hq ht]; ring
  · rw [h₃, ofReal_re]; ring
  · rw [KYNativeZDerivativeChartTrace.ru2_real hc hq ht, ofReal_re]
  · rw [KYNativeZDerivativeChartTrace.q1_real hc hq ht, ofReal_re]

/-! ### The Gauss sums -/

def gaussSum (f : Plane → ℝ) : ℝ :=
  tensorRule f 0 1 0 1 23 11 (nodes 23) (weight 23 (nodes 23)) (nodes 11) (weight 11 (nodes 11))

theorem sum_enclosed {f : Plane → ℝ} {lo hi : Fin 23 → Fin 11 → ℚ}
    (h : ∀ i j, ∀ p ∈ nodeBox i j, f p ∈ Icc (lo i j : ℝ) (hi i j : ℝ)) :
    gaussSum f ∈ Icc (((∑ i, ∑ j, contribLo i j (lo i j)) : ℚ) : ℝ)
      (((∑ i, ∑ j, contribHi i j (hi i j)) : ℚ) : ℝ) :=
  KYNativeZN2FiniteSum.ordered_sum_enclosed f lo hi h

structure SevenTables where
  F2 : Table
  alpha : Table
  SG : Table
  SF : Table
  U2 : Table
  RU2 : Table
  Q1 : Table

structure SevenTables.Checked (T : SevenTables) : Prop where
  F2 : T.F2.Fits (5817369 / 1000000) (1 / 20000)
  alpha : T.alpha.Fits (-1851329 / 125000) (1 / 5000)
  SG : T.SG.Fits (13067803 / 250000) (1 / 2000)
  SF : T.SF.Fits (14241 / 1000) (1 / 20000)
  U2 : T.U2.Fits (2630627 / 1000000) (1 / 20000)
  RU2 : T.RU2.Fits (10862867 / 500000) (1 / 2000)
  Q1 : T.Q1.Fits (4591831 / 200000) (1 / 2000)

/-- The samples of the tables, with free samples of `m2` and `n2`: those sums are evaluated separately. -/
def samples (T : SevenTables) (m2 n2 : Fin 23 → Fin 11 → ℤ × ℤ) (i : Fin 23) (j : Fin 11) : List (ℤ × ℤ) :=
  [T.F2.samples i j, m2 i j, n2 i j, T.alpha.samples i j, T.SG.samples i j,
    T.SF.samples i j, T.U2.samples i j, T.RU2.samples i j,
    T.Q1.samples i j]

theorem table_mem {T : Table} {i : Fin 23} {j : Fin 11} {x y : ℝ} (e : y = x)
    (h : (((((T.samples i j).1 : ℚ) / 1048576 : ℚ) : ℝ) ≤ x ∧ x ≤ ((((T.samples i j).2 : ℚ) / 1048576 : ℚ) : ℝ))) :
    y ∈ Icc (T.lo i j : ℝ) (T.hi i j : ℝ) := by
  have h₂ : (2 : ℚ) ^ 20 = 1048576 := by norm_num
  rw [Table.lo, Table.hi, h₂, e]
  exact h

/-- **The seven Gauss sums from the 253 node checks.** -/
theorem seven_sums {T : SevenTables} (hTables : T.Checked) {c : ℝ} (hc : Scale c) {m2 n2 : Fin 23 → Fin 11 → ℤ × ℤ}
    (h : ∀ i j, nodeCheck i j (samples T m2 n2 i j) = true) :
    |gaussSum (fun p => (f2C c p.1 p.2).re) - (5817369 / 1000000 : ℚ)| ≤ ((1 / 20000 : ℚ) : ℝ) ∧
    |gaussSum (fun p => (alpha c p.1 p.2).re) - (-1851329 / 125000 : ℚ)| ≤ ((1 / 5000 : ℚ) : ℝ) ∧
    |gaussSum (fun p => (sg c p.1 p.2).re) - (13067803 / 250000 : ℚ)| ≤ ((1 / 2000 : ℚ) : ℝ) ∧
    |gaussSum (fun p => (sfC (n2C c p.1 p.2) c p.1 p.2).re) - (14241 / 1000 : ℚ)| ≤ ((1 / 20000 : ℚ) : ℝ) ∧
    |gaussSum (fun p => (u2C c p.1 p.2).re) - (2630627 / 1000000 : ℚ)| ≤ ((1 / 20000 : ℚ) : ℝ) ∧
    |gaussSum (fun p => (ru2 c p.1 p.2).re) - (10862867 / 500000 : ℚ)| ≤ ((1 / 2000 : ℚ) : ℝ) ∧
    |gaussSum (fun p => (q1 c p.1 p.2).re) - (4591831 / 200000 : ℚ)| ≤ ((1 / 2000 : ℚ) : ℝ) := by
  have key (i j) (p : Plane) (hp : p ∈ nodeBox i j) :
      (f2C c p.1 p.2).re ∈ Icc (T.F2.lo i j : ℝ) (T.F2.hi i j : ℝ) ∧
      (alpha c p.1 p.2).re ∈ Icc (T.alpha.lo i j : ℝ) (T.alpha.hi i j : ℝ) ∧
      (sg c p.1 p.2).re ∈ Icc (T.SG.lo i j : ℝ) (T.SG.hi i j : ℝ) ∧
      (sfC (n2C c p.1 p.2) c p.1 p.2).re ∈ Icc (T.SF.lo i j : ℝ) (T.SF.hi i j : ℝ) ∧
      (u2C c p.1 p.2).re ∈ Icc (T.U2.lo i j : ℝ) (T.U2.hi i j : ℝ) ∧
      (ru2 c p.1 p.2).re ∈ Icc (T.RU2.lo i j : ℝ) (T.RU2.hi i j : ℝ) ∧
      (q1 c p.1 p.2).re ∈ Icc (T.Q1.lo i j : ℝ) (T.Q1.hi i j : ℝ) := by
    obtain ⟨-, -, hq, ht⟩ := node_mem hp
    obtain ⟨F2, m, n, al, SG, SF, U2, RU2, Q1, hv, hr⟩ := rows_of_values (three_le hc) hq ht
    have hb := node_values hc (h i j) hp
    rw [hv, samples] at hb
    simp only [List.forall₂_cons] at hb
    obtain ⟨b₁, -, -, b₄, b₅, b₆, b₇, b₈, b₉, -⟩ := hb
    exact ⟨table_mem hr.F2 b₁, table_mem hr.alpha b₄, table_mem hr.SG b₅, table_mem hr.SF b₆, table_mem hr.U2 b₇,
      table_mem hr.RU2 b₈, table_mem hr.Q1 b₉⟩
  exact ⟨hTables.F2.tolerance (sum_enclosed fun i j p hp => (key i j p hp).1),
    hTables.alpha.tolerance (sum_enclosed fun i j p hp => (key i j p hp).2.1),
    hTables.SG.tolerance (sum_enclosed fun i j p hp => (key i j p hp).2.2.1),
    hTables.SF.tolerance (sum_enclosed fun i j p hp => (key i j p hp).2.2.2.1),
    hTables.U2.tolerance (sum_enclosed fun i j p hp => (key i j p hp).2.2.2.2.1),
    hTables.RU2.tolerance (sum_enclosed fun i j p hp => (key i j p hp).2.2.2.2.2.1),
    hTables.Q1.tolerance (sum_enclosed fun i j p hp => (key i j p hp).2.2.2.2.2.2)⟩

end Bolza.KYBall.KYNativeZNineSums

#print axioms Bolza.KYBall.KYNativeZNineSums.node_values
#print axioms Bolza.KYBall.KYNativeZNineSums.rows_of_values
#print axioms Bolza.KYBall.KYNativeZNineSums.sum_enclosed
#print axioms Bolza.KYBall.KYNativeZNineSums.seven_sums
