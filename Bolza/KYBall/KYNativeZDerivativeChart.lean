/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Batteries.Tactic.OpenPrivate
import Bolza.Ac0060KyNineIntegrands
import Bolza.KYBall.KYNativeZDerivativeRows

/-! Apply the conjugate-pair real trace to the actual forward square. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZDerivativeChart

open Complex Set
open scoped ComplexConjugate
open Bolza.Ac0060KyNineIntegrands (fieldFactor)
open KYNativeZChart (disk branch)
open KYNativeZEllipseDisk (diskC branchC)
open KYNativeZEllipseDensity (densityC density_real)
open KYNativeZEllipseTrace (disk_real disk_partner branch_real)
open KYNativeZDerivativeRows (sgC ru2C q1C alphaC)
open KYInverseSchwarzRows (lowerEuler)
open private branch_partner from Bolza.KYBall.KYNativeZEllipseDensity

/-- Insert the marked disk, branch, common field factors, and 96-copy
density in a row written in conjugate-pair variables. -/
def chartRow (row : ℂ → ℂ → ℂ → ℂ → ℂ → ℂ → ℂ → ℂ)
    (c : ℝ) (q t : ℂ) : ℂ :=
  row (densityC c q t) (diskC c q t) (diskC c q (-t))
    (branchC q t) (branchC q (-t)) (fieldFactor c q t) (fieldFactor c q (-t))

def sg (c : ℝ) (q t : ℂ) : ℂ := chartRow sgC c q t

def ru2 (c : ℝ) (q t : ℂ) : ℂ :=
  ru2C (densityC c q t) (diskC c q t) (diskC c q (-t))

def q1 (c : ℝ) (q t : ℂ) : ℂ := chartRow q1C c q t

def alpha (c : ℝ) (q t : ℂ) : ℂ := chartRow alphaC c q t

theorem fieldFactor_conj {c q t : ℝ} (hc : 0 ≤ c)
    (hq : q ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    fieldFactor c (q : ℂ) (-(t : ℂ)) = conj (fieldFactor c (q : ℂ) (t : ℂ)) := by
  have hW := KYNativeZShortDensity.branch_fourth_re_lt_one hq ht
  have hE : lowerEuler ((conj (branch q t)) ^ 4) = conj (lowerEuler (branch q t ^ 4)) := by
    rw [← map_pow]
    exact NativeChamberSchwarzPairedDensity.euler_conj _ _ _ (by norm_num) (by norm_num) _ hW
  simp only [fieldFactor, neg_neg, disk_real hc, disk_partner hc hq ht,
    branch_partner, branch_real, hE, map_mul, map_pow, map_sub, map_one, conj_conj]

theorem chartRow_real {row : ℂ → ℂ → ℂ → ℂ → ℂ → ℂ → ℂ → ℂ}
    {realRow : ℝ → ℂ → ℂ → ℂ → ℝ}
    (hRow : ∀ (J : ℝ) (z b f : ℂ), ‖z‖ < 1 →
      row J z (conj z) b (conj b) f (conj f) = (realRow J z b f : ℂ))
    {c q t : ℝ} (hc : 3 ≤ c)
    (hq : q ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    chartRow row c q t =
      (realRow (96 * KYNativeZArea.density c q t) (disk c q t)
        (branch q t) (fieldFactor c q t) : ℂ) := by
  have hc₀ : 0 ≤ c := (by norm_num : (0 : ℝ) ≤ 3).trans hc
  have hDisk : ‖disk c q t‖ < 1 :=
    (KYNativeZDiskUniform.disk_norm_le hc hq ht).trans_lt (by norm_num)
  rw [chartRow, density_real hc₀ hq ht, disk_real hc₀, disk_partner hc₀ hq ht,
    branch_real, branch_partner, fieldFactor_conj hc₀ hq ht]
  exact hRow _ _ _ _ hDisk

end Bolza.KYBall.KYNativeZDerivativeChart

#print axioms Bolza.KYBall.KYNativeZDerivativeChart.fieldFactor_conj
#print axioms Bolza.KYBall.KYNativeZDerivativeChart.chartRow_real
