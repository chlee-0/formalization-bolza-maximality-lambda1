/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.IntegralMixedAlgebra
import Bolza.KYBall.IntegralMixedEntries
import Bolza.KYBall.IntegralMixedVariation

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.IntegralMixed

open GluedCurve MeasureTheory WPNativeBolzaEvaluation
open IntegralMixedTransport IntegralMixedEntries EnergySymmetry EnergyIntegral
open scoped BigOperators ENNReal

variable {G : Geometry} {A : ThinPartAmbientL2.Cover G.group G.disjoint}

local notation "μ" => BolzaSpectralInput.nativeVolume G
local notation "X" => EnergyFrame.X
local notation "dZ" => fun (P : Inputs.Frame G A) i => Reference.gradient G (Inputs.Z P i)

private theorem diagonal_direction (P : Inputs.Frame G A) (inp : Inputs.Bounds P) (i j : Fin 3) :
    entry P i i j = if i = j then Inputs.bZ P 0 else -Inputs.bZ P 0 / 2 := by
  let M (i j : Fin 3) := entry P i i j
  have hc (i j : Fin 3) : M i j = M (i + 2) (j + 2) := by
    simpa only [M, Rotation.directionSign, Rotation.perm, Rotation.sign, Rotation.det, one_mul]
      using rotate_entry P .cycle i i j
  have hs : M 0 1 = M 1 0 := by
    simpa [M, Rotation.directionSign, Rotation.perm, Rotation.sign, Rotation.det] using
      rotate_entry P .quarter 0 0 1
  exact IntegralMixedAlgebra.entries M (Inputs.bZ P 0) rfl hc hs
    (by simpa only [Fin.sum_univ_three, M] using row_sum P inp 0) i j

private theorem variation_entries (P : Inputs.Frame G A) (inp : Inputs.Bounds P)
    (x y : Budgets.Triple) (i j : Fin 3) :
    FormPullback.variation μ (ν G x y) (X P i) (dZ P j) =
      x i * (if i = j then Inputs.bZ P 0 else -Inputs.bZ P 0 / 2) := by
  change FormPullback.variation μ (T3NativeFullEnergy.nativeMu G x y) (X P i) (dZ P j) = _
  rw [IntegralMixedVariation.variation_axis_sum P inp x y i j]
  change (∑ k, x k * entry P k i j) + _ = _
  simp only [imaginary_zero, mul_zero, Finset.sum_const_zero, add_zero]
  rw [Finset.sum_eq_single i (fun k _ hk => by rw [off_axis P k i j hk, mul_zero])
    (fun h => (h (Finset.mem_univ i)).elim), diagonal_direction P inp]

private theorem mixed_entry (P : Inputs.Frame G A) (inp : Inputs.Bounds P)
    (x y : Budgets.Triple) (i j : Fin 3) :
    2 * (∫ p, lin (ν G x y p) (X P i p) (EnergyFrame.Y P x j p) ∂μ) =
      -(x i * x j) * (if i = j then Inputs.bZ P 0 else -Inputs.bZ P 0 / 2) := by
  let n := ν G x y
  let a := X P i
  let b := dZ P j
  have hY : EnergyFrame.Y P x j = (-x j) • b := by
    funext p
    simp [EnergyFrame.Y, b, neg_smul]
  have hlin : 2 * (∫ p, lin (n p) (a p) (((-x j) • b) p) ∂μ) =
      FormPullback.variation μ n a ((-x j) • b) := by
    simp only [lin, FormPullback.variation, integral_const_mul]
    ring
  rw [hY]
  change 2 * (∫ p, lin (n p) (a p) (((-x j) • b) p) ∂μ) = _
  have hvariation := FormPullback.variation_smul μ 1 1 (-x j) n a b
  simp only [one_smul, one_mul] at hvariation
  rw [hlin, hvariation]
  change (-x j) * FormPullback.variation μ (ν G x y) (X P i) (dZ P j) = _
  rw [variation_entries P inp x y i j]
  ring

/-- The mixed energy integral contracts the native variation
entries with the weights and the linear corrector coefficients. -/
theorem mixed (P : Inputs.Frame G A) (inp : Inputs.Bounds P) (x y e : Budgets.Triple) :
    2 * pairing μ (Budgets.W e) (fun p => lin (ν G x y p))
      (EnergyFrame.X P) (EnergyFrame.Y P x) = -(Inputs.bZ P 0) * Budgets.h x e := by
  unfold pairing
  calc
    _ = ∑ i, ∑ j, Budgets.W e i j *
        (2 * ∫ p, lin (ν G x y p) (X P i p) (EnergyFrame.Y P x j p) ∂μ) := by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    _ = _ := by
      simp only [mixed_entry P inp]
      have hU (i : Fin 3) : Budgets.U e i i = 0 := by
        fin_cases i <;> simp [Budgets.U, Budgets.O, Matrix.smul_apply]
      exact IntegralMixedAlgebra.weighted_entries (Budgets.U e) hU x (Inputs.bZ P 0)

end Bolza.KYBall.IntegralMixed
