/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.Budgets
import Bolza.KYBall.WeightBounds
import Bolza.KYBall.MassIntegral

noncomputable section

namespace Bolza.KYBall.MassCenter

open MeasureTheory
open scoped BigOperators InnerProductSpace

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

private def coordinate {W : Budgets.Mat} (hW : W.IsHermitian) (i : Fin 3)
    (v : Budgets.Triple) : ℝ :=
  ∑ j, (hW.eigenvectorBasis i : EuclideanSpace ℝ (Fin 3)).ofLp j * v j

private theorem quad_eigen {W : Budgets.Mat} (hW : W.IsHermitian)
    (v : Budgets.Triple) :
    Budgets.quad W v = ∑ i, hW.eigenvalues i * coordinate hW i v ^ 2 := by
  have hq : Budgets.quad W v = SpectralWitness.quadratic W (WithLp.toLp 2 v) := by
    rw [SpectralWitness.quadratic, EuclideanSpace.inner_eq_star_dotProduct]
    change Budgets.quad W v = dotProduct (W.mulVec v) (star v)
    rw [star_trivial, dotProduct_comm]
    simp only [Budgets.quad, dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hq, T3NativeScaledBudget.quadratic_eq_sum hW]
  apply Finset.sum_congr rfl
  intro i _
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  have hcoord : dotProduct v (hW.eigenvectorBasis i).ofLp = coordinate hW i v := by
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [hcoord]

private theorem coordinate_memLp {W : Budgets.Mat} (hW : W.IsHermitian)
    (V : X → Budgets.Triple) (hV : ∀ j, MemLp (fun p => V p j) 2 μ) (i : Fin 3) :
    MemLp (fun p => coordinate hW i (V p)) 2 μ :=
  memLp_finsetSum _ (fun j _ => (hV j).const_mul _)

private theorem coordinate_integral {W : Budgets.Mat} (hW : W.IsHermitian)
    (V : X → Budgets.Triple) (hV : ∀ j, MemLp (fun p => V p j) 2 μ)
    (d : X → ℝ) (hd : MemLp d 2 μ) (i : Fin 3) :
    coordinate hW i (fun j => ∫ p, d p * V p j ∂μ) =
      ∫ p, d p * coordinate hW i (V p) ∂μ := by
  have hi (j : Fin 3) : Integrable
      (fun p => (hW.eigenvectorBasis i).ofLp j * (d p * V p j)) μ :=
    (hd.integrable_mul (hV j)).const_mul _
  unfold coordinate
  rw [show (fun p => d p * ∑ j, (hW.eigenvectorBasis i).ofLp j * V p j) =
      (fun p => ∑ j, (hW.eigenvectorBasis i).ofLp j * (d p * V p j)) by
        funext p
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring]
  rw [integral_finsetSum _ (fun j _ => hi j)]
  simp only [integral_const_mul]

/-- Scalar Cauchy–Schwarz on each eigendirection of the PSD weight. -/
theorem weighted_cauchy {W : Budgets.Mat} (hW : W.PosSemidef)
    (V : X → Budgets.Triple) (hV : ∀ j, MemLp (fun p => V p j) 2 μ)
    (d : X → ℝ) (hd : MemLp d 2 μ) :
    Budgets.quad W (fun j => ∫ p, d p * V p j ∂μ) ≤
      (∫ p, d p ^ 2 ∂μ) * (∫ p, Budgets.quad W (V p) ∂μ) := by
  let h := hW.isHermitian
  have hi (i : Fin 3) : Integrable (fun p => h.eigenvalues i * coordinate h i (V p) ^ 2) μ :=
    ((coordinate_memLp h V hV i).integrable_sq).const_mul _
  simp only [quad_eigen h, coordinate_integral h V hV d hd]
  rw [integral_finsetSum _ (fun i _ => hi i)]
  simp only [integral_const_mul, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hs := MassIntegral.integral_mul_sq_le hd (coordinate_memLp h V hV i)
  exact (mul_le_mul_of_nonneg_left hs (hW.eigenvalues_nonneg i)).trans_eq (by ring)

end Bolza.KYBall.MassCenter
