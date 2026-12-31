/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith

/-!
A finite part of the positive pretrace inequality. For the square of a real even
test's transform, use the ROWS of the automorphic kernel of the unsquared test.
In the application μ is the restricted measure on the same fundamental domain
on which the sections are normalized. Only the selected modes are needed.
-/
noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.AiFiniteTrace

open MeasureTheory
open scoped BigOperators InnerProductSpace

variable {X H ι J : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [Fintype ι] [Fintype J]

/-- Bessel on each of the matrix rows. No assertion of completeness. -/
theorem rows_le {v : J → H} (hv : Orthonormal ℂ v) (row : ι → H) :
    (∑ j, ∑ i, ‖inner ℂ (v j) (row i)‖ ^ 2) ≤ ∑ i, ‖row i‖ ^ 2 := by
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun i _ =>
    hv.sum_inner_products_le (s := Finset.univ) (row i)

/-- Squaring the mode action, independent of the inner-product convention
when the action is given as an equality of norms. -/
theorem action_sq (v : H) (row : ι → H) (a : ℂ) (φ : EuclideanSpace ℂ ι)
    (ha : ∀ i, ‖inner ℂ v (row i)‖ = ‖a * φ i‖) :
    (∑ i, ‖inner ℂ v (row i)‖ ^ 2) = ‖a‖ ^ 2 * ‖φ‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2 (fun _ : ι => ℂ) φ, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [ha i, norm_mul, mul_pow]

/-- Integrate only a finite inequality. The caller must actually identify the
integrated row energy with the geometric expression (or bound it above). -/
theorem integrated_rows (μ : Measure X) (v : J → H) (row : X → ι → H)
    (w : J → ℝ) (density : J → X → ℝ) (T : ℝ)
    (hv : Orthonormal ℂ v)
    (hint : ∀ j, Integrable (density j) μ)
    (hnorm : ∀ j, (∫ x, density j x ∂μ) = 1)
    (hact : ∀ᵐ x ∂μ, ∀ j, (∑ i, ‖inner ℂ (v j) (row x i)‖ ^ 2) = w j * density j x)
    (hrow : Integrable (fun x => ∑ i, ‖row x i‖ ^ 2) μ)
    (hgeom : (∫ x, ∑ i, ‖row x i‖ ^ 2 ∂μ) ≤ T) :
    ∑ j, w j ≤ T := by
  classical
  let g : J → X → ℝ := fun j x => w j * density j x
  have hg : ∀ j ∈ (Finset.univ : Finset J), Integrable (g j) μ :=
    fun j _ => (hint j).const_mul (w j)
  have hle : ∀ᵐ x ∂μ, (∑ j, g j x) ≤ ∑ i, ‖row x i‖ ^ 2 := by
    filter_upwards [hact] with x hx
    exact le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => (hx j).symm))
      (rows_le hv (row x))
  have h := (integral_mono_ae (integrable_finsetSum _ hg) hrow hle).trans hgeom
  rw [integral_finsetSum _ hg] at h
  simpa only [g, integral_const_mul, hnorm, mul_one] using h

/-- Spectral bound for a factorized kernel. Instantiations use J = Fin 1,
Fin 2 or Fin 5. For twisted sections ι is the fibre, not a spectral index. -/
theorem pretrace (μ : Measure X) (v : J → H) (row : X → ι → H)
    (φ : J → X → EuclideanSpace ℂ ι) (a : J → ℂ) (T : ℝ)
    (hv : Orthonormal ℂ v)
    (hL2 : ∀ j, MemLp (φ j) 2 μ)
    (hnorm : ∀ j, (∫ x, ‖φ j x‖ ^ 2 ∂μ) = 1)
    (hact : ∀ᵐ x ∂μ, ∀ j i, ‖inner ℂ (v j) (row x i)‖ = ‖a j * φ j x i‖)
    (hrow : Integrable (fun x => ∑ i, ‖row x i‖ ^ 2) μ)
    (hgeom : (∫ x, ∑ i, ‖row x i‖ ^ 2 ∂μ) ≤ T) :
    ∑ j, ‖a j‖ ^ 2 ≤ T := by
  refine integrated_rows μ v row (fun j => ‖a j‖ ^ 2)
    (fun j x => ‖φ j x‖ ^ 2) T hv ?_ hnorm ?_ hrow hgeom
  · exact fun j => MemLp.integrable_norm_pow (p := 2) (hL2 j) (by simp)
  · filter_upwards [hact] with x hx
    exact fun j => action_sq (v j) (row x) (a j) (φ j x) (hx j)

end Bolza.SpectralTrace.AiFiniteTrace

#check Bolza.SpectralTrace.AiFiniteTrace.rows_le
#print axioms Bolza.SpectralTrace.AiFiniteTrace.rows_le
#check Bolza.SpectralTrace.AiFiniteTrace.action_sq
#print axioms Bolza.SpectralTrace.AiFiniteTrace.action_sq
#check Bolza.SpectralTrace.AiFiniteTrace.integrated_rows
#print axioms Bolza.SpectralTrace.AiFiniteTrace.integrated_rows
#check Bolza.SpectralTrace.AiFiniteTrace.pretrace
#print axioms Bolza.SpectralTrace.AiFiniteTrace.pretrace
