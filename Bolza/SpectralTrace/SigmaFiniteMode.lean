/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.AiFiniteTrace
import Bolza.SpectralTrace.SectorCountingSigma

/-!
# Sigma exclusion from one selected mode

Finite replacement for the `HasSum` premise of
`SectorCountingSigma.sigma_slot_gt_four`. One orthonormal mode `v`, normalized
on the same measure, with the actual kernel action `a * φ`, and the geometric
row-energy cap `911 / 1152`, give `‖a‖ ^ 2 ≤ 911 / 1152` by
`AiFiniteTrace.pretrace` with `J = Fin 1`. If the mode's eigenvalue `e`
satisfied `e ≤ 4`, the multiplier lower bound `(151/160)^4 ≤ ‖a‖ ^ 2` would
contradict `sigma_rational_gap`. No completeness or trace identity is used.

For the triangular test, `TheoryFirst.SigmaTriangularMode.transform_sq`
identifies the complex square of the transform with `testMultiplier`.
The theorem `transform_lower` then bounds its squared norm from below.
-/

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.SigmaFiniteMode

open MeasureTheory
open scoped BigOperators InnerProductSpace

variable {X H ι : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [Fintype ι]

/-- One selected mode whose action coefficient is large below `4` has
eigenvalue above `4`, given the finite geometric cap `911 / 1152`. -/
theorem four_lt_of_mode (μ : Measure X) (v : H) (row : X → ι → H)
    (φ : X → EuclideanSpace ℂ ι) (a : ℂ) (e : ℝ)
    (hv : ‖v‖ = 1)
    (hL2 : MemLp φ 2 μ)
    (hnorm : (∫ x, ‖φ x‖ ^ 2 ∂μ) = 1)
    (hact : ∀ᵐ x ∂μ, ∀ i, ‖inner ℂ v (row x i)‖ = ‖a * φ x i‖)
    (hrow : Integrable (fun x => ∑ i, ‖row x i‖ ^ 2) μ)
    (hgeom : (∫ x, ∑ i, ‖row x i‖ ^ 2 ∂μ) ≤ 911 / 1152)
    (hlow : e ≤ 4 → (151 / 160 : ℝ) ^ 4 ≤ ‖a‖ ^ 2) :
    4 < e := by
  have hv1 : Orthonormal ℂ (fun _ : Fin 1 => v) := by
    refine ⟨fun _ => hv, fun i j hij => absurd (Subsingleton.elim i j) hij⟩
  have h := AiFiniteTrace.pretrace μ (fun _ : Fin 1 => v) row (fun _ => φ) (fun _ => a)
    (911 / 1152) hv1 (fun _ => hL2) (fun _ => hnorm)
    (by filter_upwards [hact] with x hx; exact fun _ i => hx i) hrow hgeom
  simp only [Finset.univ_unique, Finset.sum_singleton] at h
  by_contra hle
  have := hlow (not_lt.mp hle)
  linarith [SectorCountingSigma.sigma_rational_gap]

end Bolza.SpectralTrace.SigmaFiniteMode
