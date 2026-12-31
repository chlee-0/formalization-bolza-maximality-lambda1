/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.SigmaFiniteMode
import Bolza.SpectralTrace.SectorCountingMultiplier
import Bolza.SpectralTrace.TheoryFirst.TriangularFourier

/-!
# The multiplier premise of the one-mode sigma exclusion

`SigmaFiniteMode.four_lt_of_mode` takes the premise
`e ≤ 4 → (151/160)^4 ≤ ‖a‖ ^ 2`. Here `a` is the line transform of the
triangular test at scale `d = 3/10`, evaluated at the spectral parameter of `e`.
`triangular_fourier_sq` identifies its square with `testMultiplier`, and
`testMultiplier_ge_four` gives the lower bound. This discharges the premise.

`SigmaModeDomain.four_lt_of_smooth_mode` applies this estimate to a
smooth equivariant eigenfunction representative. It proves the kernel
action and row integrability under the domain hypotheses and takes the
geometric row-energy cap `911 / 1152` as a hypothesis.
-/

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.TheoryFirst.SigmaTriangularMode

open MeasureTheory
open scoped BigOperators InnerProductSpace
open SectorCountingBase (spectralParameter)
open SectorCountingSinc (testMultiplier)
open AbelTriangularHalfTest (triangular)
open SphericalTransformData (phase)

/-- The line transform of the triangular test at scale `3/10`. -/
def transform (r : ℂ) : ℂ :=
  ∫ t : ℝ, (triangular (1 / (4 * (3 / 10 : ℝ) ^ 2)) (2 * (3 / 10 : ℝ)) t : ℂ) * phase r t

theorem transform_sq (r : ℂ) : transform r ^ 2 = testMultiplier r :=
  TriangularFourier.triangular_fourier_sq r

/-- The multiplier lower bound below `4`, stated for the transform itself. -/
theorem transform_lower (e : ℝ) (he : e ≤ 4) :
    (151 / 160 : ℝ) ^ 4 ≤ ‖transform (spectralParameter e)‖ ^ 2 := by
  calc (151 / 160 : ℝ) ^ 4 ≤ (testMultiplier (spectralParameter e)).re :=
        SectorCountingMultiplier.testMultiplier_ge_four e he
    _ ≤ |(testMultiplier (spectralParameter e)).re| := le_abs_self _
    _ ≤ ‖testMultiplier (spectralParameter e)‖ := Complex.abs_re_le_norm _
    _ = ‖transform (spectralParameter e)‖ ^ 2 := by rw [← transform_sq, norm_pow]

variable {X H ι : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [Fintype ι]

/-- One selected mode, acted on by the triangular kernel with its transform
coefficient, has eigenvalue above `4` under the geometric cap `911 / 1152`. -/
theorem four_lt_of_triangular_mode (μ : Measure X) (v : H) (row : X → ι → H)
    (φ : X → EuclideanSpace ℂ ι) (e : ℝ)
    (hv : ‖v‖ = 1)
    (hL2 : MemLp φ 2 μ)
    (hnorm : (∫ x, ‖φ x‖ ^ 2 ∂μ) = 1)
    (hact : ∀ᵐ x ∂μ, ∀ i,
      ‖inner ℂ v (row x i)‖ = ‖transform (spectralParameter e) * φ x i‖)
    (hrow : Integrable (fun x => ∑ i, ‖row x i‖ ^ 2) μ)
    (hgeom : (∫ x, ∑ i, ‖row x i‖ ^ 2 ∂μ) ≤ 911 / 1152) : 4 < e :=
  SigmaFiniteMode.four_lt_of_mode μ v row φ (transform (spectralParameter e)) e
    hv hL2 hnorm hact hrow hgeom (transform_lower e)

end Bolza.SpectralTrace.TheoryFirst.SigmaTriangularMode
