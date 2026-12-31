/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.Inputs
import Bolza.KYBall.HarmonicBasis

noncomputable section

namespace Bolza.KYBall.AreaResponseVarianceRotations

open GluedCurve WPNativeBolzaEvaluation
open scoped BigOperators ComplexConjugate

theorem axis_normalization (G : Geometry) (i : Fin 3) (p : Space) :
    Inputs.mu G i p =
      ((Real.sqrt (T3NativeWPUnits.weight G))⁻¹ * T3Corrector.dt i) •
        GeneratorTransport.sourceSelected MeasurableFrame.canonicalCover G.rho i p := by
  rw [Inputs.mu_eq_nativeMu]
  change HarmonicBasis.selected G i p = _
  let C := MeasurableFrame.canonicalCover
  obtain ⟨j, hj⟩ := C.mem_cell p
  rw [HarmonicBasis.selected, BeltramiEnergy.selected_of_mem C _ hj, HarmonicBasis.local_axis,
    GeneratorTransport.sourceSelected, BeltramiEnergy.selected_of_mem C _ hj] <;>
    simp only [HarmonicBasis.scale, Complex.real_smul, Complex.ofReal_mul]

private theorem axis_norm (G : Geometry) (i : Fin 3) (p : Space) :
    ‖Inputs.mu G i p‖ =
      |(Real.sqrt (T3NativeWPUnits.weight G))⁻¹| *
        ‖GeneratorTransport.sourceSelected MeasurableFrame.canonicalCover G.rho i p‖ := by
  rw [axis_normalization, norm_smul, Real.norm_eq_abs, abs_mul]
  have hi : |T3Corrector.dt i| = 1 := by
    fin_cases i <;> norm_num [T3Corrector.dt]
  rw [hi, mul_one]

private theorem source_rotate (G : Geometry) (g : GeneratorTransport.Generator) (i : Fin 3)
    (p : Space) :
    ‖GeneratorTransport.sourceSelected MeasurableFrame.canonicalCover G.rho i (g.homeomorph p)‖ ^ 2 =
      ‖GeneratorTransport.sourceSelected MeasurableFrame.canonicalCover G.rho (g.index i) p‖ ^ 2 := by
  have h := g.selected_pair MeasurableFrame.canonicalCover G.rho G.compatible G.positive
    (T3NativeWPDensity.density_invariant G g) i i p
  have hs : g.sign i * g.sign i = 1 := by
    cases g <;> fin_cases i <;>
      norm_num [GeneratorTransport.Generator.sign, Octahedral.charX, Octahedral.charZ]
  have hs' : (g.sign i : ℂ) * (g.sign i : ℂ) = 1 := by exact_mod_cast hs
  have hc := congrArg Complex.re h
  simpa only [Complex.mul_conj, Complex.ofReal_mul, hs, hs', Complex.ofReal_one, one_mul,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq] using hc

private theorem sum_index (g : GeneratorTransport.Generator) (f : Fin 3 → ℝ) :
    (∑ i, f (g.index i)) = ∑ i, f i := by
  cases g with
  | reciprocal => rfl
  | negation => rfl
  | cycle =>
    simp only [Fin.sum_univ_three]
    change f 2 + f 0 + f 1 = f 0 + f 1 + f 2
    ac_rfl

/-- The common WP normalization, together with signed permutations of the
source forms, preserves their summed pointwise squares. -/
theorem rotate_invariant (G : Geometry) (g : GeneratorTransport.Generator) (p : Space) :
    Inputs.S G (g.homeomorph p) = Inputs.S G p := by
  let f (i : Fin 3) := |(Real.sqrt (T3NativeWPUnits.weight G))⁻¹| ^ 2 *
    ‖GeneratorTransport.sourceSelected MeasurableFrame.canonicalCover G.rho i p‖ ^ 2
  calc
    Inputs.S G (g.homeomorph p) = ∑ i, f (g.index i) := by
      unfold Inputs.S
      apply Finset.sum_congr rfl
      intro i _
      rw [axis_norm, mul_pow, source_rotate]
    _ = ∑ i, f i := sum_index g f
    _ = Inputs.S G p := by
      unfold Inputs.S
      apply Finset.sum_congr rfl
      intro i _
      rw [axis_norm, mul_pow]

end Bolza.KYBall.AreaResponseVarianceRotations
