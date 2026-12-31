/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.LipschitzNativeH1.Admission

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.YangYau.Rayleigh

open Model MeasureTheory
open LipschitzNativeH1.Admission
open scoped BigOperators InnerProductSpace

/-- The source first-value bound on the same scalar H¹ domain as the
sphere-coordinate trials, including trials that vanish identically. -/
theorem lambda_mul_mass_le (X : Surface) (u : SourceH1 X)
    (hmean : (∫ p, sourceValue X u p ∂sourceVolume X) = 0) :
    lambda1 X * ‖sourceValue X u‖ ^ 2 ≤ sourceDirichlet X u u := by
  let A := ThinPartAmbientL2.canonicalCover X.group X.disjoint
  letI := regularMetric X
  have hfirst : lambda1 X = ThinPartSourceThin.firstValue X.group X.disjoint X.quotient A :=
    ThinPartIntrinsicSpectrum.lambda1_eq_firstValue X.group X.disjoint X.projection X.quotient
      X.projection_eq X.localDiffeo X.pullback A
  rw [hfirst]
  exact ThinPartSourceThin.firstValue_bound X.group X.disjoint X.projection X.quotient
    X.projection_eq X.localDiffeo X.pullback A u hmean

/-- Sum the three mean-zero Rayleigh inequalities with the unit-sphere
normalization. The energy on the right is the native Dirichlet energy. -/
theorem lambda_area_le_of_trials (X : Surface) (u : Fin 3 → SourceH1 X)
    (hmean : ∀ i, (∫ p, sourceValue X (u i) p ∂sourceVolume X) = 0)
    (hunit : ∀ᵐ p ∂sourceVolume X, ∑ i, (sourceValue X (u i) p) ^ 2 = 1) :
    lambda1 X * area X ≤ ∑ i, sourceDirichlet X (u i) (u i) := by
  have hnorm (i : Fin 3) :
      ‖sourceValue X (u i)‖ ^ 2 = ∫ p, (sourceValue X (u i) p) ^ 2 ∂sourceVolume X := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp [pow_two]
  have hint (i : Fin 3) : Integrable (fun p => (sourceValue X (u i) p) ^ 2) (sourceVolume X) := by
    have hm := Lp.memLp (sourceValue X (u i))
    exact (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mp hm
  have hmass : (∑ i, ‖sourceValue X (u i)‖ ^ 2) = area X := by
    simp_rw [hnorm]
    rw [← integral_finsetSum _ (fun i _ => hint i), integral_congr_ae hunit,
      integral_const, area, volume_eq, smul_eq_mul, mul_one]
  calc
    lambda1 X * area X = ∑ i, lambda1 X * ‖sourceValue X (u i)‖ ^ 2 := by
      rw [← hmass, Finset.mul_sum]
    _ ≤ ∑ i, sourceDirichlet X (u i) (u i) :=
      Finset.sum_le_sum fun i _ => lambda_mul_mass_le X (u i) (hmean i)

#print axioms lambda_mul_mass_le
#print axioms lambda_area_le_of_trials

end Bolza.PaperSkeleton.YangYau.Rayleigh
