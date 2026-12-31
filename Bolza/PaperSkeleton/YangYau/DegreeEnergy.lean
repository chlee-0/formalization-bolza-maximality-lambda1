/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.YangYau.DegreeEnergyArea
import Bolza.PaperSkeleton.YangYau.DegreeEnergyNative
import Bolza.PaperSkeleton.YangYau.DegreeEnergyTrace

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.YangYau.DegreeEnergy

open Bundle MeasureTheory TauCeti.RiemannSurface
open scoped ContDiff Manifold
open Model ThinPartFermi DegreeEnergyBase DegreeEnergyFibres DegreeEnergyTrace DegreeEnergyNative
open LipschitzNativeH1.Admission

/-- The three full native Dirichlet energies integrate the unhalved trace. -/
theorem sum_dirichlet_eq_twice_integral {X : Surface} {f : X.carrier → RoundSphere}
    (hf : ContMDiff 𝓘(ℝ, Plane) (𝓡 2) ∞ f) {a : X.carrier → ℝ}
    (ha : ConformalFactor X f a) :
    (∑ i, sourceDirichlet X (coordinateTrial X f hf i) (coordinateTrial X f hf i)) =
      2 * ∫ x, a x ∂Model.volume X := by
  letI := sourceVolume_finite X
  have hi (i : Fin 3) :
      Integrable (fun x => ‖TauCeti.Manifold.mgradient 𝓘(ℝ, Plane) (coordinate f i) x‖ ^ 2)
        (sourceVolume X) :=
    (coordinate_gradient_sq_continuous hf i).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp_rw [coordinateTrial_dirichlet hf]
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  simp_rw [coordinate_gradient_trace hf ha]
  rw [integral_const_mul, volume_eq]

/-- The energy calculation in the conformal-volume argument.
The real round map is smooth and conformal in the installed metrics. Its degree
is the degree of the supplied finite holomorphic map. The coordinate energies are
full native Dirichlet energies. The definition of the factor allows zero at branch points. -/
theorem sum_coordinate_dirichlet_eq {X : Surface} [ChartedSpace ℂ X.carrier]
    [IsManifold 𝓘(ℂ) 1 X.carrier]
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] [PreconnectedSpace Y]
    [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y]
    (p : FiniteHolomorphicMap X.carrier Y) (e : Y ≃ₜ RoundSphere)
    (hf : ContMDiff 𝓘(ℝ, Plane) (𝓡 2) ∞ (roundMap p e))
    {a : X.carrier → ℝ} (ha : ConformalFactor X (roundMap p e) a) :
    (∑ i, sourceDirichlet X (coordinateTrial X (roundMap p e) hf i)
      (coordinateTrial X (roundMap p e) hf i)) = 8 * Real.pi * (degree p : ℝ) := by
  letI : IsFiniteMeasure (Model.volume X) := by
    rw [volume_eq]
    exact sourceVolume_finite X
  have hc := conformalFactor_continuous hf ha
  have hi : Integrable a (Model.volume X) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [sum_dirichlet_eq_twice_integral hf ha,
    DegreeEnergyArea.integral_factor_eq_degree_mul_round_area p e hf ha hc.measurable hi]
  ring

end Bolza.PaperSkeleton.YangYau.DegreeEnergy
