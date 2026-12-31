/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.AbelHalfTestRowEnergy
import Bolza.SpectralTrace.NativeDeckVolume
import Bolza.Q1BDeckActionInstances.Proper

/-! Instantiate the finite-window row energy with the deck action of a supplied
native Bolza geometry. -/

noncomputable section

open MeasureTheory Set
open scoped UpperHalfPlane

namespace Bolza.SpectralTrace.AbelHalfTestBolzaRowEnergy

open AbelDistanceSupport (distanceProfile)
open AbelTriangularHalfTest (triangular)
open ThinPartAmbientCharts (action)
open TwistedKernel (kernel)

/-- The action, proper discontinuity and area invariance all use the same
supplied geometry. The integration region is any bounded measurable set in
its native upper-half-plane model. -/
theorem integrableOn_matrix_row_energy (G : WPNativeBolzaEvaluation.Geometry)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (χ : G.group →* Matrix.unitaryGroup ι ℂ) {c R : ℝ} (hc : 0 ≤ c) (hR : 0 < R)
    (F : Set ℍ) (hF : MeasurableSet F) (o : ℍ) (B : ℝ)
    (hbounded : ∀ w ∈ F, dist o w ≤ B) :
    letI := action G.group
    IntegrableOn (fun z : ℍ => ∫ w in F, ∑ i : ι, ∑ j : ι,
      ‖kernel χ (distanceProfile (triangular c R)) z w i j‖ ^ 2) F := by
  letI := action G.group
  letI : IsIsometricSMul G.group ℍ := ⟨fun g => (g : ℍ ≃ᵢ ℍ).isometry⟩
  letI := Q1BDeckActionInstances.Proper.properlyDiscontinuousSMul G
  letI := NativeDeckVolume.invariant G.group G.disjoint G.analytic
  exact AbelHalfTestRowEnergy.integrableOn_matrix_row_energy χ hc hR F hF o B hbounded

end Bolza.SpectralTrace.AbelHalfTestBolzaRowEnergy

#print axioms Bolza.SpectralTrace.AbelHalfTestBolzaRowEnergy.integrableOn_matrix_row_energy
