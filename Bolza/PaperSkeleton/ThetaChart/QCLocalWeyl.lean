/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import RiemannDynamics.QC.Calculus.WeylLocalGradient
import RiemannDynamics.QC.Calculus.Weyl

/-! The local Weyl readout for a plane solution with vanishing coefficient. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.ThetaChart.QCLocalWeyl

open MeasureTheory RiemannDynamics Set
open scoped ENNReal

/-- A plane solution is holomorphic on any open set where its coefficient vanishes. -/
theorem differentiableOn_of_coefficient_zero {F : ℂ → ℂ} {b : BeltramiCoeff} {D : Set ℂ}
    (hF : IsQCAnalytic F b) (hD : IsOpen D) (hZero : ∀ᵐ z, z ∈ D → b.μ z = 0) :
    DifferentiableOn ℂ F D := by
  have hCont : Continuous F := hF.1.1.continuous
  obtain ⟨_, gx, gy, hGrad, hgx, hgy⟩ := hF.2.1
  have integrableOn_univ {g : ℂ → ℂ} (hg : MemLpLocOn g 2 univ) :
      LocallyIntegrableOn g univ := by
    rw [locallyIntegrableOn_univ, locallyIntegrable_iff]
    intro K hK
    have : IsFiniteMeasure (volume.restrict K) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
    exact memLp_one_iff_integrable.mp ((hg K (subset_univ _) hK).mono_exponent (by norm_num))
  have hx := integrableOn_univ hgx
  have hy := integrableOn_univ hgy
  have hDiff := hF.ae_differentiableAt
  have hdx := fderiv_ae_eq_weakDirDeriv hGrad.1 hx hDiff (Or.inl rfl) hCont.locallyIntegrable
  have hdy := fderiv_ae_eq_weakDirDeriv hGrad.2 hy hDiff (Or.inr rfl) hCont.locallyIntegrable
  refine weyl_lemma_on hD hCont.continuousOn
    ⟨hGrad.1.mono (subset_univ _), hGrad.2.mono (subset_univ _)⟩
    (hx.mono_set (subset_univ _)) (hy.mono_set (subset_univ _)) ?_
  filter_upwards [hF.2.2, hdx, hdy, hZero] with z hz dx dy hμ hMem
  rw [hμ hMem, zero_mul, dzbar, dx, dy] at hz
  exact (mul_eq_zero.mp hz).resolve_left (by norm_num)

end Bolza.PaperSkeleton.ThetaChart.QCLocalWeyl

#print axioms Bolza.PaperSkeleton.ThetaChart.QCLocalWeyl.differentiableOn_of_coefficient_zero
