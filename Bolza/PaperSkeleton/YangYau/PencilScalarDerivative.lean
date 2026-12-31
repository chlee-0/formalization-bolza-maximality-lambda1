/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.YangYau.ComplexAtlasRealCompatibility

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.YangYau.PencilScalarDerivative

open ThinPartFermi (Plane)

/-- Complex differentiability gives the scalar in the real plane, even at a branch point. -/
theorem scalar_of_differentiable (g : ℂ → ℂ) (p : Plane)
    (hg : DifferentiableAt ℂ g (Complex.equivRealProdCLM.symm p)) (u : Plane) :
    fderiv ℝ (g ∘ Complex.equivRealProdCLM.symm) p u = deriv g (Complex.equivRealProdCLM.symm p) * Complex.equivRealProdCLM.symm u := by
  rw [fderiv_comp p (hg.restrictScalars ℝ) Complex.equivRealProdCLM.symm.hasFDerivAt.differentiableAt,
    ContinuousLinearMap.comp_apply, Complex.equivRealProdCLM.symm.hasFDerivAt.fderiv, hg.fderiv_restrictScalars ℝ]
  change fderiv ℂ g (Complex.equivRealProdCLM.symm p) (Complex.equivRealProdCLM.symm u) = _
  rw [fderiv_eq_deriv_mul]

#print axioms scalar_of_differentiable

end Bolza.PaperSkeleton.YangYau.PencilScalarDerivative
