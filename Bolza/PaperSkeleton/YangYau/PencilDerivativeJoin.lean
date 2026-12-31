/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.YangYau.PencilScalarDerivative
import Bolza.PaperSkeleton.YangYau.PencilTargetDerivative

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.YangYau.PencilDerivativeJoin

open ThinPartFermi (Plane)
open scoped Manifold Topology TauCeti.ComplexManifold

/-- Only the germ of the image chart expression enters the scalar formula. -/
theorem scalar_of_chart_germ (g : Plane → OnePoint ℂ) (p : Plane)
    (hg : MDifferentiableAt 𝓘(ℝ, Plane) 𝓘(ℝ, ℂ) g p)
    (h : ℂ → ℂ) (hh : DifferentiableAt ℂ h (Complex.equivRealProdCLM.symm p))
    (he : chartAt ℂ (g p) ∘ g =ᶠ[𝓝 p] h ∘ Complex.equivRealProdCLM.symm) :
    ∃ c : ℂ, ∀ u : Plane,
      (show ℂ from mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, ℂ) g p u) =
        c * Complex.equivRealProdCLM.symm u := by
  refine ⟨deriv h (Complex.equivRealProdCLM.symm p), fun u => ?_⟩
  rw [← PencilTargetDerivative.image_chart_apply g p hg u, he.fderiv_eq]
  exact PencilScalarDerivative.scalar_of_differentiable h p hh u

#print axioms scalar_of_chart_germ

end Bolza.PaperSkeleton.YangYau.PencilDerivativeJoin
