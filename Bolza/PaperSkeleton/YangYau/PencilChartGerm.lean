/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.YangYau.PencilFixedChart
import Bolza.PaperSkeleton.YangYau.PencilDerivativeJoin

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.YangYau.PencilChartGerm

open ComplexAtlasCharts ComplexAtlas TauCeti.RiemannSurface ThinPartFermi
open scoped ContDiff Manifold UpperHalfPlane TauCeti.ComplexManifold

/-- The real source chart and the complex source chart have the same inverse
after the real-linear identification. This includes critical points. -/
theorem scalar_in_source_chart (X : Model.Surface) :
    letI := ComplexAtlas.chartedSpace X
    letI := complex_manifold X
    ∀ (f : FiniteHolomorphicMap X.carrier (OnePoint ℂ)) (z : ℍ) (p : Plane),
      p ∈ (realChart X z).target →
      MDifferentiableAt 𝓘(ℝ, Plane) 𝓘(ℝ, ℂ) (f ∘ (realChart X z).symm) p →
      ∃ c : ℂ, ∀ u : Plane,
        (show ℂ from mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, ℂ) (f ∘ (realChart X z).symm) p u) =
          c * Complex.equivRealProdCLM.symm u := by
  letI := ComplexAtlas.chartedSpace X
  letI := complex_manifold X
  intro f z p hp hg
  have hh := PencilFixedChart.fixed_chart X f z _ ((realChart_target X z p).mp hp)
  exact PencilDerivativeJoin.scalar_of_chart_germ _ p hg _ hh (Filter.EventuallyEq.rfl)

#print axioms scalar_in_source_chart

end Bolza.PaperSkeleton.YangYau.PencilChartGerm
