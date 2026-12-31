/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.YangYau.PencilChartAnalytic
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.YangYau.PencilChartSmooth

open ComplexAtlasCharts ComplexAtlas TauCeti.RiemannSurface
open Filter Topology
open scoped ContDiff Manifold UpperHalfPlane TauCeti.ComplexManifold

open ThinPartFermi (Plane)

/-- Real smoothness in the fixed target coordinates before undoing the chart. -/
theorem smooth_expression (X : Model.Surface) :
    letI := ComplexAtlas.chartedSpace X
    letI := complex_manifold X
    ∀ (f : FiniteHolomorphicMap X.carrier (OnePoint ℂ)) (z : ℍ) (p : Plane),
      p ∈ (realChart X z).target →
      ContDiffAt ℝ ∞
        (chartAt ℂ (f ((realChart X z).symm p)) ∘ f ∘ (realChart X z).symm) p := by
  letI := ComplexAtlas.chartedSpace X
  letI := complex_manifold X
  intro f z p hp
  have ha := PencilChartAnalytic.analytic_expression X f z _ ((realChart_target X z p).mp hp)
  have hr := (ha.contDiffAt (n := ω)).restrict_scalars ℝ
  exact (hr.of_le le_top).comp p
    Complex.equivRealProdCLM.symm.contDiff.contDiffAt

#print axioms smooth_expression

end Bolza.PaperSkeleton.YangYau.PencilChartSmooth
