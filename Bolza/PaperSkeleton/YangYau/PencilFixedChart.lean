/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.YangYau.ComplexAtlas
import TauCeti.Analysis.Complex.RiemannSurface.Branch.Values
import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.YangYau.PencilFixedChart

open ComplexAtlasCharts ComplexAtlas TauCeti.RiemannSurface
open Filter Topology
open scoped ContDiff Manifold UpperHalfPlane TauCeti.ComplexManifold

theorem fixed_chart (X : Model.Surface) :
    letI := ComplexAtlas.chartedSpace X
    letI := complex_manifold X
    ∀ (f : FiniteHolomorphicMap X.carrier (OnePoint ℂ)) (z : ℍ) (w : ℂ),
      w ∈ (chart X z).target →
      DifferentiableAt ℂ
        (chartAt ℂ (f ((chart X z).symm w)) ∘ f ∘ (chart X z).symm) w := by
  letI := ComplexAtlas.chartedSpace X
  letI := complex_manifold X
  intro f z w hw
  let y := f ((chart X z).symm w)
  have hcont : ContinuousAt (f ∘ (chart X z).symm) w := f.holomorphic.continuous.continuousAt.comp
    ((chart X z).continuousAt_symm hw)
  have hnear : ∀ᶠ v in 𝓝 w, f ((chart X z).symm v) ∈ (chartAt ℂ y).source :=
    hcont.preimage_mem_nhds ((chartAt ℂ y).open_source.mem_nhds (mem_chart_source ℂ y))
  apply DifferentiableOn.differentiableAt
    (s := (chart X z).target ∩ (f ∘ (chart X z).symm) ⁻¹' (chartAt ℂ y).source)
    _ (inter_mem ((chart X z).open_target.mem_nhds hw) hnear)
  intro v hv
  apply DifferentiableAt.differentiableWithinAt
  apply mdifferentiableAt_iff_differentiableAt.mp
  have hi := (contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas X z) hv.1).mdifferentiableAt
    (by simp)
  have ho := (contMDiffAt_of_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas (I := 𝓘(ℂ)) (n := 1) (chart_mem_atlas ℂ y))
    hv.2).mdifferentiableAt (by simp)
  exact ho.comp v ((f.holomorphic _).comp v hi)

#print axioms fixed_chart

end Bolza.PaperSkeleton.YangYau.PencilFixedChart
