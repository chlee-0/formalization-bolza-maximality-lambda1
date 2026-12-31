/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.YangYau.ComplexAtlasRealCompatibility
import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic
import TauCeti.Geometry.Manifold.IsManifold.RestrictScalars

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.YangYau.ChartEnergyLocal

open ComplexAtlasCharts ComplexAtlasRealCompatibility
open scoped ContDiff Manifold UpperHalfPlane Topology TauCeti.ComplexManifold
open Model ThinPartFermi

local notation "P" => 𝓘(ℝ, Plane)

/-- Real smoothness can be checked on the inverse charts of the native metric. -/
theorem smooth_of_charts (X : Surface) (f : X.carrier → OnePoint ℂ)
    (h : ∀ (z : ℍ) (p : Plane), p ∈ (realChart X z).target →
      ContMDiffAt P 𝓘(ℝ, ℂ) ∞ (f ∘ (realChart X z).symm) p) :
    ContMDiff P 𝓘(ℝ, ℂ) ∞ f := by
  intro x
  let z := ComplexAtlasCharts.representative X x
  let e := realChart X z
  have hx : x ∈ e.source := by
    change x ∈ (realChart X z).source
    rw [realChart_source]
    simpa only [projection_representative] using chart_cover X (ComplexAtlasCharts.representative X x)
  have hf := h z (e x) (e.map_source hx)
  have he : ContMDiffAt P P ∞ e x :=
    (realChart_forward_analytic X z x hx).of_le le_top
  apply (hf.comp x he).congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds hx] with y hy
  exact congrArg f (e.left_inv hy).symm

#print axioms smooth_of_charts

end Bolza.PaperSkeleton.YangYau.ChartEnergyLocal
