/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.NativeKleinPatchAtlas

/-! Descend the regularity of the marked Klein lift to the actual surface. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.NativeKleinRegularity

open Filter GluedCurve Set
open scoped ContDiff Manifold Topology UpperHalfPlane
open ThinPartFermi (Plane)
open WPNativeBolzaEvaluation (Geometry)
open NativeKleinMetric (point)
open NativeKleinPatch (disk chart covers chart_target_subset inverse_eq)

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

local notation "P" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)

/-- Regularity on the open marked Klein disk gives regularity on the
actual Bolza surface using the native cover charts. -/
theorem contMDiff_of_klein_lift (G : Geometry) (I : ℍ ≃ᵢ ℍ) {g : Space → ℝ}
    (hLift : ContDiffOn ℝ 1 (g ∘ point G I) disk) :
    ContMDiff P IR 1 g := by
  intro y
  have hy : y ∈ ⋃ z : ℍ, (chart G I z).source := by
    rw [covers G I]
    exact mem_univ y
  obtain ⟨z, hz⟩ := mem_iUnion.mp hy
  let c := chart G I z
  have hAtlas := NativeKleinPatchAtlas.chart_maximal G I z
  rw [IsManifold.mem_maximalAtlas_iff_contMDiffOn] at hAtlas
  have hChart : ContMDiffAt P P 1 c y :=
    (hAtlas.1.contMDiffAt (c.open_source.mem_nhds hz)).of_le (by simp)
  have hFlat : ContDiffAt ℝ 1 (g ∘ point G I) (c y) :=
    (hLift.mono (chart_target_subset G I z)).contDiffAt
      (c.open_target.mem_nhds (c.map_source hz))
  have hLocal : ContMDiffAt P IR 1 ((g ∘ point G I) ∘ c) y :=
    hFlat.contMDiffAt.comp y hChart
  have he : ((g ∘ point G I) ∘ c) =ᶠ[𝓝 y] g := by
    filter_upwards [c.open_source.mem_nhds hz] with q hq
    change g (point G I (c q)) = g q
    rw [← inverse_eq G I z (c.map_source hq), c.left_inv hq]
  exact hLocal.congr_of_eventuallyEq he.symm

end Bolza.KYBall.NativeKleinRegularity

#print axioms Bolza.KYBall.NativeKleinRegularity.contMDiff_of_klein_lift
