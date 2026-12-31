/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.YangYau.HerschDegreeEnergy
import Bolza.PaperSkeleton.YangYau.ChartEnergyLocal
import Bolza.PaperSkeleton.YangYau.PencilChartFactor
import Bolza.PaperSkeleton.YangYau.RoundPullback
import Bolza.PaperSkeleton.YangYau.PencilChartGerm
import Bolza.PaperSkeleton.YangYau.PencilRealSmooth

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.YangYau.PencilAtlasBound

open Bundle ComplexAtlasCharts ComplexAtlasRealCompatibility
open scoped ContDiff Manifold UpperHalfPlane Topology TauCeti.ComplexManifold
open Model ThinPartFermi DegreeEnergyBase RoundSphereIdentification
open TauCeti.RiemannSurface DegreeEnergyFibres RoundPullback
open DegreeEnergyNative LipschitzNativeH1.Admission

local notation "P" => 𝓘(ℝ, Plane)

/-- The degree bound on the native surface for a supplied finite map. -/
theorem lambda_area_le (X : Surface) :
    letI := ComplexAtlas.chartedSpace X
    letI := ComplexAtlas.complex_manifold X
    ∀ (f : FiniteHolomorphicMap X.carrier (OnePoint ℂ)),
      lambda1 X * area X ≤ 8 * Real.pi * (degree f : ℝ) := by
  letI := ComplexAtlas.chartedSpace X
  letI := ComplexAtlas.complex_manifold X
  intro f
  have hs := ChartEnergyLocal.smooth_of_charts X f (PencilRealSmooth.smooth_local_map X f)
  obtain ⟨b, hb⟩ := PencilChartFactor.exists_factor X
    (fun x v => (show ℂ from mfderiv P 𝓘(ℝ, ℂ) f x v)) (by
      intro z p hp
      have hl := PencilRealSmooth.smooth_local_map X f z p hp
      obtain ⟨c, hc⟩ := PencilChartGerm.scalar_in_source_chart X f z p hp
        (hl.mdifferentiableAt (by simp))
      refine ⟨c, fun u => ?_⟩
      have hi := (realChart_inverse_analytic X z p hp).mdifferentiableAt (by simp)
      specialize hc u
      rw [mfderiv_comp_apply p ((hs _).mdifferentiableAt (by simp)) hi u] at hc
      exact hc)
  exact HerschDegreeEnergy.lambda_area_le_of_roundMap f diffeomorph.toHomeomorph
    (RoundSphereIdentification.smooth.comp hs) (RoundPullback.conformalFactor X f hs b hb)

#print axioms lambda_area_le

end Bolza.PaperSkeleton.YangYau.PencilAtlasBound
