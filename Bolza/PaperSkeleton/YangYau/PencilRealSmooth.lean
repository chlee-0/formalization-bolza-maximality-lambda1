/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.YangYau.PencilChartSmooth
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.YangYau.PencilRealSmooth

open ComplexAtlasCharts ComplexAtlas TauCeti.RiemannSurface
open Filter Topology
open scoped ContDiff Manifold UpperHalfPlane TauCeti.ComplexManifold

open ThinPartFermi (Plane)

/-- Recover the sphere-valued map in real source coordinates. -/
theorem smooth_local_map (X : Model.Surface) :
    letI := ComplexAtlas.chartedSpace X
    letI := complex_manifold X
    ∀ (f : FiniteHolomorphicMap X.carrier (OnePoint ℂ)) (z : ℍ) (p : Plane),
      p ∈ (realChart X z).target →
      ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ, ℂ) ∞ (f ∘ (realChart X z).symm) p := by
  letI := ComplexAtlas.chartedSpace X
  letI := complex_manifold X
  intro f z p hp
  have hc : ContinuousAt (f ∘ (realChart X z).symm) p :=
    f.holomorphic.continuous.continuousAt.comp ((realChart X z).continuousAt_symm hp)
  refine contMDiffAt_iff_target.mpr ⟨hc, ?_⟩
  rw [extChartAt_coe, modelWithCornersSelf_coe, Function.id_comp]
  exact (PencilChartSmooth.smooth_expression X f z p hp).contMDiffAt

#print axioms smooth_local_map

end Bolza.PaperSkeleton.YangYau.PencilRealSmooth
