/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.YangYau.ComplexAtlasRealCompatibility

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.YangYau.PencilChartSurjective

open Bundle ComplexAtlasCharts ComplexAtlasRealCompatibility
open scoped ContDiff Manifold UpperHalfPlane Topology
open ThinPartFermi (Plane)

local notation "P" => 𝓘(ℝ, Plane)

theorem inverse_surjective (X : Model.Surface) (z : ℍ) (p : Plane)
    (hp : p ∈ (realChart X z).target) :
    Function.Surjective (mfderiv P P (realChart X z).symm p) := by
  let e := realChart X z
  have hx : e.symm p ∈ e.source := e.map_target hp
  have hf := (contMDiffAt_of_mem_maximalAtlas (realChart_maximal X z) hx).mdifferentiableAt
    (by simp)
  have hg := (contMDiffAt_symm_of_mem_maximalAtlas (realChart_maximal X z) hp).mdifferentiableAt
    (by simp)
  have he : e.symm ∘ e =ᶠ[𝓝 (e.symm p)] id :=
    by
      filter_upwards [e.open_source.mem_nhds hx] with y hy
      exact e.left_inv hy
  intro v
  refine ⟨mfderiv P P e (e.symm p) v, ?_⟩
  rw [← mfderiv_comp_apply_of_eq (e.symm p) hg hf (e.right_inv hp), he.mfderiv_eq, mfderiv_id]
  <;> rfl

#print axioms inverse_surjective

end Bolza.PaperSkeleton.YangYau.PencilChartSurjective
