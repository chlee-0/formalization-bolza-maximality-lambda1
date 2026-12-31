/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.YangYau.ComplexAtlasCharts
public import Bolza.ThinPartUniformizingCoefficient

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.YangYau.ComplexAtlasMetric

open Bundle Filter Topology
open scoped Bundle Manifold UpperHalfPlane
open ComplexAtlasCharts
open ThinPartFermi (Plane)
open ThinPartUniformizingCoefficient (ambient coefficient planeLift)

local notation "P" => 𝓘(ℝ, Plane)

/-- The ambient representative of the inverse inclusion is locally the identity. -/
theorem halfChart_right_germ (w : ℂ) (hw : w ∈ halfChart.target) :
    ambient halfChart.symm =ᶠ[𝓝 w] id := by
  filter_upwards [halfChart.open_target.mem_nhds hw] with v hv
  change (halfChart.symm v : ℂ) = v
  rw [← halfChart_apply (halfChart.symm v), halfChart.right_inv hv]

theorem halfChart_ambient_hasDerivAt (w : ℂ) (hw : w ∈ halfChart.target) :
    HasDerivAt (ambient halfChart.symm) 1 w :=
  (hasDerivAt_id w).congr_of_eventuallyEq (halfChart_right_germ w hw)

theorem halfChart_coefficient (p : Plane)
    (hp : Complex.equivRealProdCLM.symm p ∈ halfChart.target) :
    coefficient halfChart.symm p = 1 / p.2 ^ 2 := by
  have he : (halfChart.symm (Complex.equivRealProdCLM.symm p) : ℂ) =
      Complex.equivRealProdCLM.symm p :=
    (halfChart_apply _).symm.trans (halfChart.right_inv hp)
  have him : (planeLift halfChart.symm p).im = p.2 := by
    simpa [planeLift, Complex.equivRealProdCLM_symm_apply] using congrArg Complex.im he
  rw [coefficient, (halfChart_ambient_hasDerivAt _ hp).deriv, him]
  simp

/-- Pull back the installed metric through the inverse of the new chart in
its real and imaginary coordinates. Its coefficient is the inverse squared height. -/
theorem installed_metric_in_chart (X : Model.Surface) (z : ℍ)
    (p : Plane) (hp : p ∈ (realChart X z).target) (u v : Plane) :
    @inner ℝ (TangentSpace P ((realChart X z).symm p : X.carrier)) _
      (mfderiv P P (realChart X z).symm p u)
      (mfderiv P P (realChart X z).symm p v) = (u.1 * v.1 + u.2 * v.2) / p.2 ^ 2 := by
  have hD (r : Plane) (hr : r ∈ (realChart X z).target) :
      DifferentiableAt ℂ (ambient halfChart.symm) (Complex.equivRealProdCLM.symm r) := by
    have ht := chart_target_subset X z ((realChart_target X z r).mp hr)
    exact (halfChart_ambient_hasDerivAt _ ht).differentiableAt
  have hP (r : Plane) (_ : r ∈ (realChart X z).target) :
      X.projection (planeLift halfChart.symm r) = (realChart X z).symm r :=
    (realChart_symm_apply X z r).symm
  rw [ThinPartUniformizingCoefficient.source_metric X.projection X.localDiffeo
    (realChart X z) halfChart.symm hD hP X.pullback p hp u v,
    halfChart_coefficient p (chart_target_subset X z ((realChart_target X z p).mp hp)),
    div_mul_eq_mul_div, one_mul]

end Bolza.PaperSkeleton.YangYau.ComplexAtlasMetric
