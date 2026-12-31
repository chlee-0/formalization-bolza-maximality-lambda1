/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2FMetricTransport.Base

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.R2FMetricTransport.Differential

open Set Topology GluedCurve CurveAtlas R2FMetricTransport.Base
open WPNativeCoverCoordinates WPNativeCoverDifferential
open scoped ContDiff Manifold UpperHalfPlane

local notation "C" => 𝓘(ℂ, ℂ)
local notation "R" => 𝓘(ℝ, ℂ)

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  {Q : OctagonQuotient X} (F : BiholomorphicComparison Q)

theorem coordinateMap_holomorphic (i : Bool) (k : Kind) (z : ℍ)
    (hz : projection F z ∈ (chart i k).source) :
    ContDiffAt ℂ ω (coordinateMap (projection F) i k z) (z : ℂ) := by
  have h := contMDiffAt_iff_of_mem_maximalAtlas (f := projection F)
    (IsManifold.subset_maximalAtlas (I := C) (n := ω) (chart_mem_atlas ℂ z))
    (IsManifold.subset_maximalAtlas (I := C) (n := ω) (chart_mem i k))
    (mem_chart_source ℂ z) hz
  have hf := (h.mp ((projection_complex F z).contMDiffAt)).2
  have hz' : chartAt ℂ z z = (z : ℂ) :=
    congrFun (UpperHalfPlane.isOpenEmbedding_coe.singletonChartedSpace_chartAt_eq (x := z)) z
  change ContDiffAt ℂ ω (fun w => chart i k (projection F ((chartAt ℂ z).symm w))) (z : ℂ)
  simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
    Function.id_comp, Function.comp_id, Set.range_id, contDiffWithinAt_univ,
    Function.comp_def, id_eq, hz'] using hf

/-- The real coordinate differential of the comparison cover, as an equivalence. -/
def tangentCoordinates (i : Bool) (k : Kind) (z : ℍ)
    (hz : projection F z ∈ (chart i k).source) : ℂ ≃L[ℝ] ℂ :=
  ((ThinPartFermiCovering.complexTangent z).symm.trans
    ((projection_real F z).mfderivToContinuousLinearEquiv (by simp))).trans
      (LocalConformalFrame.coordinates i k (projection F z) hz)

theorem tangentCoordinates_apply (i : Bool) (k : Kind) (z : ℍ)
    (hz : projection F z ∈ (chart i k).source) (u : ℂ) :
    tangentCoordinates F i k z hz u = coordinateDifferential (projection F) i k z hz u :=
  rfl

theorem coordinateDifferential_first_ne_zero (i : Bool) (k : Kind) (z : ℍ)
    (hz : projection F z ∈ (chart i k).source) :
    coordinateDifferential (projection F) i k z hz 1 ≠ 0 := by
  rw [← tangentCoordinates_apply F i k z hz 1]
  exact (tangentCoordinates F i k z hz).map_ne_zero_iff.mpr one_ne_zero

/-- Holomorphicity identifies the real differential with complex multiplication. -/
theorem coordinateDifferential_mul (i : Bool) (k : Kind) (z : ℍ)
    (hz : projection F z ∈ (chart i k).source) (u : ℂ) :
    coordinateDifferential (projection F) i k z hz u =
      coordinateDifferential (projection F) i k z hz 1 * u := by
  have h := (coordinateMap_holomorphic F i k z hz).differentiableAt (by simp)
  rw [← coordinateMap_fderiv (projection F) (projection_real_model F) i k z z hz,
    h.fderiv_restrictScalars ℝ]
  change fderiv ℂ (coordinateMap (projection F) i k z) (z : ℂ) u =
    fderiv ℂ (coordinateMap (projection F) i k z) (z : ℂ) 1 * u
  simp only [fderiv_eq_deriv_mul, mul_one]

theorem sign_positive (z : ℍ) :
    WPNativeCoverOrientation.globalSign (projection F) z = 1 := by
  obtain ⟨i, k, hz⟩ := CurveAtlas.cover (projection F z)
  rw [WPNativeCoverOrientation.globalSign_chart _ i k z hz]
  let T := coordinateDifferential (projection F) i k z hz
  change WPNativeCoverOrientation.pairSign (T 1) (T Complex.I) = 1
  have hI : T Complex.I = Complex.I * T 1 :=
    (coordinateDifferential_mul F i k z hz Complex.I).trans (mul_comm _ _)
  rw [hI]
  exact WPNativeCoverOrientation.pairSign_positive _ (coordinateDifferential_first_ne_zero F i k z hz)

end Bolza.R2FMetricTransport.Differential
