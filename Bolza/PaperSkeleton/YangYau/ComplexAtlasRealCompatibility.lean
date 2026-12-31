/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.YangYau.ComplexAtlasCharts
public import Bolza.ThinPartSourceVolume

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.YangYau.ComplexAtlasRealCompatibility

open Topology
open scoped ContDiff Manifold UpperHalfPlane
open ComplexAtlasCharts
open ThinPartFermi (Plane lift inverse inverse_right)

local notation "P" => 𝓘(ℝ, Plane)
local notation "CR" => 𝓘(ℝ, ℂ)
local notation "E" => Complex.equivRealProdCLM

theorem halfChart_symm_real_analytic {w : ℂ} (hw : w ∈ halfChart.target) :
    ContMDiffAt CR CR ω halfChart.symm w := by
  have ha : ContMDiffOn CR CR ω halfChart.symm halfChart.target := by
    unfold halfChart
    rw [UpperHalfPlane.isOpenEmbedding_coe.toOpenPartialHomeomorph_target]
    exact contMDiffOn_isOpenEmbedding_symm UpperHalfPlane.isOpenEmbedding_coe
  exact ha.contMDiffAt (halfChart.open_target.mem_nhds hw)

/-- The new chart and the real Fermi chart read the very same half-plane lift. -/
theorem realChart_eq_fermi_coordinates (X : Model.Surface) (z : ℍ) :
    (realChart X z : X.carrier → Plane) =
      ThinPartFermiVolume.realCoordinates ∘
        lift 1 ∘ ThinPartSourceVolume.chart X.group X.disjoint X.quotient z := by
  funext q
  change E (chart X z q) = E ((lift 1 (inverse 1 (surfaceBranch X z q)) : ℍ) : ℂ)
  rw [chart_apply, inverse_right 1 one_ne_zero]

theorem realChart_forward_analytic (X : Model.Surface) (z : ℍ) (q : X.carrier)
    (hq : q ∈ (realChart X z).source) : ContMDiffAt P P ω (realChart X z) q := by
  have hf : q ∈ (ThinPartSourceVolume.chart X.group X.disjoint X.quotient z).source := by
    rw [ThinPartSourceVolume.chart_source, ThinPartAmbientCharts.localChart_source,
      ← surfaceBranch_source, ← chart_source, ← realChart_source]
    exact hq
  rw [realChart_eq_fermi_coordinates]
  exact (ThinPartFermiCovering.realCoordinates_analytic _).comp q
    ((ThinPartFermiCovering.lift_analytic 1 _).comp q
      (ThinPartSourceVolume.chart_analytic X.group X.disjoint X.projection X.quotient
        X.projection_eq X.localDiffeo z q hf))

theorem realChart_inverse_analytic (X : Model.Surface) (z : ℍ) (p : Plane)
    (hp : p ∈ (realChart X z).target) : ContMDiffAt P P ω (realChart X z).symm p := by
  have hi : ContMDiffAt P CR ω Complex.equivRealProdCLM.symm p :=
    Complex.equivRealProdCLM.symm.contDiff.contMDiff.contMDiffAt
  have ht := chart_target_subset X z ((realChart_target X z p).mp hp)
  have he : ((realChart X z).symm : Plane → X.carrier) =
      X.projection ∘ (halfChart.symm : ℂ → ℍ) ∘ Complex.equivRealProdCLM.symm :=
    funext (realChart_symm_apply X z)
  rw [he]
  exact (X.localDiffeo.contMDiff _).comp p ((halfChart_symm_real_analytic ht).comp p hi)

/-- Taking real and imaginary parts gives a chart admitted by the installed real atlas. -/
theorem realChart_maximal (X : Model.Surface) (z : ℍ) :
    realChart X z ∈ IsManifold.maximalAtlas P ω X.carrier := by
  rw [IsManifold.mem_maximalAtlas_iff_contMDiffOn]
  exact ⟨fun q hq => (realChart_forward_analytic X z q hq).contMDiffWithinAt,
    fun p hp => (realChart_inverse_analytic X z p hp).contMDiffWithinAt⟩

end Bolza.PaperSkeleton.YangYau.ComplexAtlasRealCompatibility
