/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.EigenGradientChart
import Bolza.ThinPartCoverAtlasCompatibility

noncomputable section

namespace Bolza.SpectralTrace.EigenGradientChartAnalytic

open Filter GluedCurve Set Topology
open scoped ContDiff Manifold UpperHalfPlane
open EigenRegularityCoordinates EigenTransportChart EigenTransportTest EigenGradientChart
open WPNativeBolzaEvaluation (Geometry)

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

local notation "B" => ThinPartFermi.Plane
local notation "P" => 𝓘(ℝ, B)
local notation "C" => 𝓘(ℝ, ℂ)
local notation "E" => 𝓘(ℝ, Plane)

/-- The section of the upper-half-plane embedding is analytic in the real product model. -/
theorem upperProduct_analytic {r : B} (hr : 0 < (Complex.equivRealProdCLM.symm r).im) :
    ContMDiffAt P C ω
      ((UpperHalfPlane.ofComplex : ℂ → ℍ) ∘ Complex.equivRealProdCLM.symm) r := by
  have h₁ : ContMDiffAt P C ω (Complex.equivRealProdCLM.symm : B → ℂ) r :=
    Complex.equivRealProdCLM.symm.contDiff.contMDiff.contMDiffAt
  have h₂ : ContMDiffAt C C ω (UpperHalfPlane.ofComplex : ℂ → ℍ)
      (Complex.equivRealProdCLM.symm r) :=
    ThinPartCoverAtlasCompatibility.complex_to_real_at
      (UpperHalfPlane.ofComplex : ℂ → ℍ) (Complex.equivRealProdCLM.symm r)
      (UpperHalfPlane.contMDiffAt_ofComplex (n := ω) hr)
  exact h₂.comp r h₁

/-- The derivative of the inverse upper coordinate map sends a product vector
back to the same vector in the cover's real tangent coordinates. -/
theorem upperProduct_realTangent {r : B}
    (hr : 0 < (Complex.equivRealProdCLM.symm r).im) (b : B) :
    let a : B → ℍ := UpperHalfPlane.ofComplex ∘ Complex.equivRealProdCLM.symm
    ThinPartFermiCovering.realTangent (a r) (mfderiv P C a r b) = b := by
  let a : B → ℍ := UpperHalfPlane.ofComplex ∘ Complex.equivRealProdCLM.symm
  change ThinPartFermiCovering.realTangent (a r) (mfderiv P C a r b) = b
  have hopen : IsOpen {s : B | 0 < (Complex.equivRealProdCLM.symm s).im} :=
    isOpen_lt continuous_const (Complex.continuous_im.comp Complex.equivRealProdCLM.symm.continuous)
  have hg : ThinPartFermiVolume.realCoordinates ∘ a =ᶠ[𝓝 r] (id : B → B) := by
    filter_upwards [hopen.mem_nhds hr] with s hs
    change 0 < (Complex.equivRealProdCLM.symm s).im at hs
    change Complex.equivRealProdCLM
      (↑(UpperHalfPlane.ofComplex (Complex.equivRealProdCLM.symm s)) : ℂ) = s
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos hs]
    exact Complex.equivRealProdCLM.apply_symm_apply s
  have hchain : mfderiv P P (ThinPartFermiVolume.realCoordinates ∘ a) r b =
      mfderiv C P ThinPartFermiVolume.realCoordinates (a r) (mfderiv P C a r b) :=
    mfderiv_comp_apply_of_eq r
      (ThinPartFermiCovering.realCoordinates_analytic.mdifferentiable (by simp) (a r))
      ((upperProduct_analytic hr).mdifferentiableAt (by simp)) rfl b
  have hid : mfderiv P P (ThinPartFermiVolume.realCoordinates ∘ a) r =
      ContinuousLinearMap.id ℝ (TangentSpace P r) :=
    (hg.mfderiv_eq (I := P) (I' := P)).trans (mfderiv_id (I := P) (x := r))
  have hb : mfderiv P P (ThinPartFermiVolume.realCoordinates ∘ a) r b = b :=
    congrArg (fun L : TangentSpace P r →L[ℝ] TangentSpace P r => L b) hid
  exact (ThinPartFermiCovering.realTangent_apply (a r) _).trans (hchain.symm.trans hb)

theorem chart_analyticAt (G : Geometry) (z : ℍ) {q : Space} (hq : q ∈ (chart G z).source) :
    ContMDiffAt P P ω (chart G z) q := by
  rw [chart_source] at hq
  have he : (chart G z : Space → B) = realCoordinates ∘ chartMap G z :=
    funext (chart_apply G z)
  rw [he]
  have h₁ : ContMDiffAt P E ω (chartMap G z) q := chartMap_analytic G z hq
  have h₂ : ContMDiffAt E P ω (realCoordinates : Plane → B) (chartMap G z q) :=
    realCoordinates.contDiff.contMDiff.contMDiffAt
  exact h₂.comp q h₁

theorem chart_symm_analyticAt (G : Geometry) (z : ℍ) {r : B} (hr : r ∈ (chart G z).target) :
    ContMDiffAt P P ω (chart G z).symm r := by
  have hpos : 0 < (Complex.equivRealProdCLM.symm r).im := by
    rw [chart_target] at hr
    obtain ⟨p, hp, rfl⟩ := hr
    rw [complex_of_realCoordinates]
    exact sheet_subset_upper G z hp
  let a : B → ℍ := UpperHalfPlane.ofComplex ∘ Complex.equivRealProdCLM.symm
  have he : ((chart G z).symm : B → Space) = G.projection ∘ a :=
    funext (chart_symm_apply G z)
  have h₁ : ContMDiffAt P C ω a r := upperProduct_analytic hpos
  have h₂ : ContMDiff C P ω G.projection := G.localDiffeo.contMDiff
  rw [he]
  exact (h₂ (a r)).comp r h₁

theorem chart_maximal (G : Geometry) (z : ℍ) : chart G z ∈ IsManifold.maximalAtlas P ω Space := by
  rw [IsManifold.mem_maximalAtlas_iff_contMDiffOn]
  exact ⟨fun _ h => (chart_analyticAt G z h).contMDiffWithinAt,
    fun _ h => (chart_symm_analyticAt G z h).contMDiffWithinAt⟩

end Bolza.SpectralTrace.EigenGradientChartAnalytic
