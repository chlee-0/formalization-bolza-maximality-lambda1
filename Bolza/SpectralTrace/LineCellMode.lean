/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.LineCellIntegral
import Bolza.SpectralTrace.LineModeLift
import Bolza.SpectralTrace.LineCharacter
import Bolza.ThinPartFourthMinMax
import Bolza.SpectralTrace.SigmaModeRowsL2
import Bolza.SpectralTrace.SigmaExclusionRegularity
import Batteries.Tactic.OpenPrivate

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.LineCellMode

open GluedCurve MeasureTheory
open scoped ContDiff UpperHalfPlane Manifold
open BolzaTriangleGeometry (orientedFundamentalPolygon)
open BolzaTriangleGeometryNormalizer (orientedGroup)
open FirstEigenspace.Invariant (Stable)
open FirstEigenspace.Deck (eigenspaceAction)
open ThinPartAmbientCharts (action)
open SigmaLiftBase (markedComparison)
open R2FMetricTransport (geometry)
open EigenRegularityNative (nativeVolume eigenspaceAt)
open EigenfunctionMultiplierDisk (upperCoordinates continuous_of_coordinates)
open TauCeti.UpperHalfPlane (hyperbolicLaplacian)
open private hyperbolicLaplacian_const_mul from Bolza.SpectralTrace.SigmaExclusionRegularity

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

local notation "B" => markedComparison
private abbrev G := geometry markedComparison
local notation "F" => orientedFundamentalPolygon
local instance : MulAction orientedGroup ℍ := action orientedGroup

/-- Normalize a smooth scalar lift on the oriented triangle. For an
invariant mode with native mean zero, the normalized mode has mean zero
on the triangle as well. -/
theorem exists_unit_mode (v : Lp ℝ 2 (nativeVolume G)) (hv : v ≠ 0)
    (χ : orientedGroup →* ℝ) (hχ : ∀ γ, χ γ ^ 2 = 1)
    (u : ℍ → ℂ) (e : ℝ)
    (hRep : u =ᵐ[(volume : Measure ℍ)] fun z => (v (G.projection z) : ℂ))
    (hSmooth : ContDiffOn ℝ 2 (upperCoordinates u) UpperHalfPlane.upperHalfPlaneSet)
    (hEigen : ∀ z, hyperbolicLaplacian u z = (e : ℂ) * u z)
    (hEquiv : ∀ γ : orientedGroup, ∀ z, u (γ • z) = (χ γ : ℂ) * u z)
    (hDeck : ∀ γ : orientedGroup,
      (fun z => v (G.projection (γ • z))) =ᵐ[volume] fun z => χ γ * v (G.projection z)) :
    ∃ (V : Lp ℂ 2 (volume.restrict F)) (U : ℍ → ℂ),
      ‖V‖ = 1 ∧ (V : ℍ → ℂ) =ᵐ[volume.restrict F] U ∧
      ContDiffOn ℝ 2 (upperCoordinates U) UpperHalfPlane.upperHalfPlaneSet ∧
      (∀ z, hyperbolicLaplacian U z = (e : ℂ) * U z) ∧
      (∀ γ : orientedGroup, ∀ z, U (γ • z) = (χ γ : ℂ) * U z) ∧
      ((∀ γ, χ γ = 1) → Integrable v (nativeVolume G) →
        (∫ p, v p ∂nativeVolume G) = 0 → ∫ z, V z ∂(volume.restrict F) = 0) := by
  have hRepF : u =ᵐ[volume.restrict F] fun z => (v (G.projection z) : ℂ) := hRep.filter_mono
    (Measure.restrict_le_self.absolutelyContinuous.ae_le)
  obtain ⟨hi, hMass⟩ := LineCellIntegral.polygon_norm_sq v χ hχ hDeck
  have hSq : (fun z => ‖u z‖ ^ 2) =ᵐ[volume.restrict F] fun z => (v (G.projection z)) ^ 2 := by
    filter_upwards [hRepF] with z hz
    rw [hz, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hMem : MemLp u 2 (volume.restrict F) :=
    (memLp_two_iff_integrable_sq_norm
      (continuous_of_coordinates hSmooth).aestronglyMeasurable).mpr (hi.congr hSq.symm)
  let W := hMem.toLp u
  have hEq : ‖W‖ ^ 2 = ∫ z in F, ‖u z‖ ^ 2 :=
    SigmaModeRowsL2.norm_sq_eq_integral_of_ae W u hMem.coeFn_toLp
  have hPos : 0 < ‖W‖ := by
    rw [integral_congr_ae hSq] at hEq
    have hNative : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
    by_contra! h
    have hz : ‖W‖ = 0 := le_antisymm h (norm_nonneg _)
    rw [hz, zero_pow (by decide : 2 ≠ 0)] at hEq
    change (48 : ℝ) * (∫ z in F, (v (G.projection z)) ^ 2) = ‖v‖ ^ 2 at hMass
    rw [← hEq, mul_zero] at hMass
    exact hNative.ne' hMass.symm
  let c : ℂ := (‖W‖⁻¹ : ℝ)
  let V := c • W
  let U (z : ℍ) := c * u z
  have hV : (V : ℍ → ℂ) =ᵐ[volume.restrict F] U := by
    filter_upwards [Lp.coeFn_smul c W, hMem.coeFn_toLp] with z hz hw
    exact hz.trans (congrArg (fun a : ℂ => c * a) hw)
  refine ⟨V, U, ?_, hV, contDiffOn_const.mul hSmooth, ?_, ?_, ?_⟩
  · change ‖c • W‖ = 1
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hPos)]
    exact inv_mul_cancel₀ hPos.ne'
  · intro z
    change hyperbolicLaplacian (fun w => c * u w) z = (e : ℂ) * (c * u z)
    rw [hyperbolicLaplacian_const_mul hSmooth, hEigen z]
    ring
  · intro γ z
    change c * u (γ • z) = (χ γ : ℂ) * (c * u z)
    rw [hEquiv γ z]
    ring
  · intro hOne hInt hMean
    have hInv (γ : orientedGroup) : (fun z => v (G.projection (γ • z))) =ᵐ[volume]
        fun z => v (G.projection z) := by simpa [hOne γ] using hDeck γ
    have hm := LineCellIntegral.polygon_mean_zero v hInt hMean hInv
    have hRepl : (V : ℍ → ℂ) =ᵐ[volume.restrict F]
        fun z => c * (v (G.projection z) : ℂ) := by
      exact hV.trans (hRepF.mono fun z hz => congrArg (fun a : ℂ => c * a) hz)
    rw [integral_congr_ae hRepl, integral_const_mul, integral_complex_ofReal, hm, Complex.ofReal_zero, mul_zero]

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- A nonzero native eigenvalue supplies the mean needed for the
trivial-character mode on the triangle. -/
private theorem native_nonzero_eigen_mean (A : ThinPartAmbientL2.Cover G.group G.disjoint)
    {e : ℝ} (he : e ≠ 0) {v : Lp ℝ 2 (nativeVolume G)} (hv : v ∈ eigenspaceAt G A e) :
    Integrable v (nativeVolume G) ∧ (∫ p, v p ∂nativeVolume G) = 0 := by
  letI := LocalMaximalityModelMetric.bundle (gC := G.metric)
  letI : CompactSpace (ThinPartEmbeddedCollar.Ambient G.group) := G.quotient.symm.compactSpace
  letI := ThinPartUniformizingAction.finite_volume G.group G.disjoint G.analytic
  let hg := LocalMaximalityCurveDensityRegularity.cover_isometry
    G.metric G.projection G.localDiffeo G.pullback
  letI : IsFiniteMeasure (nativeVolume G) := by
    change IsFiniteMeasure (ThinPartSourceVolume.metricVolume G.group G.disjoint G.quotient)
    rw [← ThinPartSourceVolume.map_metricVolume G.group G.disjoint G.projection
      G.quotient G.projection_eq G.localDiffeo hg]
    infer_instance
  exact ⟨(Lp.memLp v).integrable (by norm_num),
    (ThinPartFourthMinMax.sourceZeroMean_iff G.group G.disjoint G.projection
      G.quotient G.projection_eq G.localDiffeo hg v).mp
      (ThinPartFourthMinMax.source_eigen_mean G.group G.disjoint G.projection
        G.quotient G.projection_eq G.localDiffeo hg A e he hv)⟩

/-- A native invariant eigenline at a nonzero eigenvalue gives the
unit smooth scalar data on the actual oriented triangle. -/
theorem exists_unit_mode_of_line (A : ThinPartAmbientL2.Cover G.group G.disjoint)
    {e : ℝ} (he : e ≠ 0) (S : Submodule ℝ (eigenspaceAt G A e))
    (hd : Module.finrank ℝ S = 1) (hS : ∀ d, Stable S (eigenspaceAction B A e d)) :
    ∃ (χ : orientedGroup →* ℝ) (V : Lp ℂ 2 (volume.restrict F)) (U : ℍ → ℂ),
      (∀ γ, ‖χ γ‖ = 1) ∧ ‖V‖ = 1 ∧ (V : ℍ → ℂ) =ᵐ[volume.restrict F] U ∧
      ContDiffOn ℝ 2 (upperCoordinates U) UpperHalfPlane.upperHalfPlaneSet ∧
      (∀ z, hyperbolicLaplacian U z = (e : ℂ) * U z) ∧
      (∀ γ : orientedGroup, ∀ z, U (γ • z) = (χ γ : ℂ) * U z) ∧
      ((∀ γ, χ γ = 1) → ∫ z, V z ∂(volume.restrict F) = 0) := by
  obtain ⟨v, χ, hv, hn, hAbs, hDeck⟩ := LineCharacter.native_character_of_line A e S hd hS
  obtain ⟨u, hRep, hSmooth, hEigen, hEquiv⟩ :=
    LineModeLift.exists_smooth_character_lift A hv χ hDeck
  have hSq (γ : orientedGroup) : χ γ ^ 2 = 1 := by
    calc
      _ = ‖χ γ‖ ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
      _ = _ := by rw [hAbs γ, one_pow]
  obtain ⟨V, U, hNorm, hV, hReg, hEq, hEquiv', hMean⟩ :=
    exists_unit_mode v hn χ hSq u e hRep hSmooth hEigen hEquiv (fun γ => by
      filter_upwards [(SigmaLiftMeasure.projection_quasiMeasurePreserving B).ae (hDeck γ)] with z hz
      change v ((geometry B).projection ((γ : ℍ ≃ᵢ ℍ) z)) = χ γ * v ((geometry B).projection z)
      rw [← BolzaTriangleGeometryDeckAction.curveDeckAction_projection B γ z]
      exact hz)
  have hNative := native_nonzero_eigen_mean A he hv
  exact ⟨χ, V, U, hAbs, hNorm, hV, hReg, hEq, hEquiv', fun h => hMean h hNative.1 hNative.2⟩

set_option pp.fullNames true in
#print axioms exists_unit_mode_of_line

set_option pp.fullNames true in
#print axioms exists_unit_mode

end Bolza.SpectralTrace.LineCellMode
