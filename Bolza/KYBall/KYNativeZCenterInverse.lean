/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.NativeMarkedInverseCenter

/-! Construct the local inverse of the marked disk readout using the
complex covering map on the fixed native geometry. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.KYNativeZCenterInverse

open Filter Set Topology GluedCurve
open scoped UpperHalfPlane ContDiff Manifold
open WPNativeBolzaEvaluation (Geometry)
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2FMetricTransport.Base (BiholomorphicComparison)
open NativeMarkedClosedChamber (CenterMark)
open NativeMarkedDiskCoframe (diskMap)
open NativeMarkedInverseCenter (diskMap_center)
open NativeMarkedInverseContinuation (diskMap_complex)
open OctagonMarkedDeveloping (comparisonIsometry)
open ThinPartCayleySchwarz (toDisk fromDisk toDisk_analytic fromDisk_analyticAt)

local notation "CC" => 𝓘(ℂ, ℂ)
local notation "rot" => R2EOctagonBelyiSide.Action.rotation
local notation "zeroChart" => CurveAtlas.chart false CurveAtlas.Kind.zero

private theorem inverse_rotation_holomorphic (n : ℕ) :
    ContMDiff CC CC ω (⇑(rot⁻¹ ^ n) : ℍ → ℍ) := by
  induction n with
  | zero =>
    change ContMDiff CC CC ω (id : ℍ → ℍ)
    exact contMDiff_id
  | succ n ih =>
    rw [pow_succ]
    apply ih.comp
    simp only [R2EOctagonBelyiSide.Action.rotation, ← map_inv]
    exact ThinPartCayleySchwarz.sl2_holomorphic _

private theorem inverse_comparison_holomorphic (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) :
    ContMDiff CC CC ω ((comparisonIsometry G F).symm : ℍ → ℍ) := by
  let G₀ := R2FMetricTransport.geometry F
  apply BolzaCoverUniqueness.cover_holomorphic G₀.projection
    (T3NativeWPCover.complex_localDiffeo G₀) G.projection
    (T3NativeWPCover.complex_localDiffeo G).contMDiff
    ((comparisonIsometry G F).symm.toHomeomorph)
  intro z
  change G₀.projection ((comparisonIsometry G F).symm z) = G.projection z
  have hs := BolzaCoverUniqueness.witnessIsometry_project G G₀
    ((comparisonIsometry G F).symm z)
  change G.projection ((comparisonIsometry G F) ((comparisonIsometry G F).symm z)) =
    G₀.projection ((comparisonIsometry G F).symm z) at hs
  rw [(comparisonIsometry G F).apply_symm_apply] at hs
  exact hs.symm

/-- The actual marked inverse germ is analytic and has nonzero derivative.
Its inverse law uses the ramified zero chart on the native metric. -/
theorem exists_ramified_inverse (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) (e : ℍ ≃ᵢ ℍ)
    (hc : CenterMark F) (he : e = 1 ∨ e = rot ^ 4) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f 0 ∧ deriv f 0 ≠ 0 ∧
      (fun ζ => f (zeroChart (diskMap G F e ζ))) =ᶠ[𝓝 (0 : ℂ)] id := by
  let I₀ := UpperHalfPlane.I
  let J : ℍ ≃ᵢ ℍ := e.trans (comparisonIsometry G F)
  let w := J I₀
  let B := T3NativeWPCover.complex_localDiffeo G w
  let z := (zeroChart).symm (0 : ℂ)
  have hz : G.projection w = z := by
    have h := diskMap_center G F e hc he
    change G.projection (J (fromDisk I₀ 0)) = z at h
    rwa [ThinPartCayleySchwarz.fromDisk_zero] at h
  have hTarget : (0 : ℂ) ∈ (zeroChart).target := by
    rw [CurveAtlas.chart_target]
    exact BranchChart.zero_in_domain
  have hZ : z ∈ (zeroChart).source := (zeroChart).map_target hTarget
  have hChart := IsManifold.subset_maximalAtlas (I := CC) (n := ω)
    (CurveAtlas.chart_mem false CurveAtlas.Kind.zero)
  let f : ℂ → ℂ :=
    (fun v : ℍ => toDisk I₀ v) ∘ J.symm ∘ B.localInverse ∘ (zeroChart).symm
  let g : ℂ → ℂ := zeroChart ∘ diskMap G F e
  have hE : ContMDiff CC CC ω (e.symm : ℍ → ℍ) := by
    rcases he with rfl | rfl
    · exact contMDiff_id
    · change ContMDiff CC CC ω (⇑((rot ^ 4)⁻¹) : ℍ → ℍ)
      rw [← inv_pow]
      exact inverse_rotation_holomorphic 4
  have hJ : ContMDiff CC CC ω (J.symm : ℍ → ℍ) :=
    hE.comp (inverse_comparison_holomorphic G F)
  have hLift : ContMDiffAt CC CC ω B.localInverse z := by
    rw [← hz]
    exact B.contMDiffAt_localInverse
  have hf : AnalyticAt ℂ f 0 := by
    have hzChart := contMDiffAt_symm_of_mem_maximalAtlas hChart hTarget
    have hLiftChart := hLift.comp (0 : ℂ) hzChart
    exact (contMDiffAt_iff_contDiffAt.mp
      (((toDisk_analytic I₀).comp hJ _).comp (0 : ℂ) hLiftChart)).analyticAt
  have hNorm : ‖(0 : ℂ)‖ < 1 := by norm_num
  have hDisk := diskMap_complex G F e hNorm he
  have hReadout : AnalyticAt ℂ g 0 := by
    have hAt : diskMap G F e 0 ∈ (zeroChart).source := (diskMap_center G F e hc he).symm ▸ hZ
    exact (contMDiffAt_iff_contDiffAt.mp
      ((contMDiffAt_of_mem_maximalAtlas hChart hAt).comp (0 : ℂ) hDisk)).analyticAt
  have hg0 : g 0 = 0 := by
    change zeroChart (diskMap G F e 0) = 0
    rw [diskMap_center G F e hc he, (zeroChart).right_inv hTarget]
  have hPre : ContinuousAt (fun ζ => J (fromDisk I₀ ζ)) 0 :=
    J.continuous.continuousAt.comp ((fromDisk_analyticAt I₀ 0 hNorm).continuousAt)
  have hLiftNear : ∀ᶠ ζ in 𝓝 (0 : ℂ), J (fromDisk I₀ ζ) ∈ B.localInverse.target := by
    apply hPre.eventually
    change ∀ᶠ y in 𝓝 (J (fromDisk I₀ 0)), y ∈ B.localInverse.target
    rw [ThinPartCayleySchwarz.fromDisk_zero]
    exact B.localInverse.open_target.mem_nhds B.localInverse_mem_target
  have hLaw : (f ∘ g) =ᶠ[𝓝 (0 : ℂ)] id := by
    have hAt : diskMap G F e 0 ∈ (zeroChart).source := (diskMap_center G F e hc he).symm ▸ hZ
    filter_upwards [hDisk.continuousAt.eventually ((zeroChart).open_source.mem_nhds hAt),
      hLiftNear, (isOpen_lt continuous_norm continuous_const).mem_nhds hNorm] with ζ hSrc hL hζ
    change toDisk I₀ (J.symm (B.localInverse ((zeroChart).symm (zeroChart
      (diskMap G F e ζ))))) = ζ
    rw [(zeroChart).left_inv hSrc]
    have hInv := B.localInverse_left_inv hL
    change B.localInverse (diskMap G F e ζ) = J (fromDisk I₀ ζ) at hInv
    rw [hInv, J.symm_apply_apply]
    exact R2EOctagonBelyiSide.CayleyRotation.toDisk_fromDisk I₀ hζ
  have hDer : HasDerivAt f (deriv f 0) (g 0) := by
    rw [hg0]
    exact hf.differentiableAt.hasDerivAt
  have hd := (hDer.comp 0 hReadout.differentiableAt.hasDerivAt).congr_of_eventuallyEq hLaw.symm
  have hprod : deriv f 0 * deriv g 0 = 1 := by rw [← hd.deriv, deriv_id]
  exact ⟨f, hf, fun hn => by rw [hn, zero_mul] at hprod; exact zero_ne_one hprod, hLaw⟩

end Bolza.KYBall.KYNativeZCenterInverse

#print axioms Bolza.KYBall.KYNativeZCenterInverse.exists_ramified_inverse
