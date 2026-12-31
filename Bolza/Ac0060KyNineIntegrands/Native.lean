/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.Ac0060KyNineIntegrands
import Bolza.KYBall.HarmonicChart
import Bolza.KYBall.KYNativeZIntegral

/-! Read the raw field row in the same marked graph and native metric as
the forward-square area proof. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.Ac0060KyNineIntegrands.Native

open Complex Filter Set Topology GluedCurve CurveAtlas
open scoped UpperHalfPlane ComplexConjugate
open WPNativeBolzaEvaluation (Geometry)
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2FMetricTransport.Base (BiholomorphicComparison)
open KYBall.NativeMarkedDiskCoframe (diskMap)
open KYBall.HarmonicCoordinates (numerator)
open KYBall.KYInverseSchwarzRows (lowerEuler squareInverse)
open KYBall.KYFrobeniusClosedField (closedEta)
open KYBall.KYNativeZChart (branch disk)
open KYBall.KYNativeZRecordPoint (recordPoint recordPoint_mem recordPoint_readout)
open NativeChamberFirstSheet (firstInclusion firstInclusion_openEmbedding)

local notation "sheet" =>
  ThinPartPromotedSheets.charts firstInclusion firstInclusion_openEmbedding 0

private theorem selected_axis (G : Geometry) (i : Fin 3) :
    KYBall.Inputs.mu G i = KYBall.HarmonicBasis.selected G i := by
  unfold KYBall.Inputs.mu KYBall.Inputs.muField KYBall.HarmonicBasis.selected
    KYBall.HarmonicBasis.coordinates
  rw [T3QuadraticDictionary.field_coefficients] <;> rfl

private theorem selected_graph_norm (G : Geometry) (i : Fin 3) (a : Affine)
    (ha : a.val.2 ≠ 0) (p : FrameRegularity.Patch false (.graph a ha)) :
    let w := chart false (.graph a ha) p.val
    ‖KYBall.Inputs.mu G i p.val‖ =
      KYBall.HarmonicBasis.scale G * ‖numerator i w‖ /
        (‖w ^ 5 - w‖ * G.rho false (.graph a ha) p) := by
  let k : Kind := .graph a ha
  let w := chart false k p.val
  have hw : w ∈ parameters k := by
    change w ∈ (parameters k : Set ℂ)
    rw [← chart_target false k]
    exact (chart false k).map_source p.property
  have hAlpha : QuadraticDifferential.alpha k w ^ 2 = 1 / (w ^ 5 - w) := by
    simpa [k, QuadraticDifferential.coefficient, QuadraticDifferential.weight] using
      (T3QuadraticDictionary.monomial_graph 0 a ha w hw)
  have hX : QuadraticDifferential.X k w = w := rfl
  let F := KYBall.HarmonicBasis.mu G i
  have hChart : ‖KYBall.HarmonicBasis.selected G i p.val‖ =
      ‖WPNativeBeltramiField.coefficients F.val false k p‖ := by
    simpa only [F, KYBall.HarmonicBasis.mu, KYBall.HarmonicBasis.selected,
      T3QuadraticDictionary.field_coefficients] using
      (BeltramiEnergy.selected_norm_in_chart MeasurableFrame.canonicalCover
        (WPNativeBeltramiField.coefficients F.val)
        (WPNativeBeltramiField.compatible F.val F.property.1) false k p.val p.property)
  have hs : 0 ≤ KYBall.HarmonicBasis.scale G := inv_nonneg.mpr (Real.sqrt_nonneg _)
  change ‖KYBall.Inputs.mu G i p.val‖ = KYBall.HarmonicBasis.scale G * ‖numerator i w‖ /
    (‖w ^ 5 - w‖ * G.rho false k p)
  rw [selected_axis, hChart, KYBall.HarmonicChart.mu_in_chart]
  change ‖((KYBall.HarmonicBasis.scale G : ℂ) * conj (QuadraticDifferential.alpha k w ^ 2) /
    (G.rho false k p : ℂ)) * (KYBall.HarmonicCoordinates.chartSign false i : ℂ) *
      conj (numerator i (QuadraticDifferential.X k w))‖ = _
  have hSign : KYBall.HarmonicCoordinates.chartSign false i = 1 := by
    simp [KYBall.HarmonicCoordinates.chartSign]
  simp only [hAlpha, hX, hSign, norm_mul, norm_div,
    norm_conj, norm_real, Real.norm_eq_abs, abs_of_nonneg hs, abs_of_pos (G.positive false k p),
    ofReal_one, norm_one, mul_one]
  simp only [div_eq_mul_inv, one_mul, mul_inv_rev]
  ring

/-- The inverse scale of the raw field on the marked metric.
The raw field has norm equal to this multiple of the WP-normalized axis. -/
def rawScale (G : Geometry) (C : ℝ) : ℝ := (C * KYBall.HarmonicBasis.scale G)⁻¹

/-- The marked graph metric gives exactly the Frobenius field norm.
The square makes the signed imaginary axis and the real axis agree here. -/
theorem graph_norm (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) (e : ℍ ≃ᵢ ℍ) (a : Affine)
    (ha : a.val.2 ≠ 0) {C : ℝ} (hC : 0 < C) {ζ z m : ℂ}
    (hζ : ‖ζ‖ < 1) (hz : z ≠ 0) (hW : (z ^ 4).re < 1)
    (hp : diskMap G F e ζ ∈ (chart false (.graph a ha)).source)
    (hAt : (chart false (.graph a ha) : Space → ℂ) (diskMap G F e ζ) = z)
    (hm : HasDerivAt ((chart false (.graph a ha) : Space → ℂ) ∘ diskMap G F e) m ζ)
    (hGerm : squareInverse C ∘ ((chart false (.graph a ha) : Space → ℂ) ∘ diskMap G F e)
      =ᶠ[𝓝 ζ] fun u : ℂ => u ^ 2) (i : Fin 3) :
    rawScale G C * ‖KYBall.Inputs.mu G i (diskMap G F e ζ)‖ = ‖closedEta ζ z i‖ := by
  have hRead := selected_graph_norm G i a ha ⟨diskMap G F e ζ, hp⟩
  dsimp only at hRead
  rw [hAt] at hRead
  have hMetric := KYBall.KYNativeZMetric.graph_density G F e false (.graph a ha) hC hζ hz hW hp hAt hm hGerm
  have hPoly : ‖z ^ 5 - z‖ = ‖z‖ * ‖1 - z ^ 4‖ := by
    rw [show z ^ 5 - z = -(z * (1 - z ^ 4)) by ring, norm_neg, norm_mul]
  have hRe : 0 < (1 - z ^ 4).re := by
    simpa only [sub_re, one_re] using sub_pos.mpr hW
  have hBase : 1 - z ^ 4 ≠ 0 := Complex.ne_zero_of_re_pos hRe
  have hs : 0 < KYBall.HarmonicBasis.scale G := inv_pos.mpr (T3NativeWPUnits.scale_pos G)
  have hRaw : (1 - ‖ζ‖ ^ 2) ^ 2 = ‖(1 - ‖ζ‖ ^ 2 : ℝ)‖ ^ 2 := by
    rw [Real.norm_eq_abs, sq_abs]
  rw [hRead, hMetric, hPoly, rawScale]
  simp only [closedEta, norm_mul, norm_pow, norm_conj, norm_neg, norm_real, ← hRaw,
    div_eq_mul_inv, one_mul, mul_inv_rev, inv_inv]
  field_simp [hs.ne', hC.ne', norm_ne_zero_iff.mpr hz, norm_ne_zero_iff.mpr hBase]

/-- Pointwise native attachment of the n2 row on the open forward square. -/
theorem n2_pullback (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) (e : ℍ ≃ᵢ ℍ)
    {C q t : ℝ} (hC : 0 < C) (hGerm : KYBall.KYNativeZIntegral.MarkedInverseOnSquare G F e C)
    (hq : q ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1) :
    n2 C q t =
      96 * KYBall.KYNativeZIntegral.pullback C
        (fun p => rawScale G C ^ 2 * KYBall.Inputs.S G p / 3) (q, t) := by
  let p := recordPoint q t
  let hP := recordPoint_mem hq ht
  let a := NativeConeWPRecordPoint.center p hP
  let k : Kind := .graph a.1 a.2
  obtain ⟨ζ, m, hζ, hPoint, hDeriv, hInverse⟩ := hGerm q t hq ht
  change diskMap G F e ζ = inclusion false a.1 at hPoint
  have hSrc : diskMap G F e ζ ∈ (chart false k).source := by
    rw [hPoint]
    exact NativeConeWPRecordPoint.center_mem p hP
  have hAt : (chart false k : Space → ℂ) (diskMap G F e ζ) = branch q t := by
    rw [hPoint]
    have hLocus : a.1 ∈ locus k := (UnbranchedChart.center_mem _ _ a.1.property a.2).2
    rw [chart_apply, affine_at k ⟨a.1, hLocus⟩]
    have hv : a.1.val.1 = ThinPartGnomonicChamber.chamberPoint p :=
      congrArg Prod.fst (ThinPartChamberSheets.parameter_val false _
        (ThinPartGnomonicChamber.chamberPoint_bijOn.1 hP))
    exact hv.trans (recordPoint_readout hq ht)
  have hSheet : (sheet).symm (ThinPartRealModel.coordinates (branch q t)) = inclusion false a.1 := by
    rw [← recordPoint_readout hq ht]
    rw [ThinPartPromotedSheets.charts_inverse, ContinuousLinearEquiv.symm_apply_apply] <;> rfl
  have hNonzero : branch q t ≠ 0 := by
    apply norm_ne_zero_iff.mp
    rw [KYBall.KYNativeZShortDensity.branch_norm]
    exact (div_pos (mul_pos (sq_pos_of_pos hq.1) (Real.sqrt_pos.mpr (by positivity)))
      (by unfold KYBall.KYNativeZChart.length; positivity : 0 < 1 + KYBall.KYNativeZChart.length q t)).ne'
  have hW := KYBall.KYNativeZShortDensity.branch_fourth_re_lt_one
    (Ioo_subset_Icc_self hq) (Ioo_subset_Icc_self ht)
  have hRadius := KYBall.KYNativeZDiskRadius.norm_eq_of_inverse_germ hC hAt hInverse
  have hNorm (i : Fin 3) :
      ‖closedEta (disk C q t) (branch q t) i‖ =
        rawScale G C * ‖KYBall.Inputs.mu G i (diskMap G F e ζ)‖ := by
    rw [(graph_norm G F e a.1 a.2 hC hζ hNonzero hW hSrc hAt hDeriv hInverse i)]
    simp only [closedEta, hRadius]
  simp only [n2, hNorm, mul_pow, ← Finset.mul_sum, KYBall.KYNativeZIntegral.pullback,
    hSheet, hPoint, KYBall.Inputs.S]
  ring

end Bolza.Ac0060KyNineIntegrands.Native
