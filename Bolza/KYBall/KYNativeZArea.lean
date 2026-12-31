/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZMetric
import Bolza.KYBall.KYNativeZDiskRadius
import Bolza.KYBall.KYNativeZShortDensity
import Bolza.KYBall.KYNativeZRecordPoint

/-! Express the first-sheet Gram area in the forward square coordinates. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZArea

open Complex Set Filter Topology GluedCurve CurveAtlas
open WPNativeBolzaEvaluation (Geometry)
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2FMetricTransport.Base (BiholomorphicComparison)
open NativeMarkedDiskCoframe (diskMap)
open KYInverseSchwarzRows (squareInverse lowerEuler)
open KYNativeZChart (branch disk length)
open KYNativeZRecordPoint (recordPoint recordPoint_mem recordPoint_gram)
open TrialCertificate.SquareChart (jacobian)
open ThinPartRealModel (coordinates)
open scoped UpperHalfPlane

/-- The one-copy area density with respect to the forward square variables. -/
def density (C q t : ℝ) : ℝ :=
  2 * q / (Real.sqrt (1 + t ^ 2) * length q t * (1 + length q t) *
    (C * ‖1 - branch q t ^ 4‖ * ‖lowerEuler (branch q t ^ 4)‖ ^ 4 *
      (1 - ‖disk C q t‖ ^ 2) ^ 2))

/-- The local inverse law at the graph point determines the real
Gram area, including the change to the forward square. -/
theorem gram_weight (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) (e : ℍ ≃ᵢ ℍ)
    {C q t : ℝ} (hC : 0 < C) (hq : q ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1)
    {ζ m : ℂ} (hζ : ‖ζ‖ < 1) :
    let p := recordPoint q t
    let hp := recordPoint_mem hq ht
    let a := NativeConeWPRecordPoint.center p hp
    let k : Kind := .graph a.1 a.2
    let f := (chart false k : Space → ℂ) ∘ diskMap G F e
    diskMap G F e ζ = inclusion false a.1 →
    HasDerivAt f m ζ →
    squareInverse C ∘ f =ᶠ[𝓝 ζ] (fun u : ℂ => u ^ 2) →
    (2 * q * jacobian (q ^ 2, t)) *
        NativeChamberRecordDensity.gramDensity G (coordinates (branch q t)) = density C q t := by
  dsimp only
  intro hpoint hm he
  let p := recordPoint q t
  let hp := recordPoint_mem hq ht
  let a := NativeConeWPRecordPoint.center p hp
  let k : Kind := .graph a.1 a.2
  have hsrc : diskMap G F e ζ ∈ (chart false k).source := by
    rw [hpoint]
    exact NativeConeWPRecordPoint.center_mem p hp
  have hAt : (chart false k : Space → ℂ) (diskMap G F e ζ) = branch q t := by
    rw [hpoint]
    have hLocus : a.1 ∈ locus k := (UnbranchedChart.center_mem _ _ a.1.property a.2).2
    rw [chart_apply, affine_at k ⟨a.1, hLocus⟩]
    have hv : a.1.val.1 = ThinPartGnomonicChamber.chamberPoint p :=
      congrArg Prod.fst (ThinPartChamberSheets.parameter_val false _
        (ThinPartGnomonicChamber.chamberPoint_bijOn.1 hp))
    exact hv.trans (KYNativeZRecordPoint.recordPoint_readout hq ht)
  have hnonzero : branch q t ≠ 0 := by
    apply norm_ne_zero_iff.mp
    rw [KYNativeZShortDensity.branch_norm]
    exact (div_pos (mul_pos (sq_pos_of_pos hq.1) (Real.sqrt_pos.mpr (by positivity)))
      (by unfold length; positivity : 0 < 1 + length q t)).ne'
  have hW := KYNativeZShortDensity.branch_fourth_re_lt_one
    (Ioo_subset_Icc_self hq) (Ioo_subset_Icc_self ht)
  have hR := KYNativeZDiskRadius.norm_eq_of_inverse_germ hC hAt he
  have hMetric := KYNativeZMetric.graph_density G F e false k hC hζ hnonzero hW hsrc hAt hm he
  rw [← hR] at hMetric
  have hρ : NativeConeWPRecordPoint.metricCoefficient G p hp =
      G.rho false k ⟨diskMap G F e ζ, hsrc⟩ := by
    change G.rho false k ⟨inclusion false a.1, NativeConeWPRecordPoint.center_mem p hp⟩ = _
    exact congrArg (G.rho false k) (Subtype.ext hpoint.symm)
  rw [KYNativeZPlanarAlignment.planar_weight, recordPoint_gram G hq ht, hρ, hMetric]
  unfold density
  rw [show C * ‖branch q t‖ * ‖1 - branch q t ^ 4‖ * ‖lowerEuler (branch q t ^ 4)‖ ^ 4 *
      (1 - ‖disk C q t‖ ^ 2) ^ 2 =
    ‖branch q t‖ * (C * ‖1 - branch q t ^ 4‖ * ‖lowerEuler (branch q t ^ 4)‖ ^ 4 *
      (1 - ‖disk C q t‖ ^ 2) ^ 2) by ring]
  exact KYNativeZShortDensity.short_weight hq.1 _

end Bolza.KYBall.KYNativeZArea

#print axioms Bolza.KYBall.KYNativeZArea.gram_weight
