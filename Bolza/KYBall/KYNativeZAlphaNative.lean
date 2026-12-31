/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.BigOperators.Fin
import Bolza.KYBall.KYNativeZTotalAE
import Bolza.KYBall.KYNativeZQ1Graph
import Bolza.KYBall.KYNativeZGraphGerm
import Bolza.KYBall.KYNativeZMarkedDerivativeReadout
import Bolza.KYBall.KYNativeZDerivativeField
import Bolza.KYBall.KYNativeZDerivativeChartTrace
import Bolza.KYBall.KYNativeZDerivativeRealContinuity
import Bolza.KYBall.KYNativeZValueRowsNative
import Bolza.KYBall.SignedAlphaLabels
import Bolza.KYBall.SignedBoundsNative

/-! The signed raw `alpha` integral and normalized splitting interval
on the marked native trial. The weak trial symmetries use the almost-everywhere
total integral. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.KYNativeZAlphaNative

open Complex CurveAtlas GluedCurve Set Filter Topology MeasureTheory
open scoped ComplexConjugate UpperHalfPlane BigOperators Topology
open WPNativeBolzaEvaluation (Geometry S_B)
open GeneratorTransport (Generator)
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2FMetricTransport.Base (BiholomorphicComparison)
open OctagonMarkedInterior (point)
open OctagonTriangleInteriors (reflectedRegion)
open NativeMarkedClosedChamber (CenterMark MidpointMark closedSeed_boundaryValues)
open NativeMarkedInverseContinuation (chamber coordinate)
open NativeMarkedDiskCoframe (diskMap)
open NativeMarkedTrialC1 (trial)
open NativeChamberFirstSheet (firstInclusion firstInclusion_openEmbedding)
open NativeChamberLabels (LX LZ LR LC LQ)
open ThinPartCoordinateChambers (Label motion motion_apply)
open ThinPartFermi (Plane)
open TrialCertificate.SquareChart (square)
open ThinPartVertexGaussTensor (tensorIntegral)
open NativeTrialTestSupport (classicalGradient)
open KYInverseSchwarzRows (squareInverse)
open KYFrobeniusClosedField (closedEta)
open KYNativeZChart (disk branch)
open KYNativeZRecordPoint (recordPoint recordPoint_mem)
open KYNativeZDerivativeRows (realX realY realZ)
open KleinDiskCoframe (fullCoframe)
open SignedAlphaCyclic (rawDirection)
open BoundCertificate.Beltrami (splittingDirection)
open BoundCertificate.NativeVariation (coefficient q1)
open BoundCertificate.Splitting (trialAlpha)
open Bolza.Ac0060KyNineIntegrands.Native (rawScale)
open private coordinates_unit from Bolza.KYBall.NativeMarkedClosedChamber
open private branch_partner from Bolza.KYBall.KYNativeZEllipseDensity
open private generator_order quarter_order from Bolza.KYBall.SignedAlphaLabels

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

local notation "sheet" => ThinPartPromotedSheets.charts firstInclusion firstInclusion_openEmbedding 0
local notation "crd" => SphereGeneratorAction.coordinates
local notation "coords" => ThinPartRealModel.coordinates
local notation "deck" => NativeChamberSheetBudgets.hyperellipticDiffeo
local notation "μ[" G "]" => BolzaSpectralInput.nativeVolume G
local notation "d" => LocalMaximalityCurveH1Coefficient.raw MeasurableFrame.canonicalCover

/-- The contraction of one field component with two half coframes. -/
theorem half_contraction (η x y : ℂ) : -8 * (I * (η * (x / 2) * (y / 2))).re = 2 * (η * x * y).im := by
  rw [show I * (η * (x / 2) * (y / 2)) = I * (η * x * y) * ((1 / 4 : ℝ) : ℂ) by push_cast; ring, re_mul_ofReal, I_mul_re]
  ring

/-- The classical density of the signed row: the raw imaginary field times two classical half gradients, as a cyclic mean. -/
def alphaDensity (G : Geometry) {N : Normalization} (F : BiholomorphicComparison (octagonQuotient N))
    (hc : CenterMark F) (hm : MidpointMark F) (c : ℝ) (p : Space) : ℝ :=
  (1 / 3) * ∑ i : Fin 3, -8 * (rawDirection G (rawScale G c) (i + 2) p *
    d G.rho (classicalGradient G (trial G F hc hm (i + 1))) p * d G.rho (classicalGradient G (trial G F hc hm (i + 1 + 1))) p).re

section Native
variable (G : Geometry) {N : Normalization} (F : BiholomorphicComparison (octagonQuotient N))
variable (hc : CenterMark F) (hm : MidpointMark F)

section Square
variable (e : ℍ ≃ᵢ ℍ) (heCoord : ∀ z, crd (point G F (e z)) = crd (point G F z))
variable (H : reflectedRegion ≃ₜ (sheet).source) (hH : ∀ z : reflectedRegion, (H z : Space) = point G F (e z))
variable (he : e = 1 ∨ e = R2EOctagonBelyiSide.Action.rotation ^ 4) {c : ℝ} (hc₃ : 3 ≤ c) {ζ₀ : ℂ} (hζ₀ : ζ₀ ∈ chamber)
variable (hStart : squareInverse c ∘ coordinate G F e =ᶠ[𝓝 ζ₀] fun w : ℂ => w ^ 2)
include heCoord hH he hc₃ hζ₀ hStart

/-- **The raw row `alpha` is the pullback of the classical signed density** at each point of the open square. -/
theorem alpha_pullback {q t : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1) :
    (KYNativeZDerivativeChart.alpha c q t).re = 96 * KYNativeZIntegral.pullback c (alphaDensity G F hc hm c) (q, t) := by
  have hcPos : 0 < c := (by norm_num : (0 : ℝ) < 3).trans_le hc₃
  have hq' := Ioo_subset_Icc_self hq
  have ht' := Ioo_subset_Icc_self ht
  let a := NativeConeWPRecordPoint.center (recordPoint q t) (recordPoint_mem hq ht)
  obtain ⟨m, hz, hCover, hSrc, hAt, hDeriv, hGerm⟩ :=
    KYNativeZGraphGerm.disk_graph_germ G F e H hH hcPos hq ht he hζ₀ hStart
  have hNonzero : branch q t ≠ 0 := by
    apply norm_ne_zero_iff.mp
    rw [KYNativeZShortDensity.branch_norm]
    exact (div_pos (mul_pos (sq_pos_of_pos hq.1) (Real.sqrt_pos.mpr (by positivity)))
      (by unfold KYNativeZChart.length; positivity : 0 < 1 + KYNativeZChart.length q t)).ne'
  have hW := KYNativeZShortDensity.branch_fourth_re_lt_one hq' ht'
  obtain ⟨hX, hY, hZ⟩ := KYNativeZMarkedDerivativeReadout.trial_coframes G F hc hm e heCoord H hH hcPos hq ht he hζ₀ hStart
  dsimp only at hX hY hZ
  have hTerm (k i j : Fin 3) :
      rawDirection G (rawScale G c) k (diskMap G F e (disk c q t)) *
          d G.rho (classicalGradient G (trial G F hc hm (i + 1))) (diskMap G F e (disk c q t)) *
          d G.rho (classicalGradient G (trial G F hc hm (j + 1))) (diskMap G F e (disk c q t)) =
        I * (closedEta (disk c q t) (branch q t) k * (fullCoframe (trial G F hc hm (i + 1) ∘ diskMap G F e) (disk c q t) / 2) *
          (fullCoframe (trial G F hc hm (j + 1) ∘ diskMap G F e) (disk c q t) / 2)) := by
    have h := KYNativeZQ1Graph.disk_product G F e a.1 a.2 hcPos hz hNonzero hW hSrc hAt hDeriv hGerm k _ _
      (NativeMarkedTrialAdmission.contMDiff_trial G F hc hm (i + 1)) (NativeMarkedTrialAdmission.contMDiff_trial G F hc hm (j + 1))
    dsimp only at h
    rw [← h]
    simp only [rawDirection, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
    ring
  have h₀ := hTerm 2 0 1
  have h₁ := hTerm 0 1 2
  have h₂ := hTerm 1 2 0
  rw [hX, hY] at h₀
  rw [hY, hZ] at h₁
  rw [hZ, hX] at h₂
  have hDensity : alphaDensity G F hc hm c (diskMap G F e (disk c q t)) = (1 / 3) *
      (2 * (closedEta (disk c q t) (branch q t) 2 * realX (disk c q t) * realY (disk c q t)).im +
        2 * (closedEta (disk c q t) (branch q t) 0 * realY (disk c q t) * realZ (disk c q t)).im +
        2 * (closedEta (disk c q t) (branch q t) 1 * realZ (disk c q t) * realX (disk c q t)).im) := by
    rw [← half_contraction, ← half_contraction, ← half_contraction, ← h₀, ← h₁, ← h₂, alphaDensity, Fin.sum_univ_three]
    rfl
  obtain ⟨fX, fY, fZ⟩ := KYNativeZDerivativeField.real_components hcPos.le hq' ht'
  rw [branch_partner, KYNativeZDerivativeChart.fieldFactor_conj hcPos.le hq' ht'] at fX fY fZ
  rw [KYNativeZDerivativeChartTrace.alpha_real hc₃ hq' ht', ofReal_re, KYNativeZDerivativeChartTrace.alphaReal, fX, fY, fZ,
    KYNativeZIntegral.pullback, ← hCover, hDensity, add_im, add_im]
  ring

end Square

/-! ### The laws of the weak trial columns -/

variable {A : ThinPartAmbientL2.Cover G.group G.disjoint} (u : Fin 3 → Reference.H1 G A)
variable (hu : ∀ i, ∀ᵐ p ∂μ[G], Reference.value G A (u i) p = trial G F hc hm (i + 1) p)

/-- The trial under the antiholomorphic reflection. -/
theorem trial_reflection (i : Fin 3) (p : Space) :
    trial G F hc hm (i + 1) (GlobalReflection.homeomorph p) = GlobalReflection.sign i * trial G F hc hm (i + 1) p := by
  unfold trial
  rw [NativeChamberLabels.reflection_coordinates, OctagonTrialFold.extend_motion (closedSeed_boundaryValues G F hc hm) (coordinates_unit p),
    NativeChamberLabels.motion_LR]
  fin_cases i <;> simp [GlobalReflection.sign]

include hu

/-- A pointwise law of the marked trial under a map that keeps the volume is a law of the weak columns. -/
theorem value_law {φ : Space → Space} (hφ : MeasurePreserving φ μ[G] μ[G]) {i j : Fin 3} {s : ℝ}
    (h : ∀ p, trial G F hc hm (i + 1) (φ p) = s * trial G F hc hm (j + 1) p) :
    (fun p => Reference.value G A (u i) (φ p)) =ᵐ[μ[G]] fun p => s * Reference.value G A (u j) p := by
  filter_upwards [hφ.quasiMeasurePreserving.ae (hu i), hu j] with p h₁ h₂
  rw [h₁, h₂, h]

theorem generator_law (g : Generator) (i : Fin 3) :
    (fun p => Reference.value G A (u i) (g.homeomorph p)) =ᵐ[μ[G]]
      fun p => (SignedAlphaHolomorphic.rotation g).sign i * Reference.value G A (u (NativeTraceCovariance.axes g i)) p :=
  value_law G F hc hm u hu (T3NativeTrialLaws.generator_measurePreserving G g) fun p => by
    rw [NativeMarkedTrialSector.trial_generator, (generator_order g i).1, (generator_order g i).2]

theorem reflection_law (i : Fin 3) :
    (fun p => Reference.value G A (u i) (GlobalReflection.homeomorph p)) =ᵐ[μ[G]]
      fun p => GlobalReflection.sign i * Reference.value G A (u i) p :=
  value_law G F hc hm u hu (T3NativeReflectionAction.reflection_measurePreserving G) (trial_reflection G F hc hm i)

theorem quarter_law (i : Fin 3) :
    (fun p => Reference.value G A (u i) (GlobalQuarter.homeomorph p)) =ᵐ[μ[G]]
      fun p => IntegralMixedTransport.Rotation.quarter.sign i * Reference.value G A (u (Equiv.swap (0 : Fin 3) 1 i)) p :=
  value_law G F hc hm u hu (T3NativeQuarter.quarter_measurePreserving G) fun p => by
    rw [NativeMarkedTrialSector.trial_quarter, (quarter_order i).1, (quarter_order i).2]

theorem cycle_law (i : Fin 3) :
    (fun p => Reference.value G A (u i) (Generator.cycle.homeomorph p)) =ᵐ[μ[G]]
      (Reference.value G A (u (i + 2)) : Space → ℝ) := by
  filter_upwards [generator_law G F hc hm u hu .cycle i] with p hp
  refine hp.trans ?_
  change (1 : ℝ) * Reference.value G A (u (i + 2)) p = _
  rw [one_mul]

omit hu in
/-- The 48 label laws of a function follow from the laws of the five generator lifts. -/
theorem labels_of_generators {f : Space → ℝ}
    (hGen : ∀ g : Generator, (fun p => f (g.homeomorph p)) =ᵐ[μ[G]] f)
    (hRef : (fun p => f (GlobalReflection.homeomorph p)) =ᵐ[μ[G]] f)
    (hQuarter : (fun p => f (GlobalQuarter.homeomorph p)) =ᵐ[μ[G]] f) (a : Label) :
    ∃ D : Space ≃ᵐ Space, (∀ p, crd (D p) = motion a (crd p)) ∧
      MeasurePreserving D μ[G] μ[G] ∧ (fun p => f (D p)) =ᵐ[μ[G]] f := by
  have one (b : Label) (D : Space ≃ₜ Space) (hD : ∀ p, crd (D p) = motion b (crd p))
      (hμ : MeasurePreserving (D : Space → Space) μ[G] μ[G]) (hf : (fun p => f (D p)) =ᵐ[μ[G]] f) :
      ∃ D : Space ≃ᵐ Space, (∀ p, crd (D p) = motion b (crd p)) ∧
        MeasurePreserving D μ[G] μ[G] ∧ (fun p => f (D p)) =ᵐ[μ[G]] f := ⟨D.toMeasurableEquiv, hD, hμ, hf⟩
  refine NativeChamberLabels.generate {b | ∃ D : Space ≃ᵐ Space, (∀ p, crd (D p) = motion b (crd p)) ∧
    MeasurePreserving D μ[G] μ[G] ∧ (fun p => f (D p)) =ᵐ[μ[G]] f} ?_ ?_ ?_ ?_ ?_ ?_ a
  · rintro b ⟨D, hD, hμD, hfD⟩ k ⟨E, hE, hμE, hfE⟩
    refine ⟨E.trans D, fun p => ?_, hμD.comp hμE, (hμE.quasiMeasurePreserving.ae_eq_comp hfD).trans hfE⟩
    change crd (D (E p)) = _
    rw [hD, hE, NativeChamberLabels.motion_mul]
  · exact one LX Generator.reciprocal.homeomorph
      (fun p => (SphereGeneratorAction.coordinate_matrix .reciprocal p).trans (NativeChamberLabels.motion_LX _).symm)
      (T3NativeTrialLaws.generator_measurePreserving G .reciprocal) (hGen .reciprocal)
  · exact one LZ Generator.negation.homeomorph
      (fun p => (SphereGeneratorAction.coordinate_matrix .negation p).trans (NativeChamberLabels.motion_LZ _).symm)
      (T3NativeTrialLaws.generator_measurePreserving G .negation) (hGen .negation)
  · exact one LR GlobalReflection.homeomorph NativeChamberLabels.reflection_coordinates
      (T3NativeReflectionAction.reflection_measurePreserving G) hRef
  · exact one LC Generator.cycle.homeomorph
      (fun p => (SphereGeneratorAction.coordinate_matrix .cycle p).trans (NativeChamberLabels.motion_LC _).symm)
      (T3NativeTrialLaws.generator_measurePreserving G .cycle) (hGen .cycle)
  · exact one LQ GlobalQuarter.homeomorph
      (fun p => (GlobalQuarter.coordinate_law p).trans (NativeChamberLabels.motion_LQ _).symm)
      (T3NativeQuarter.quarter_measurePreserving G) hQuarter

/-- The weak signed density and the classical density are the same almost everywhere. -/
theorem density_ae (c : ℝ) : SignedAlphaCyclic.density (rawScale G c) u =ᵐ[μ[G]] alphaDensity G F hc hm c := by
  have h (i : Fin 3) : coefficient (G := G) (A := A) (u i) =ᵐ[μ[G]] d G.rho (classicalGradient G (trial G F hc hm (i + 1))) :=
    LocalMaximalityCurveH1Coefficient.raw_congr_ae MeasurableFrame.canonicalCover G.rho μ[G] _ _
      (NativeTrialTestSupport.gradient_of_c1_value G A (u i) _ (NativeMarkedTrialAdmission.contMDiff_trial G F hc hm (i + 1)) (hu i))
  filter_upwards [h 0, h 1, h 2] with p h₀ h₁ h₂
  have hAll (i : Fin 3) : coefficient (G := G) (A := A) (u i) p = d G.rho (classicalGradient G (trial G F hc hm (i + 1))) p := by
    fin_cases i
    exacts [h₀, h₁, h₂]
  change (1 / 3 : ℝ) * ∑ i : Fin 3, -8 * (rawDirection G (rawScale G c) (i + 2) p * coefficient (G := G) (A := A) (u i) p *
    coefficient (G := G) (A := A) (u (i + 1)) p).re = _
  simp only [hAll]
  rfl

/-! ### The integral -/

variable (e : ℍ ≃ᵢ ℍ) (heCoord : ∀ z, crd (point G F (e z)) = crd (point G F z))
variable (H : reflectedRegion ≃ₜ (sheet).source) (hH : ∀ z : reflectedRegion, (H z : Space) = point G F (e z))
variable (he : e = 1 ∨ e = R2EOctagonBelyiSide.Action.rotation ^ 4) {c : ℝ} {ζ₀ : ℂ} (hζ₀ : ζ₀ ∈ chamber)
variable (hStart : squareInverse c ∘ coordinate G F e =ᶠ[𝓝 ζ₀] fun w : ℂ => w ^ 2)
variable (hCap : ∀ᵐ p ∂μ[G], Inputs.S G p ≤ 2 * (0.378 : ℝ) ^ 2)
include heCoord hH he hζ₀ hStart hCap

/-- **The square integral of the raw row `alpha` is the ordered native entry** of the raw splitting direction on the trial columns. -/
theorem integral_alpha (hc₃ : 3 ≤ c) :
    tensorIntegral (fun p : Plane => (KYNativeZDerivativeChart.alpha c p.1 p.2).re) 0 1 0 1 =
      q1 (G := G) (A := A) (rawScale G c • splittingDirection G) (u 0) (u 1) := by
  let f := SignedAlphaCyclic.density (rawScale G c) u
  have hf : f =ᵐ[μ[G]] alphaDensity G F hc hm c := density_ae G F hc hm u hu c
  have hInt : Integrable f μ[G] := SignedAlphaCyclic.density_integrable (rawScale G c) u hCap
  have transfer {φ : Space → Space} (hφ : MeasurePreserving φ μ[G] μ[G]) (h : (fun p => f (φ p)) =ᵐ[μ[G]] f) :
      (fun p => alphaDensity G F hc hm c (φ p)) =ᵐ[μ[G]] alphaDensity G F hc hm c :=
    ((hφ.quasiMeasurePreserving.ae_eq_comp hf).symm.trans h).trans hf
  have hGen (g : Generator) := transfer (T3NativeTrialLaws.generator_measurePreserving G g)
    (SignedAlphaHolomorphic.density_generator g (rawScale G c) u (generator_law G F hc hm u hu g))
  have hTotal := KYNativeZTotalAE.total_integral_ae G F e hc₃ (KYNativeZInverseSquare.on_square G F e c he H hH hζ₀ hStart)
    (alphaDensity G F hc hm c) (hInt.congr hf)
    (transfer (KYNativeZTotalAE.deck_preserving G) (by
      simpa only [NativeChamberSheetBudgets.hyperellipticDiffeo_apply] using
        SignedAlphaDeck.density_deck_ae (rawScale G c) u (generator_law G F hc hm u hu .reciprocal)))
    (labels_of_generators G hGen
      (transfer (T3NativeReflectionAction.reflection_measurePreserving G)
        (SignedAlphaReflection.density_reflection (rawScale G c) u (reflection_law G F hc hm u hu)))
      (transfer (T3NativeQuarter.quarter_measurePreserving G)
        (SignedAlphaHolomorphic.density_quarter (rawScale G c) u (quarter_law G F hc hm u hu))))
    (fun p : Plane => (KYNativeZDerivativeChart.alpha c p.1 p.2).re)
    (fun p hp => (alpha_pullback G F hc hm e heCoord H hH he hc₃ hζ₀ hStart hp.1 hp.2).symm)
    (KYNativeZDerivativeRealContinuity.real_rows_continuous hc₃).alpha
  rw [← hTotal, ← integral_congr_ae hf]
  exact SignedAlphaCyclic.integral_density_eq_entry (rawScale G c) u hCap (cycle_law G F hc hm u hu)

/-- **`trialAlpha` of the normalized columns is `alpha / (m ^ 2 * n)`**, with `n` the raw field scale. The sign of `a` is free. -/
theorem trialAlpha_eq (hc₃ : 3 ≤ c) {a m : ℝ} (hScale : a ^ 2 * m ^ 2 = 1) (hn : 0 < rawScale G c) :
    trialAlpha (G := G) (A := A) (fun i => a • u i) =
      tensorIntegral (fun p : Plane => (KYNativeZDerivativeChart.alpha c p.1 p.2).re) 0 1 0 1 / (m ^ 2 * rawScale G c) := by
  have hRaw := SignedBoundsNative.trialAlpha_eq_raw_div (G := G) (A := A) u 1 (rawScale G c) one_pos hn hCap
  rw [← integral_alpha G F hc hm u hu e heCoord H hH he hζ₀ hStart hCap hc₃, one_pow, one_mul] at hRaw
  simp only [inv_one, one_smul] at hRaw
  obtain ⟨B, hB, _⟩ := BoundCertificate.NativeVariation.q1_bilinear (G := G) (A := A) (splittingDirection G) 0.378 (by norm_num)
    (BoundCertificate.Beltrami.splitting_measurable G).aestronglyMeasurable (BoundCertificate.Beltrami.splitting_cap G hCap)
  have hSquare : trialAlpha (G := G) (A := A) (fun i => a • u i) = a ^ 2 * trialAlpha (G := G) (A := A) u := by
    change q1 (G := G) (A := A) (splittingDirection G) (a • u 0) (a • u 1) =
      a ^ 2 * q1 (G := G) (A := A) (splittingDirection G) (u 0) (u 1)
    rw [← hB, ← hB]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
  have hm₂ : m ^ 2 ≠ 0 := right_ne_zero_of_mul_eq_one hScale
  rw [hSquare, hRaw, eq_div_iff (mul_ne_zero hm₂ hn.ne')]
  field_simp
  linear_combination tensorIntegral (fun p : Plane => (KYNativeZDerivativeChart.alpha c p.1 p.2).re) 0 1 0 1 * hScale

/-- **The premise of `Splitting.splitting_of_trial_interval` from the seven checked Gauss sums**, on the unit-mass marked trial. -/
theorem alpha_interval_of_sums {a : ℝ} (hUnit : ∀ i : Fin 3, (∫ p, (a * trial G F hc hm (i + 1) p) ^ 2 ∂μ[G]) = 1)
    (hS : S_B) (hScale : KYNativeZNineSums.Scale c) (hSums : KYNativeZNineClose.SevenSums c) :
    -2.0009 < trialAlpha (G := G) (A := A) (fun i => a • u i) ∧ trialAlpha (G := G) (A := A) (fun i => a • u i) < -2.0001 := by
  have hc₃ := KYNativeZNineSums.three_le hScale
  have hGerm := KYNativeZInverseSquare.on_square G F e c he H hH hζ₀ hStart
  let mass := tensorIntegral (KYNativeZMassSum.massIntegrand c) 0 1 0 1
  have hMass := KYNativeZMassEndpoint.component_mass_tolerance_certified G F e H hH hc hm he 0
  rw [KYNativeZMassNative.component_integral G F e H hH hc₃ he hζ₀ hStart (KYNativeZMassContinuity.continuousOn_mass hc₃) 0] at hMass
  have hPos : 0 < mass := by
    change |mass - 2.796507| ≤ 0.0000500272 at hMass
    linarith only [(abs_le.mp hMass).1]
  have hMassEq : (Real.sqrt mass) ^ 2 = mass := Real.sq_sqrt hPos.le
  have hn : 0 < rawScale G c := inv_pos.mpr (mul_pos (by linarith only [hc₃]) (inv_pos.mpr (T3NativeWPUnits.scale_pos G)))
  have hField := KYNativeZN2CheckedSum.rawScale_tolerance G hS F e hScale hGerm
  rw [trialAlpha_eq G F hc hm u hu e heCoord H hH he hζ₀ hStart hCap hc₃
    (KYNativeZValueRowsNative.scale_eq G F hc hm e heCoord H hH he hc₃ hζ₀ hStart hUnit hMassEq) hn]
  exact (KYNativeZNineClose.row_inequalities hSums (KYNativeZNineRowInputs.inputs_of_scale hScale) (Real.sqrt_pos.2 hPos) hn
    (by rw [hMassEq]; exact hMass) hField).1

end Native

end Bolza.KYBall.KYNativeZAlphaNative

#print axioms Bolza.KYBall.KYNativeZAlphaNative.half_contraction
#print axioms Bolza.KYBall.KYNativeZAlphaNative.alpha_pullback
#print axioms Bolza.KYBall.KYNativeZAlphaNative.trial_reflection
#print axioms Bolza.KYBall.KYNativeZAlphaNative.labels_of_generators
#print axioms Bolza.KYBall.KYNativeZAlphaNative.density_ae
#print axioms Bolza.KYBall.KYNativeZAlphaNative.integral_alpha
#print axioms Bolza.KYBall.KYNativeZAlphaNative.trialAlpha_eq
#print axioms Bolza.KYBall.KYNativeZAlphaNative.alpha_interval_of_sums
