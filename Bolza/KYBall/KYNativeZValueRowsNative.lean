/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Batteries.Tactic.OpenPrivate
import Bolza.KYBall.KYNativeZCenteredTrial
import Bolza.KYBall.KYNativeZMassEndpoint
import Bolza.KYBall.KYNativeZN2CheckedSum
import Bolza.KYBall.KYNativeZNineRowInputs
import Bolza.KYBall.KYNativeZDerivativeTrace
import Bolza.KYBall.KYNativeZN2Integral
import Bolza.KYBall.NativeMarkedTrialSector
import Bolza.KYBall.NativeTrialMassTransfer

/-! The native integrals of the raw rows U2 and SF, and the two trial rows that they give: `trialMass` and the three corrector masses
of `NativeFrameRemainingBounds.TrialRows`. `spread x = Σ x_i ^ 4 - (Σ x_i ^ 2) ^ 2 / 3` does not change under the 48 labels, thus
`KYNativeZTotalQuadrature.total_integral` applies as for F2. The cycle generator gives each corrector the same mass. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace Bolza.KYBall.KYNativeZValueRowsNative

open GluedCurve Set Filter Topology MeasureTheory
open scoped UpperHalfPlane BigOperators ENNReal
open WPNativeBolzaEvaluation (Geometry S_B)
open GeneratorTransport (Generator)
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2FMetricTransport.Base (BiholomorphicComparison)
open OctagonMarkedInterior (point)
open OctagonTriangleInteriors (reflectedRegion)
open NativeMarkedClosedChamber (CenterMark MidpointMark closedSeed)
open NativeMarkedInverseContinuation (chamber coordinate)
open NativeMarkedTrialC1 (trial)
open NativeMarkedTrialFrameResidual (literalColumn closedFold_ae_eq_open)
open NativeChamberFirstSheet (firstInclusion firstInclusion_openEmbedding)
open ThinPartCoordinateChambers (V Label motion motion_apply radiusSq radiusSq_motion sign sign_sq)
open OctagonTrialFold (extend normalize_exists closedChamber normalized_unique)
open OctagonTriangleReadout (openSeed)
open OctagonTrialColumns (column)
open ThinPartFermi (Plane)
open TrialCertificate.SquareChart (square)
open ThinPartVertexGaussTensor (tensorIntegral)
open KYNativeZChart (disk branch)
open KYNativeZNineValueAnalytic (sfC u2C valueRows_real)
open KYNativeZN2Integral (rawDensity rawDensity_label rawDensity_integrable)
open Bolza.Ac0060KyNineIntegrands (n2 n2C n2C_real)
open Bolza.Ac0060KyNineIntegrands.Native (n2_pullback rawScale)
open NativeTrialMassTransfer (trialMass)
open private coordinates_deck from Bolza.KYBall.NativeTrialFoldedMoments
open private first_sheet_mem from Bolza.KYBall.KYNativeZF2Native
open private diskTrial translate turn from Bolza.KYBall.KYNativeZMassSum

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

local notation "sheet" => ThinPartPromotedSheets.charts firstInclusion firstInclusion_openEmbedding 0
local notation "crd" => SphereGeneratorAction.coordinates
local notation "coords" => ThinPartRealModel.coordinates
local notation "T" => coords '' ThinPartChamberTopology.domain
local notation "μ[" G "]" => BolzaSpectralInput.nativeVolume G

/-! ### Functions of the folded column that the labels do not change -/

/-- One third of the sum of the squared differences of the three squares. -/
def spread (x : V) : ℝ :=
  ((x 1 ^ 2 - x 2 ^ 2) ^ 2 + (x 2 ^ 2 - x 0 ^ 2) ^ 2 + (x 0 ^ 2 - x 1 ^ 2) ^ 2) / 3

theorem spread_eq (x : V) : spread x = ∑ i, x i ^ 4 - radiusSq x ^ 2 / 3 := by
  simp only [spread, radiusSq, Fin.sum_univ_three]
  ring

theorem spread_motion (g : Label) (x : V) : spread (motion g x) = spread x := by
  have h (i : Fin 3) : motion g x i ^ 4 = x (g.1 i) ^ 4 := by
    rw [motion_apply, mul_pow, show sign (g.2 i) ^ 4 = (sign (g.2 i) ^ 2) ^ 2 by ring, sign_sq, one_pow, one_mul]
  rw [spread_eq, spread_eq, radiusSq_motion]
  simp only [h]
  rw [Equiv.sum_comp g.1 (fun i => x i ^ 4)]

section Invariant
variable {φ : V → ℝ} (hφ : ∀ (g : Label) (x : V), φ (motion g x) = φ x)
include hφ

theorem invariant_symm (g : Label) (x : V) : φ ((motion g).symm x) = φ x := by
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using (hφ g ((motion g).symm x)).symm

theorem invariant_perm (σ : Equiv.Perm (Fin 3)) (x : V) : φ (fun i => x (σ i)) = φ x := by
  have h : motion (σ, fun _ => false) x = fun i => x (σ i) := by
    funext i
    simp [motion_apply, sign]
  rw [← h, hφ]

/-- The folded column has the same value at the points of one label orbit, for each seed. -/
theorem folded_motion (seed : V → V) (g : Label) (x : V) :
    φ (extend seed (motion g x)) = φ (extend seed x) := by
  let a := (normalize_exists x).choose
  let b := (normalize_exists (motion g x)).choose
  have ha : motion a x ∈ closedChamber := (normalize_exists x).choose_spec
  have hb : motion b (motion g x) ∈ closedChamber := (normalize_exists (motion g x)).choose_spec
  have hb' : motion (NativeChamberLabels.mul b g) x ∈ closedChamber := by
    simpa only [NativeChamberLabels.motion_mul] using hb
  have he : motion b (motion g x) = motion a x := by
    simpa only [NativeChamberLabels.motion_mul] using normalized_unique hb' ha
  change φ ((motion b).symm (seed (motion b (motion g x)))) = φ ((motion a).symm (seed (motion a x)))
  rw [invariant_symm hφ, invariant_symm hφ, he]

/-- The closed marked trial and the open seed give the same value almost everywhere. -/
theorem trial_ae (G : Geometry) {N : Normalization} (F : BiholomorphicComparison (octagonQuotient N))
    (hc : CenterMark F) (hm : MidpointMark F) (e : ℍ ≃ᵢ ℍ)
    (heCoord : ∀ z, crd (point G F (e z)) = crd (point G F z)) (H : reflectedRegion ≃ₜ (sheet).source)
    (hH : ∀ z : reflectedRegion, (H z : Space) = point G F (e z)) :
    (fun p => φ (fun i => trial G F hc hm (i + 1) p)) =ᵐ[μ[G]]
      fun p : Space => φ (extend (openSeed H column) (crd p)) := by
  filter_upwards [closedFold_ae_eq_open G F hc hm e heCoord H hH] with p hp
  change φ (fun i => extend (closedSeed G F hc hm) (crd p) (i + 1)) = _
  rw [hp]
  let x := crd p
  let g := (normalize_exists x).choose
  let seed := openSeed H (fun q i => column q (literalColumn i))
  have hSeed (y : V) : seed y = fun i => openSeed H column y (literalColumn i) := by
    unfold seed openSeed
    split <;> simp <;> rfl
  refine (invariant_perm hφ literalColumn.symm (extend seed x)).trans ?_
  change φ ((motion g).symm (seed (motion g x))) = φ ((motion g).symm (openSeed H column (motion g x)))
  rw [invariant_symm hφ, invariant_symm hφ, hSeed]
  exact invariant_perm hφ literalColumn (openSeed H column (motion g x))

end Invariant

/-! ### The two raw densities -/

/-- The raw density of U2. -/
def rawU2 (H : reflectedRegion ≃ₜ (sheet).source) (p : Space) : ℝ := spread (extend (openSeed H column) (crd p))

/-- The raw density of SF: the raw field square times the raw trial square. -/
def rawSF (G : Geometry) (c : ℝ) (H : reflectedRegion ≃ₜ (sheet).source) (p : Space) : ℝ :=
  3 * rawDensity G c p * radiusSq (extend (openSeed H column) (crd p))

section Native
variable (G : Geometry) {N : Normalization} (F : BiholomorphicComparison (octagonQuotient N))
variable (hc : CenterMark F) (hm : MidpointMark F)

theorem trial_continuous (n : Fin 3) : Continuous (trial G F hc hm n) :=
  (NativeMarkedTrialAdmission.contMDiff_trial G F hc hm n).continuous

theorem radius_continuous : Continuous (fun p : Space => radiusSq (fun i => trial G F hc hm (i + 1) p)) :=
  continuous_finsetSum _ (fun i _ => (trial_continuous G F hc hm (i + 1)).pow 2)

theorem spread_continuous : Continuous (fun p : Space => spread (fun i => trial G F hc hm (i + 1) p)) := by
  have h (n : Fin 3) := (trial_continuous G F hc hm n).pow 2
  exact ((((h _).sub (h _)).pow 2).add (((h _).sub (h _)).pow 2) |>.add (((h _).sub (h _)).pow 2)).div_const 3

variable (e : ℍ ≃ᵢ ℍ) (heCoord : ∀ z, crd (point G F (e z)) = crd (point G F z))
variable (H : reflectedRegion ≃ₜ (sheet).source) (hH : ∀ z : reflectedRegion, (H z : Space) = point G F (e z))
include hc hm heCoord hH

theorem rawU2_integrable : Integrable (rawU2 H) μ[G] :=
  (MassIdentity.native_integrable G _ (spread_continuous G F hc hm)).congr
    (trial_ae spread_motion G F hc hm e heCoord H hH)

theorem rawSF_integrable (hS : S_B) (c : ℝ) : Integrable (rawSF G c H) μ[G] := by
  have hR : MemLp (fun p : Space => radiusSq (extend (openSeed H column) (crd p))) ∞ μ[G] :=
    (memLp_congr_ae (trial_ae radiusSq_motion G F hc hm e heCoord H hH)).mp
      (MassIdentity.native_memLp G ∞ _ (radius_continuous G F hc hm))
  exact ((rawDensity_integrable G hS c).const_mul 3).mul_of_top_left hR

variable (he : e = 1 ∨ e = R2EOctagonBelyiSide.Action.rotation ^ 4) {c : ℝ} (hc₃ : 3 ≤ c) {ζ₀ : ℂ} (hζ₀ : ζ₀ ∈ chamber)
variable (hStart : KYInverseSchwarzRows.squareInverse c ∘ coordinate G F e =ᶠ[𝓝 ζ₀] fun w : ℂ => w ^ 2)
include he hc₃ hζ₀ hStart

omit hc hm heCoord in
/-- The folded open seed at the forward square point. -/
theorem fold_readout {p : Plane} (hp : p ∈ square) :
    extend (openSeed H column) (crd ((sheet).symm (coords (branch p.1 p.2)))) =
      column (KleinDiskCoframe.diskToKlein (disk c p.1 p.2)) := by
  have hq : p.1 ∈ Ioo (0 : ℝ) 1 := hp.1
  have ht : p.2 ∈ Ioo (0 : ℝ) 1 := hp.2
  have hT : coords (branch p.1 p.2) ∈ T := by
    rw [← KYNativeZRecordPoint.recordPoint_readout hq ht]
    exact mem_image_of_mem _ (ThinPartGnomonicChamber.chamberPoint_bijOn.1 (KYNativeZRecordPoint.recordPoint_mem hq ht))
  rw [NativeTrialFoldedMoments.extend_eq_on_open_chamber _ (first_sheet_mem hT)]
  exact KYNativeZMassSeed.seed_readout G F e H hH ((by norm_num : (0 : ℝ) < 3).trans_le hc₃) hq ht he hζ₀ hStart

/-- **The native integral of the raw row U2.** -/
theorem integral_U2 : (∫ p, rawU2 H p ∂μ[G]) = tensorIntegral (fun p : Plane => (u2C c p.1 p.2).re) 0 1 0 1 := by
  have hcPos : 0 < c := (by norm_num : (0 : ℝ) < 3).trans_le hc₃
  refine KYNativeZTotalQuadrature.total_integral G F e hcPos (KYNativeZInverseSquare.on_square G F e c he H hH hζ₀ hStart)
    (rawU2 H) (rawU2_integrable G F hc hm e heCoord H hH) (fun p _ => ?_) (fun a => ?_)
    (fun p : Plane => (u2C c p.1 p.2).re) (fun p hp => ?_) (KYNativeZNineValueContinuity.continuousOn_rows hc₃).2.2
  · simp only [rawU2, coordinates_deck]
  · obtain ⟨D, hD, hμ⟩ := NativeChamberLabels.realized G a
    exact ⟨D, hD, hμ, fun p _ => by rw [rawU2, hD, folded_motion spread_motion]; rfl⟩
  · have hq' : p.1 ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hp.1
    have ht' : p.2 ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hp.2
    have hz := (KYNativeZDiskUniform.disk_norm_le hc₃ hq' ht').trans_lt (by norm_num : (11 / 12 : ℝ) < 1)
    obtain ⟨h0, h1, h2⟩ := KYNativeZDerivativeRows.trial_columns hz
    have hTrace := congrArg Complex.re (valueRows_real hc₃ hq' ht' 0).2.2
    rw [Complex.ofReal_re, h0, h1, h2] at hTrace
    change 96 * (KYNativeZArea.density c p.1 p.2 * rawU2 H ((sheet).symm (coords (branch p.1 p.2)))) = (u2C c p.1 p.2).re
    rw [rawU2, fold_readout G F e H hH he hc₃ hζ₀ hStart hp, hTrace, spread]
    ring

/-- **The native integral of the raw row SF.** -/
theorem integral_SF (hS : S_B) :
    (∫ p, rawSF G c H p ∂μ[G]) = tensorIntegral (fun p : Plane => (sfC (n2C c p.1 p.2) c p.1 p.2).re) 0 1 0 1 := by
  have hcPos : 0 < c := (by norm_num : (0 : ℝ) < 3).trans_le hc₃
  have hGerm := KYNativeZInverseSquare.on_square G F e c he H hH hζ₀ hStart
  refine KYNativeZTotalQuadrature.total_integral G F e hcPos hGerm
    (rawSF G c H) (rawSF_integrable G F hc hm e heCoord H hH hS c) (fun p _ => ?_) (fun a => ?_)
    (fun p : Plane => (sfC (n2C c p.1 p.2) c p.1 p.2).re) (fun p hp => ?_) (KYNativeZNineValueContinuity.continuousOn_rows hc₃).2.1
  · simp only [rawSF, rawDensity, coordinates_deck, SignedAlphaGlobalCap.S_deck]
  · obtain ⟨D, hD, hμ, hInv⟩ := rawDensity_label G c a
    exact ⟨D, hD, hμ, fun p _ => by rw [rawSF, hInv, hD, folded_motion radiusSq_motion]; rfl⟩
  · have hq' : p.1 ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hp.1
    have ht' : p.2 ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hp.2
    have hz := (KYNativeZDiskUniform.disk_norm_le hc₃ hq' ht').trans_lt (by norm_num : (11 / 12 : ℝ) < 1)
    obtain ⟨h0, h1, h2⟩ := KYNativeZDerivativeRows.trial_columns hz
    have hTrace := congrArg Complex.re (valueRows_real hc₃ hq' ht' (n2 c p.1 p.2)).2.1
    rw [Complex.ofReal_re, h0, h1, h2, ← n2C_real hc₃ hq' ht'] at hTrace
    have hField : n2 c p.1 p.2 =
        96 * (KYNativeZArea.density c p.1 p.2 * rawDensity G c ((sheet).symm (coords (branch p.1 p.2)))) :=
      n2_pullback G F e hcPos hGerm hp.1 hp.2
    change 96 * (KYNativeZArea.density c p.1 p.2 * rawSF G c H ((sheet).symm (coords (branch p.1 p.2)))) =
      (sfC (n2C c p.1 p.2) c p.1 p.2).re
    rw [rawSF, fold_readout G F e H hH he hc₃ hζ₀ hStart hp, hTrace, hField, radiusSq, Fin.sum_univ_three]
    ring

/-! ### The trial rows -/

variable {a m : ℝ} (hUnit : ∀ i : Fin 3, (∫ p, (a * trial G F hc hm (i + 1) p) ^ 2 ∂μ[G]) = 1)
variable (hmass : m ^ 2 = tensorIntegral (KYNativeZMassSum.massIntegrand c) 0 1 0 1)
include hUnit hmass

theorem scale_eq : a ^ 2 * m ^ 2 = 1 := by
  rw [hmass]
  exact KYNativeZTrialNormalization.scale_mul_raw_mass G F hc hm e heCoord he H hH hc₃ hζ₀ hStart hUnit

/-- **Each corrector of the normalized trial has the mass U2 / m ^ 4.** -/
theorem corrector_mass (i : Fin 3) :
    (∫ p, ((a * trial G F hc hm (i + 1 + 1) p) ^ 2 - (a * trial G F hc hm (i + 2 + 1) p) ^ 2) ^ 2 ∂μ[G]) =
      tensorIntegral (fun p : Plane => (u2C c p.1 p.2).re) 0 1 0 1 / m ^ 4 := by
  let f (i : Fin 3) (p : Space) : ℝ := (trial G F hc hm (i + 1 + 1) p ^ 2 - trial G F hc hm (i + 2 + 1) p ^ 2) ^ 2
  have hf (i : Fin 3) : Integrable (f i) μ[G] := MassIdentity.native_integrable G _
    ((((trial_continuous G F hc hm _).pow 2).sub ((trial_continuous G F hc hm _).pow 2)).pow 2)
  have hGen (n : Fin 3) (p : Space) :
      trial G F hc hm n (Generator.cycle.homeomorph p) ^ 2 = trial G F hc hm (n + 2) p ^ 2 := by
    rw [NativeMarkedTrialSector.trial_generator, mul_pow, NativeTraceCovariance.trialSign_sq, one_mul]
    rfl
  have hCycle := FrameTransferClose.integral_of_cycle hf Generator.cycle.homeomorph.toMeasurableEquiv
    (T3NativeTrialLaws.generator_measurePreserving G .cycle) (fun i => Eventually.of_forall fun p => by
      change (trial G F hc hm (i + 1 + 1) (Generator.cycle.homeomorph p) ^ 2 -
        trial G F hc hm (i + 2 + 1) (Generator.cycle.homeomorph p) ^ 2) ^ 2 = _
      rw [hGen, hGen]
      fin_cases i <;> rfl) i
  have hAvg (p : Space) : (∑ j, f j p) / 3 = spread (fun i => trial G F hc hm (i + 1) p) := by
    rw [Fin.sum_univ_three]
    rfl
  have hSum : (∫ p, (∑ j, f j p) / 3 ∂μ[G]) = ∫ p, rawU2 H p ∂μ[G] := by
    simp only [hAvg]
    exact integral_congr_ae (trial_ae spread_motion G F hc hm e heCoord H hH)
  have hScale := scale_eq G F hc hm e heCoord H hH he hc₃ hζ₀ hStart hUnit hmass
  have h4 : a ^ 4 * m ^ 4 = 1 := by
    rw [show a ^ 4 * m ^ 4 = (a ^ 2 * m ^ 2) ^ 2 by ring, hScale, one_pow]
  have hm₄ : m ^ 4 ≠ 0 := right_ne_zero_of_mul_eq_one h4
  have hTerm : (fun p => ((a * trial G F hc hm (i + 1 + 1) p) ^ 2 - (a * trial G F hc hm (i + 2 + 1) p) ^ 2) ^ 2) =
      fun p => a ^ 4 * f i p := by
    funext p
    simp only [f]
    ring
  rw [hTerm, integral_const_mul, hCycle, hSum, integral_U2 G F hc hm e heCoord H hH he hc₃ hζ₀ hStart, eq_div_iff hm₄,
    mul_right_comm, h4, one_mul]

/-- **The weighted trial mass is SF / (3 n ^ 2 m ^ 2)**, where `n` is the raw field scale. -/
theorem trial_mass (hS : S_B) {n : ℝ} (hn : n ^ 2 = rawScale G c ^ 2) (hn₀ : n ≠ 0) :
    trialMass G (fun i p => a * trial G F hc hm (i + 1) p) =
      tensorIntegral (fun p : Plane => (sfC (n2C c p.1 p.2) c p.1 p.2).re) 0 1 0 1 / (3 * n ^ 2 * m ^ 2) := by
  have hScale := scale_eq G F hc hm e heCoord H hH he hc₃ hζ₀ hStart hUnit hmass
  have hm₂ : m ^ 2 ≠ 0 := right_ne_zero_of_mul_eq_one hScale
  have hn₂ : n ^ 2 ≠ 0 := pow_ne_zero 2 hn₀
  have hRaw : (fun p => n ^ 2 * (Inputs.S G p * ∑ i : Fin 3, (a * trial G F hc hm (i + 1) p) ^ 2)) =ᵐ[μ[G]]
      fun p => a ^ 2 * rawSF G c H p := by
    filter_upwards [trial_ae radiusSq_motion G F hc hm e heCoord H hH] with p hp
    change (∑ i : Fin 3, trial G F hc hm (i + 1) p ^ 2) = _ at hp
    simp only [mul_pow, ← Finset.mul_sum, hp, rawSF, rawDensity, hn]
    ring
  have h := integral_congr_ae hRaw
  rw [integral_const_mul, integral_const_mul, integral_SF G F hc hm e heCoord H hH he hc₃ hζ₀ hStart hS] at h
  rw [trialMass, eq_div_iff (mul_ne_zero (mul_ne_zero three_ne_zero hn₂) hm₂)]
  linear_combination m ^ 2 * h + tensorIntegral (fun p : Plane => (sfC (n2C c p.1 p.2) c p.1 p.2).re) 0 1 0 1 * hScale

/-- **The fields `mass` and `correctorMass` of `NativeFrameRemainingBounds.TrialRows`** for `t i = a * trial (i + 1)`, from the
two results of `KYNativeZNineClose.row_inequalities` (its `integral` is this `tensorIntegral` by definition). -/
theorem value_rows (hS : S_B) {n : ℝ} (hn : n ^ 2 = rawScale G c ^ 2) (hn₀ : n ≠ 0)
    (hSF : tensorIntegral (fun p : Plane => (sfC (n2C c p.1 p.2) c p.1 p.2).re) 0 1 0 1 / (3 * n ^ 2 * m ^ 2) < 0.2424)
    (hU2 : 0.3361 < tensorIntegral (fun p : Plane => (u2C c p.1 p.2).re) 0 1 0 1 / m ^ 4 ∧
      tensorIntegral (fun p : Plane => (u2C c p.1 p.2).re) 0 1 0 1 / m ^ 4 < 0.3369) :
    let t : Fin 3 → Space → ℝ := fun i p => a * trial G F hc hm (i + 1) p
    trialMass G t < 0.2424 ∧ ∀ i : Fin 3, 0.3361 < (∫ p, (t (i + 1) p ^ 2 - t (i + 2) p ^ 2) ^ 2 ∂μ[G]) ∧
      (∫ p, (t (i + 1) p ^ 2 - t (i + 2) p ^ 2) ^ 2 ∂μ[G]) < 0.3369 := by
  intro t
  refine ⟨(trial_mass G F hc hm e heCoord H hH he hc₃ hζ₀ hStart hUnit hmass hS hn hn₀).trans_lt hSF, fun i => ?_⟩
  rw [show (∫ p, (t (i + 1) p ^ 2 - t (i + 2) p ^ 2) ^ 2 ∂μ[G]) = _ from
    corrector_mass G F hc hm e heCoord H hH he hc₃ hζ₀ hStart hUnit hmass i]
  exact hU2

omit hc₃ hmass in
/-- The three native trial value bounds given the seven checked Gauss sums. -/
theorem value_rows_of_sums (hS : S_B) (hArea : Reference.ReferenceArea G)
    (hScale : KYNativeZNineSums.Scale c) (hSums : KYNativeZNineClose.SevenSums c) :
    let t : Fin 3 → Space → ℝ := fun i p => a * trial G F hc hm (i + 1) p
    trialMass G t < 0.2424 ∧
      (∫ p, (∑ i, t i p ^ 2 - 3 / (4 * Real.pi)) ^ 2 ∂μ[G]) < (0.1669 : ℝ) ^ 2 ∧
      ∀ i : Fin 3, 0.3361 < (∫ p, (t (i + 1) p ^ 2 - t (i + 2) p ^ 2) ^ 2 ∂μ[G]) ∧
        (∫ p, (t (i + 1) p ^ 2 - t (i + 2) p ^ 2) ^ 2 ∂μ[G]) < 0.3369 := by
  have hc₃ := KYNativeZNineSums.three_le hScale
  have hGerm := KYNativeZInverseSquare.on_square G F e c he H hH hζ₀ hStart
  let mass := tensorIntegral (KYNativeZMassSum.massIntegrand c) 0 1 0 1
  have hMass := KYNativeZMassEndpoint.component_mass_tolerance_certified G F e H hH hc hm he 0
  rw [KYNativeZMassNative.component_integral G F e H hH hc₃ he hζ₀ hStart
    (KYNativeZMassContinuity.continuousOn_mass hc₃) 0] at hMass
  have hMassPos : 0 < mass := by
    change |mass - 2.796507| ≤ 0.0000500272 at hMass
    linarith only [(abs_le.mp hMass).1]
  have hMassEq : (Real.sqrt mass) ^ 2 = mass := Real.sq_sqrt hMassPos.le
  have hn : 0 < rawScale G c :=
    inv_pos.mpr (mul_pos (by linarith only [hc₃]) (inv_pos.mpr (T3NativeWPUnits.scale_pos G)))
  have hField := KYNativeZN2CheckedSum.rawScale_tolerance G hS F e hScale hGerm
  obtain ⟨_, _, hSF, hF2, hU2, _, _⟩ :=
    KYNativeZNineClose.row_inequalities hSums (KYNativeZNineRowInputs.inputs_of_scale hScale)
      (Real.sqrt_pos.2 hMassPos) hn (by rw [hMassEq]; exact hMass) hField
  obtain ⟨hWeighted, hCorrector⟩ :=
    value_rows G F hc hm e heCoord H hH he hc₃ hζ₀ hStart hUnit hMassEq hS rfl hn.ne' hSF hU2
  have hCentered := KYNativeZCenteredTrial.centered_square_integral G F hc hm e heCoord he H hH
    hc₃ hζ₀ hStart hArea hUnit hMassEq
  exact ⟨hWeighted, hCentered.trans_lt hF2, hCorrector⟩

end Native

end Bolza.KYBall.KYNativeZValueRowsNative

#print axioms Bolza.KYBall.KYNativeZValueRowsNative.spread_motion
#print axioms Bolza.KYBall.KYNativeZValueRowsNative.folded_motion
#print axioms Bolza.KYBall.KYNativeZValueRowsNative.trial_ae
#print axioms Bolza.KYBall.KYNativeZValueRowsNative.integral_U2
#print axioms Bolza.KYBall.KYNativeZValueRowsNative.integral_SF
#print axioms Bolza.KYBall.KYNativeZValueRowsNative.corrector_mass
#print axioms Bolza.KYBall.KYNativeZValueRowsNative.trial_mass
#print axioms Bolza.KYBall.KYNativeZValueRowsNative.value_rows
#print axioms Bolza.KYBall.KYNativeZValueRowsNative.value_rows_of_sums
