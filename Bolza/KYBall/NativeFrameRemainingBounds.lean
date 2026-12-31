/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.FrameTransferClose
import Bolza.KYBall.BoundCertificate.SignedAssembly
import Bolza.KYBall.NativeFrameTransferInputs
import Bolza.KYBall.NativeTrialEnergyTransfer
import Bolza.KYBall.NativeTrialSquareEnergy
import Bolza.KYBall.NativeTrialSquareError
import Bolza.KYBall.OctagonTrialC1Admission
import Bolza.KYBall.EnergyFrame
import Bolza.KYBall.MassIdentity

/-! Transfer the six remaining KY bounds from a trial with native C¹
representatives to its aligned first eigenspace frame. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.NativeFrameRemainingBounds

open Bundle GluedCurve MeasureTheory
open scoped ContDiff Manifold BigOperators InnerProductSpace
open WPNativeBolzaEvaluation (Geometry)
open BoundCertificate.NativeVariation (column q1 q1_error q1_lift)
open FrameTransferClose (cap remaining_rows)
open BoundCertificate.SignedAssembly (RemainingBounds)

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

variable {G : Geometry} {A : ThinPartAmbientL2.Cover G.group G.disjoint}

local notation "μ" => BolzaSpectralInput.nativeVolume G
local notation "H" => Reference.H1 G A
local notation "val" => Reference.value G A
local notation "Eng" => Reference.energy G A
local notation "M" => Reference.mass G A
local notation "PlaneModel" => 𝓘(ℝ, ThinPartFermi.Plane)
local notation "RealModel" => 𝓘(ℝ, ℝ)

def trialSquare (f : Space → ℝ) (hf : ContMDiff PlaneModel RealModel 1 f) : H :=
  (OctagonTrialC1Admission.reference_admission G.group G.disjoint
    (ThinPartIsometryAnalytic.groups_analytic G.group) G A _ (hf.pow 2)).choose

theorem trialSquare_ae (f : Space → ℝ) (hf : ContMDiff PlaneModel RealModel 1 f) :
    ∀ᵐ p ∂μ, val (trialSquare f hf) p = f p ^ 2 :=
  (OctagonTrialC1Admission.reference_admission G.group G.disjoint
    (ThinPartIsometryAnalytic.groups_analytic G.group) G A _ (hf.pow 2)).choose_spec

def trialCorrector (t : Fin 3 → Space → ℝ)
    (ht : ∀ i, ContMDiff PlaneModel RealModel 1 (t i)) (i : Fin 3) : H :=
  trialSquare (t (i + 1)) (ht (i + 1)) - trialSquare (t (i + 2)) (ht (i + 2))

/-- The six trial inequalities use the native measure, derivative and signs. -/
structure TrialRows (t : Fin 3 → Space → ℝ) (v : Fin 3 → H)
    (ht : ∀ i, ContMDiff PlaneModel RealModel 1 (t i)) : Prop where
  energy : NativeTrialEnergyTransfer.trialEnergy G A v < 1.7789
  mass : NativeTrialMassTransfer.trialMass G t < 0.2424
  centered : (∫ p, (∑ i, t i p ^ 2 - 3 / (4 * Real.pi)) ^ 2 ∂μ) < (0.1669 : ℝ) ^ 2
  correctorMass : ∀ i : Fin 3,
    0.3361 < (∫ p, (t (i + 1) p ^ 2 - t (i + 2) p ^ 2) ^ 2 ∂μ) ∧
      (∫ p, (t (i + 1) p ^ 2 - t (i + 2) p ^ 2) ^ 2 ∂μ) < 0.3369
  correctorEnergy : ∀ i, Eng (trialCorrector t ht i) (trialCorrector t ht i) < 2.7789
  mixed : ∀ i, 1.8541 < q1 (Inputs.mu G i) (v i) (trialCorrector t ht i)

private theorem mass_of_rep (u : H) (f : Space → ℝ)
    (hu : ∀ᵐ p ∂μ, val u p = f p) : M u u = ∫ p, f p ^ 2 ∂μ := by
  change inner ℝ (val u) (val u) = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu] with p hp
  rw [hp, Real.inner_apply, pow_two]

set_option maxHeartbeats 2200000 in
theorem remaining_of_trial (P : Inputs.Frame G A)
    (hFrameCap : ∀ p, Inputs.F P p < 1 / 2)
    (hUpper : BolzaSpectralInput.lambdaB G A ≤ 3.838887282)
    (t : Fin 3 → Space → ℝ) (v : Fin 3 → H)
    (ht : ∀ i, ContMDiff PlaneModel RealModel 1 (t i))
    (hRep : ∀ i, (t i) =ᵐ[μ] (val (v i) : Space → ℝ))
    (hUnit : ∀ i, M (v i) (v i) = 1)
    (hM : ∀ i, M (v i - column P i) (v i - column P i) ≤ (25 / 1000000000 : ℝ) ^ 2)
    (hD : ∀ i, Eng (v i - column P i) (v i - column P i) ≤ (7 / 100000000 : ℝ) ^ 2)
    (hSup : ∀ i, sSup (Set.range (fun p => |t i p - P.phi i p|)) < (1 / 10000000 : ℝ))
    (hS : ∀ᵐ p ∂μ, Inputs.S G p ≤ cap)
    (rows : TrialRows t v ht) : RemainingBounds P := by
  letI := LocalMaximalityModelMetric.bundle (gC := G.metric)
  let hg := LocalMaximalityCurveDensityRegularity.cover_isometry
    G.metric G.projection G.localDiffeo G.pullback
  letI := ThinPartSourceMetricRegularity.source_analytic_bundle G.projection G.localDiffeo hg
    (T3NativeWPCover.surjective G)
  letI : IsContMDiffRiemannianBundle PlaneModel 1 ThinPartFermi.Plane
      (fun p : Space => TangentSpace PlaneModel p) :=
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  have hSym := LocalMaximalitySourceRayleigh.energy_symmetric G.group G.disjoint G.projection
    G.quotient G.projection_eq G.localDiffeo hg A
  have hPos := LocalMaximalitySourceRayleigh.energy_nonneg G.group G.disjoint G.projection
    G.quotient G.projection_eq G.localDiffeo hg A
  let u := column P
  let uSq (i : Fin 3) : H := Reference.lift G A (fun p => P.phi i p ^ 2) ((P.smooth i).pow 2)
  let vSq (i : Fin 3) : H := trialSquare (t i) (ht i)
  let z (i : Fin 3) : H := Reference.lift G A (Inputs.Z P i) (Inputs.smooth_Z P i)
  let bt (i : Fin 3) : ℝ := q1 (Inputs.mu G i) (v i) (trialCorrector t ht i)
  have hU (i : Fin 3) : ∀ᵐ p ∂μ, val (u i) p = P.phi i p :=
    T3AxialBaseline.liftSmooth_ae G A _ (P.smooth i)
  have hUSq (i : Fin 3) : ∀ᵐ p ∂μ, val (uSq i) p = P.phi i p ^ 2 :=
    T3AxialBaseline.liftSmooth_ae G A _ ((P.smooth i).pow 2)
  have hZ (i : Fin 3) : uSq (i + 1) - uSq (i + 2) = z i := by
    apply Subtype.ext
    change val (uSq (i + 1)) - val (uSq (i + 2)) = val (z i)
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (val (uSq (i + 1))) (val (uSq (i + 2))),
      hUSq (i + 1), hUSq (i + 2),
      T3AxialBaseline.liftSmooth_ae G A (Inputs.Z P i) (Inputs.smooth_Z P i)] with p hs h₁ h₂ hz
    rw [hs, Pi.sub_apply, h₁, h₂]
    exact hz.symm
  have hE (i : Fin 3) : Eng (u i - v i) (u i - v i) ≤ (7 / 100000000 : ℝ) ^ 2 := by
    rw [← neg_sub (v i) (u i)]
    simpa only [map_neg, LinearMap.neg_apply, neg_neg] using hD i
  have hL2 (i : Fin 3) : FrameTransferClose.l2 μ (fun p => P.phi i p - t i p) ≤ 25 / 1000000000 := by
    have h := mass_of_rep (v i - u i) (fun p => t i p - P.phi i p) (by
      change ∀ᵐ p ∂μ, (val (v i) - val (u i)) p = _
      filter_upwards [Lp.coeFn_sub (val (v i)) (val (u i)), (hRep i).symm, hU i] with p hp hv hu
      rw [hp, Pi.sub_apply, hv, hu])
    rw [FrameTransferClose.l2_symm, FrameTransferClose.l2, ← h]
    exact (Real.sqrt_le_sqrt (hM i)).trans_eq (Real.sqrt_sq (by norm_num))
  have huMass (i : Fin 3) : M (u i) (u i) = 1 := by
    rw [mass_of_rep _ _ (hU i)]
    simpa only [pow_two, if_pos rfl, if_true] using MassIdentity.integral_phi_mul P i i
  have huUnit (i : Fin 3) : FrameTransferClose.l2 μ (P.phi i) = 1 := by
    rw [FrameTransferClose.l2, ← mass_of_rep _ _ (hU i), huMass, Real.sqrt_one]
  have hvUnit (i : Fin 3) : FrameTransferClose.l2 μ (t i) = 1 := by
    rw [FrameTransferClose.l2, ← mass_of_rep _ _ (hRep i).symm, hUnit, Real.sqrt_one]
  have hEig (i : Fin 3) : Eng (u i) (u i) ≤ 3.838887282 := by
    rw [show Eng (u i) (u i) = BolzaSpectralInput.lambdaB G A * M (u i) (u i) from
          EnergyFrame.eigen_eq P i (u i), huMass, mul_one]
    exact hUpper
  have hφC (i : Fin 3) := (P.smooth i).continuous
  have htC (i : Fin 3) := (ht i).continuous
  have hQ (i : Fin 3) : q1 (Inputs.mu G i) (u i) (z i) = Inputs.bZ P i :=
    q1_lift (Inputs.mu G i) (P.phi i) (Inputs.Z P i) (P.smooth i) (Inputs.smooth_Z P i)
  have hC := MassIdentity.native_memLp G 2
  obtain ⟨hEnergy, hMass, hCenter, hZMass, hZEnergy, hMixed⟩ :=
    remaining_rows (E := Eng) hSym hPos (u := u) (v := v) (uSq := uSq) (vSq := vSq)
      (b := Inputs.bZ P) (bt := bt) hL2 hE
      (fun i => NativeFrameTransferInputs.pointwise_error_of_sup P i (htC i) (hSup i))
      huUnit hvUnit hEig hFrameCap
      (hC _ ((continuous_finsetSum _ (fun i _ => (hφC i).pow 2)).sub continuous_const))
      (hC _ ((continuous_finsetSum _ (fun i _ => (htC i).pow 2)).sub continuous_const))
      (fun i => hC _ ((hφC i).pow 2)) (fun i => hC _ ((htC i).pow 2))
      (NativeTrialEnergyTransfer.energy_error G A P v (by norm_num [cap]) hS)
      (NativeTrialMassTransfer.mass_error G P t hS
        (fun i => hC _ (hφC i)) (fun i => hC _ (htC i)))
      (fun i B hB => NativeTrialSquareError.square_diff_norm G _ _ (hφC i) (htC i) B hB)
      (NativeTrialSquareError.corrector_diff_norm G P t htC)
      (fun i B ε hB hε hCap hErr => NativeTrialSquareEnergy.square_diff_energy G A
        ((ThinPartRealModel.scalar_smooth _ (P.smooth i)).of_le (by simp)) (ht i)
        (u i) (v i) (uSq i) (vSq i) (hU i) (hRep i).symm (hUSq i)
        (trialSquare_ae (t i) (ht i)) hB hε hCap hErr)
      (fun i Eu Ev hu hv => by
        rw [hZ] at hv
        have h := q1_error (Inputs.mu G i) 0.378 (by norm_num)
          (IntegralRegularity.mu_measurable G i).aestronglyMeasurable
          (BoundCertificate.Beltrami.axis_cap G i hS) (v i) (trialCorrector t ht i)
          (u i) (z i) Eu Ev hu hv
        simpa only [hQ, hZ, bt, trialCorrector, vSq] using h)
      rows.energy rows.mass rows.centered rows.correctorMass rows.correctorEnergy rows.mixed
  exact ⟨hEnergy, hMass, hCenter, hZMass, fun i => by simpa only [hZ, z, Inputs.HZ] using hZEnergy i, hMixed⟩

end Bolza.KYBall.NativeFrameRemainingBounds

#print axioms Bolza.KYBall.NativeFrameRemainingBounds.trialSquare_ae
#print axioms Bolza.KYBall.NativeFrameRemainingBounds.remaining_of_trial
