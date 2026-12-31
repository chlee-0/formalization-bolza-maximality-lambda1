/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.NativeMarkedTrialC1
import Bolza.NativeRotationSector
import Bolza.T3NativeQuarter
import Batteries.Tactic.OpenPrivate

/-! The marked polynomial trial lies in the native rotation sector. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.NativeMarkedTrialSector

open GluedCurve MeasureTheory
open scoped ContDiff Manifold
open GeneratorTransport (Generator)
open WPNativeBolzaEvaluation (Geometry)
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2FMetricTransport.Base (BiholomorphicComparison)
open ThinPartCoordinateChambers (V Label motion motion_apply sign)
open NativeMarkedClosedChamber (CenterMark MidpointMark closedSeed closedSeed_boundaryValues)
open NativeMarkedTrialC1 (trial)
open NativeTraceCovariance (axes trialSign)
open NativeQuarterCovariance (framePerm frameSign)
open OctagonTrialFold (extend extend_motion)

open private coordinates_unit from Bolza.KYBall.NativeMarkedClosedChamber

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

local notation "coord" => SphereGeneratorAction.coordinates

private def signedLabel (perm : Equiv.Perm (Fin 3)) (s : Fin 3 → ℝ) : Label :=
  (perm, fun i => decide (s i = -1))

private theorem signedLabel_apply (perm : Equiv.Perm (Fin 3)) (s : Fin 3 → ℝ)
    (hs : ∀ i, s i ^ 2 = 1) (x : V) (i : Fin 3) :
    motion (signedLabel perm s) x i = s i * x (perm i) := by
  have hm : (s i - 1) * (s i + 1) = 0 := by
    calc
      _ = s i ^ 2 - 1 := by ring
      _ = 0 := by rw [hs i, sub_self]
  rcases mul_eq_zero.mp hm with hp | hn
  · have he : s i = 1 := by linarith
    norm_num [signedLabel, motion_apply, sign, he]
  · have he : s i = -1 := by linarith
    norm_num [signedLabel, motion_apply, sign, he]

variable (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint)
variable {N : Normalization} (F : BiholomorphicComparison (octagonQuotient N))
variable (hc : CenterMark F) (hm : MidpointMark F)

local notation "μ" => BolzaSpectralInput.nativeVolume G
local notation "H₁" => Reference.H1 G A
local notation "val" => Reference.value G A

theorem trial_generator (g : Generator) (i : Fin 3) (p : Space) :
    trial G F hc hm i (g.homeomorph p) = trialSign g i * trial G F hc hm (axes g i) p := by
  let l := signedLabel (axes g) (trialSign g)
  have h : coord (g.homeomorph p) = motion l (coord p) := by
    funext j
    exact (NativeTraceCovariance.coordinates_action g p j).trans
      (signedLabel_apply _ _ (NativeTraceCovariance.trialSign_sq g) _ j).symm
  unfold trial
  rw [h, extend_motion (closedSeed_boundaryValues G F hc hm) (coordinates_unit p)]
  exact signedLabel_apply _ _ (NativeTraceCovariance.trialSign_sq g) _ i

theorem trial_quarter (i : Fin 3) (p : Space) :
    trial G F hc hm i (GlobalQuarter.homeomorph p) =
      frameSign i * trial G F hc hm (framePerm i) p := by
  let l := signedLabel framePerm frameSign
  have h : coord (GlobalQuarter.homeomorph p) = motion l (coord p) := by
    funext j
    exact (NativeQuarterCovariance.coordinates_quarter_apply p j).trans
      (signedLabel_apply _ _ NativeQuarterCovariance.frameSign_sq _ j).symm
  unfold trial
  rw [h, extend_motion (closedSeed_boundaryValues G F hc hm) (coordinates_unit p)]
  exact signedLabel_apply _ _ NativeQuarterCovariance.frameSign_sq _ i

/-- The native marked trial satisfies the four value laws that define the
rotation sector. -/
theorem covariant (u : Fin 3 → H₁)
    (hu : ∀ i, (val (u i) : Space → ℝ) =ᵐ[μ] trial G F hc hm i) :
    NativeRotationSector.RhoCovariant G A u := by
  apply (NativeRotationSector.rhoCovariant_iff G A u).mpr
  constructor
  · intro g i
    have hmp : MeasurePreserving (g.homeomorph : Space → Space) μ μ :=
      T3NativeTrialLaws.generator_measurePreserving G g
    filter_upwards [Filter.Tendsto.eventually hmp.quasiMeasurePreserving.tendsto_ae (hu i),
      hu (axes g i)] with p hp hAxis
    change val (u i) (g.homeomorph p) = trial G F hc hm i (g.homeomorph p) at hp
    change val (u (axes g i)) p = trial G F hc hm (axes g i) p at hAxis
    exact hp.trans ((trial_generator G F hc hm g i p).trans
      (congrArg (trialSign g i * ·) hAxis.symm))
  · intro i
    have hmp : MeasurePreserving (GlobalQuarter.homeomorph : Space → Space) μ μ :=
      T3NativeQuarter.quarter_measurePreserving G
    filter_upwards [Filter.Tendsto.eventually hmp.quasiMeasurePreserving.tendsto_ae (hu i),
      hu (framePerm i)] with p hp hQuarter
    change val (u i) (GlobalQuarter.homeomorph p) = trial G F hc hm i (GlobalQuarter.homeomorph p) at hp
    change val (u (framePerm i)) p = trial G F hc hm (framePerm i) p at hQuarter
    exact hp.trans ((trial_quarter G F hc hm i p).trans
      (congrArg (frameSign i * ·) hQuarter.symm))

theorem scaled_mem_sector (u : Fin 3 → H₁)
    (hu : ∀ i, (val (u i) : Space → ℝ) =ᵐ[μ] trial G F hc hm i)
    (c : ℝ) (i : Fin 3) : c • u i ∈ NativeRotationSector.rhoSector G A :=
  (NativeRotationSector.rhoSector G A).smul_mem c
    (NativeRotationSector.mem_of_covariant G A u (covariant G A F hc hm u hu) i)

end Bolza.KYBall.NativeMarkedTrialSector

#print axioms Bolza.KYBall.NativeMarkedTrialSector.trial_generator
#print axioms Bolza.KYBall.NativeMarkedTrialSector.trial_quarter
#print axioms Bolza.KYBall.NativeMarkedTrialSector.covariant
#print axioms Bolza.KYBall.NativeMarkedTrialSector.scaled_mem_sector
