/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.FirstEnclosureClose
import Bolza.KYBall.NativeMarkedResidualInclusion
import Bolza.KYBall.NativeMarkedTrialUpper
import Bolza.SpectralInputClosure.CountedTriplet
import Bolza.SpectralTrace.FirstMultiplicityJoin
import Bolza.SpectralTrace.NativeFourthSlot

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.NativeEigenvalueBounds

open Bundle GluedCurve MeasureTheory WPNativeBolzaEvaluation
open scoped ContDiff InnerProductSpace Manifold UpperHalfPlane
open SpectralTrace.EigenRegularityNative (eigenspaceAt)

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

local instance : CompactSpace Space := CurveAtlas.topology_model.1

open SpectralTrace
open R2TriangleMap.TauCetiBolzaWitness (bolzaWitness)
open BolzaSpectralInput (fourthValue lambdaB)
open NativeMarkedResidualInclusion (exists_near_of_weak_residual)

/-- Retain the full precision of the normalized residual estimate. -/
theorem sharp_inclusion :
    let B := R2TriangleMap.TauCetiBolzaWitness.bolzaWitness
    ∃ ν : ℝ, 3.83888721 < ν ∧ ν < 3.83888731 ∧
      0 < Module.finrank ℝ (eigenspaceAt B.geometry B.cover ν) := by
  let B := R2TriangleMap.TauCetiBolzaWitness.bolzaWitness
  obtain ⟨u, r, hu, hr, htest⟩ :=
    NativeMarkedTrialGlobalWeak.exists_axis_normalized_frame_residual B.geometry B.cover 0
  have hnorm : ‖Reference.value B.geometry B.cover u‖ = 1 := by
    change inner ℝ (Reference.value B.geometry B.cover u)
      (Reference.value B.geometry B.cover u) = 1 at hu
    rw [real_inner_self_eq_norm_sq] at hu
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa only [one_pow] using hu)
  let δ : ℝ := 1 / 20000000
  have hδ : 0 < δ := by norm_num [δ]
  have hrδ : ‖r‖ < δ := (sq_lt_sq₀ (norm_nonneg _) hδ.le).mp
    (hr.trans_lt (by norm_num [δ]))
  obtain ⟨ν, hν, hn⟩ := exists_near_of_weak_residual B.geometry B.cover u r
    3.83888726 δ hδ hnorm hrδ htest
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hν
  dsimp [δ] at hlo hhi
  exact ⟨ν, by linarith only [hlo], by linarith only [hhi], hn⟩

/-- The first three positive slots exhaust the spectrum below the fourth slot. -/
theorem sharp_lower (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint) :
    3.83888721 < lambdaB G A := by
  let B := bolzaWitness
  obtain ⟨_, values, _, hsorted, hzero, _, _, _, _, _, hcoverage, hfourth, _⟩ :=
    Ac0060SpectralFourthHeatProof.exists_counted_minmax_basis B.geometry B.cover
  have hfour : 3.9 < values 4 := by
    calc
      3.9 = (39 : ℝ) / 10 := by norm_num
      _ < fourthValue B.geometry B.cover := NativeFourthSlot.fourth_value_gt B.geometry B.cover
      _ = values 4 := hfourth
  let κ := lambdaB B.geometry B.cover
  have hp : 0 < κ := FirstEnclosureClose.first_pos B.geometry B.cover
  have hu : κ ≤ 3.83888726 := NativeMarkedTrialUpper.first_upper B.geometry B.cover
  have hm : 3 ≤ {j | values j = κ}.ncard := by
    rw [← hcoverage κ]
    exact (FirstMultiplicityJoin.first_multiplicity B.geometry B.cover).ge
  obtain ⟨h1, h2, h3, _⟩ := SpectralInputClosure.CountedTriplet.identify_triplet
    hsorted hzero hp hm (hu.trans_lt ((by norm_num : (3.83888726 : ℝ) < 3.9).trans hfour))
  obtain ⟨ν, hlo, hhi, hdim⟩ := sharp_inclusion
  have slots : 0 < {j | values j = ν}.ncard := by
    rw [← hcoverage ν]
    exact hdim
  obtain ⟨j, hj⟩ := Set.nonempty_of_ncard_ne_zero slots.ne'
  change values j = ν at hj
  have hj4 : j < 4 := by
    by_contra! h
    have := hsorted h
    linarith only [this, hj, hfour, hhi]
  have heq : ν = κ := by
    interval_cases j
    · linarith only [hzero, hj, hlo]
    · exact hj.symm.trans h1
    · exact hj.symm.trans h2
    · exact hj.symm.trans h3
  exact (hlo.trans_eq heq).trans_eq (WitnessSpectralTransport.spectral_eq B.geometry G B.cover A).1

end Bolza.KYBall.NativeEigenvalueBounds

#print axioms Bolza.KYBall.NativeEigenvalueBounds.sharp_lower
