/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2EOctagonBelyiSide.MarkedFiberExtension
public import Bolza.R2EOctagonBelyiSide.RemovableComparison
public import Bolza.R2EOctagonBelyiSide.CurveOrdinaryGerm
public import Bolza.R2EOctagonBelyiSide.OctagonOrdinaryGerm
public import Bolza.R2FMetricTransport

/-! The direct R2 comparison over the marked sphere, followed by metric transport. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.R2EOctagonBelyiSide.ConformalComparison

open Set GluedCurve
open scoped ContDiff Manifold
open Bolza.R2EOctagonBelyiSide.Action (XOct)
open Bolza.R2EOctagonBelyiSide.NormalizedMap
open Bolza.R2EOctagonBelyiSide.ComparisonFibers
open Bolza.R2EOctagonBelyiSide.MarkedFiberExtension (exists_filled_comparison)
open Bolza.R2EOctagonBelyiSide.RemovableComparison
open Bolza.R2EOctagonBelyiSide.CurveOrdinaryGerm
open Bolza.R2EOctagonBelyiSide.OctagonOrdinaryGerm
open Bolza.R2CCyclicCoverIdentification (betaC)

local notation "IC" => 𝓘(ℂ)

theorem holomorphic (N : Normalization) (E : XOct ≃ₜ Space)
    (hE : betaC ∘ E = betaOct N) : ContMDiff IC IC ω E := by
  apply contMDiff_of_finite_exceptional E.continuous
    (finite_preimage_branchValues (octagon_finite_fiber N))
  intro x hx
  change betaOct N x ∈ branchValuesᶜ at hx
  have hval : betaC (E x) = betaOct N x := congrFun hE x
  have hreg : betaC (E x) ∈ branchValuesᶜ := hval.symm ▸ hx
  obtain ⟨s, hs, hsi⟩ := betaC_left_inverse_germ (E x) hreg
  exact contMDiffAt_of_left_inverse_germ E.continuous.continuousAt
    (betaOct_analytic N x) hE hs hsi

theorem inverseHolomorphic (N : Normalization) (E : XOct ≃ₜ Space)
    (hE : betaC ∘ E = betaOct N) : ContMDiff IC IC ω E.symm := by
  have hEs : betaOct N ∘ E.symm = betaC := by
    funext y
    exact (congrFun hE (E.symm y)).symm.trans (congrArg betaC (E.apply_symm_apply y))
  apply contMDiff_of_finite_exceptional E.symm.continuous
    (finite_preimage_branchValues curve_finite_fiber)
  intro x hx
  change betaC x ∈ branchValuesᶜ at hx
  have hval : betaOct N (E.symm x) = betaC x := congrFun hEs x
  have hreg : betaOct N (E.symm x) ∈ branchValuesᶜ := hval.symm ▸ hx
  obtain ⟨s, hs, hsi⟩ := betaOct_left_inverse_germ N (E.symm x) hreg
  exact contMDiffAt_of_left_inverse_germ E.symm.continuous.continuousAt
    (betaC_analyticAt_ordinary x hx) hEs hs hsi

theorem exists_biholomorphicComparison (N : Normalization) :
    Nonempty (R2FMetricTransport.Base.BiholomorphicComparison (octagonQuotient N)) := by
  obtain ⟨E, hE⟩ := exists_filled_comparison N
  exact ⟨⟨E, holomorphic N E hE, inverseHolomorphic N E hE, hE⟩⟩

/-- R2 from the direct Belyi comparison and R2f metric transport. The sole input
is the compact genus-zero conformal equivalence `ConformalSphere`. -/
theorem R2_of_conformalSphere : ConformalSphere → BolzaCoverUniqueness.R2 := by
  intro F
  obtain ⟨N⟩ := normalization_of_conformalSphere F
  obtain ⟨E⟩ := exists_biholomorphicComparison N
  exact R2FMetricTransport.R2_of_biholomorphism E

end Bolza.R2EOctagonBelyiSide.ConformalComparison
