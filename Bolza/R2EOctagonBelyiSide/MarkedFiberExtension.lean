/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2EOctagonBelyiSide.OrdinaryComparison
public import Bolza.R2EOctagonBelyiSide.ComparisonFibers
public import Bolza.R2EOctagonBelyiSide.ComplexConnectedTraces
public import Bolza.R2EOctagonBelyiSide.Compact

/-! Fill the ordinary comparison across the actual marked fibers. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.R2EOctagonBelyiSide.MarkedFiberExtension

open Set GluedCurve
open Bolza.R2EOctagonBelyiSide.Action (XOct)
open Bolza.R2EOctagonBelyiSide.NormalizedMap
open Bolza.R2EOctagonBelyiSide.OrdinaryComparison (exists_ordinary_comparison)
open Bolza.R2EOctagonBelyiSide.ComparisonFibers
open Bolza.R2EOctagonBelyiSide.ComplexConnectedTraces
open Bolza.R2EOctagonBelyiSide.CompactGraphExtension
open Bolza.R2CCyclicCoverIdentification (RestrictedCurve betaC betaC_continuous)

theorem octagon_connectedTraces (N : Normalization) : ConnectedTraces (betaOct N ⁻¹' branchValuesᶜ) :=
  connectedTraces_compl_finite (finite_preimage_branchValues (octagon_finite_fiber N))

theorem curve_connectedTraces : ConnectedTraces (betaC ⁻¹' range R2CCyclicCoverIdentification.baseInclusion) := by
  rw [curve_regular_values]
  exact connectedTraces_compl_finite (finite_preimage_branchValues curve_finite_fiber)

/-- Fill the isomorphism of the ordinary coverings continuously, preserving the Belyi map. -/
theorem exists_filled_comparison (N : Normalization) :
    ∃ E : XOct ≃ₜ Space, betaC ∘ E = betaOct N := by
  letI curveCompact : CompactSpace Space := CurveTopology.compact_space
  obtain ⟨F, hF⟩ := exists_ordinary_comparison N
  obtain ⟨E, _, hE⟩ := exists_filled_homeomorph F (octagon_connectedTraces N) curve_connectedTraces
    (betaOct_analytic N).continuous betaC_continuous hF (octagon_finite_fiber N) curve_finite_fiber
  exact ⟨E, funext hE⟩

end Bolza.R2EOctagonBelyiSide.MarkedFiberExtension
