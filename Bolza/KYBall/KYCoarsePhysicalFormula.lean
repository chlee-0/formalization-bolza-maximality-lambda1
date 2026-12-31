/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYCoarseFinitePoles
import Bolza.KYBall.KYCoarsePhysicalInfinity
import Bolza.KYBall.KYCoarsePoleValues

/-! The normalized coarse Schwarzian computed from the actual inverse
branches of the marked triangle quotient. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYCoarsePhysicalFormula

open Filter Topology
open scoped UpperHalfPlane
open WPNativeBolzaEvaluation (Geometry)
open R2EOctagonBelyiSide.Action (pTriangle)
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient branchValues)
open R2FMetricTransport.Base (BiholomorphicComparison)
open KYCoarsePotential (ordinary potential)
open KYRatioSchwarzian (schwarzian)

theorem potential_eq_model (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) {w : ℂ} (ho : w ∈ ordinary) :
    potential N w = KYCoarsePoleValues.model w := by
  have hOrd (v : ℂ) : v ∈ ordinary ↔ v ≠ 0 ∧ v ≠ 1 := by
    simp [ordinary, branchValues]
  have hDiff (v : ℂ) (h₀ : v ≠ 0) (h₁ : v ≠ 1) :
      DifferentiableAt ℂ (potential N) v :=
    (KYCoarsePotential.potential_analyticAt G F ((hOrd v).mpr ⟨h₀, h₁⟩)).differentiableAt
  obtain ⟨h₀, h₁⟩ := (hOrd w).mp ho
  exact KYCoarsePoleValues.eq_model _ hDiff (KYCoarseFinitePoles.at_zero G F)
    (KYCoarseFinitePoles.at_one G F) (KYCoarsePhysicalInfinity.at_infinity G F) w h₀ h₁

theorem schwarzian_eq_model (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) {w : ℂ} (ho : w ∈ ordinary)
    {g : ℂ → ℍ} (ha : AnalyticAt ℂ (fun v => (g v : ℂ)) w)
    (hd : deriv (fun v => (g v : ℂ)) w ≠ 0)
    (hb : (fun v => N.map (pTriangle (g v))) =ᶠ[𝓝 w] (fun v => (v : OnePoint ℂ))) :
    schwarzian (fun v => (g v : ℂ)) w = KYCoarsePoleValues.model w :=
  (KYCoarsePotential.potential_of_branch G F ho ha hd hb).symm.trans
    (potential_eq_model G F ho)

end Bolza.KYBall.KYCoarsePhysicalFormula

#print axioms Bolza.KYBall.KYCoarsePhysicalFormula.potential_eq_model
#print axioms Bolza.KYBall.KYCoarsePhysicalFormula.schwarzian_eq_model
