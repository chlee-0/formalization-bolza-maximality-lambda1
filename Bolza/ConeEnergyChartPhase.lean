/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.LocalMaximalityCurveCoefficient
import Mathlib.Tactic.Ring

/-! Evaluate the selected quadratic and cubic densities in any actual chart. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.ConeEnergyChartPhase

open Complex GluedCurve CurveAtlas
open scoped ComplexConjugate Manifold

local notation "Ic" => 𝓘(ℝ, ℂ)
local notation "localCov" => LocalMaximalityCurveCoefficient.localCoefficient
local notation "selectedCov" => LocalMaximalityCurveCoefficient.coefficient

/-- The normalized coefficient of a native tangent vector uses the
covector phase of the actual overlap. -/
theorem local_covector_change
    (rho : ∀ i k, FrameRegularity.Patch i k → ℝ)
    (hr : FrameChange.Compatible rho) (hpos : ∀ i k p, 0 < rho i k p)
    (i j : Bool) (k l : Kind) (p : Space)
    (hp : p ∈ (chart i k).source) (hq : p ∈ (chart j l).source)
    (v : TangentSpace Ic p) :
    localCov rho j l p hq v = FrameChange.phase i j k l p * localCov rho i k p hp v := by
  let m := FrameChange.multiplier i j k l p
  let q := FrameChange.phase i j k l p
  let z := LocalConformalFrame.coordinates i k p hp v
  let r := Real.sqrt (rho j l ⟨p, hq⟩)
  have hm : m ≠ 0 := FrameChange.multiplier_ne_zero i j k l p hp hq
  have hSq : (‖m‖ : ℂ) ^ 2 = conj m * m := by
    rw [← Complex.ofReal_pow, Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
  have hPhase : q * (‖m‖ : ℂ) = conj m := by
    calc
      q * (‖m‖ : ℂ) = (‖m‖ : ℂ) ^ 2 / m := by
        change (‖m‖ : ℂ) / m * (‖m‖ : ℂ) = _
        ring
      _ = _ := by rw [hSq, mul_div_cancel_right₀ _ hm]
  unfold LocalMaximalityCurveCoefficient.localCoefficient
  rw [FrameChange.coordinates_change i j k l p hp hq,
    FrameChange.sqrt_density i j k l p _ _ (hpos j l ⟨p, hq⟩) (hr i j k l p hp hq)]
  change ((r / 2 : ℝ) : ℂ) * conj (m * z) =
    q * (((r * ‖m‖ / 2 : ℝ) : ℂ) * conj z)
  simp only [Complex.ofReal_div, Complex.ofReal_mul, map_mul]
  calc
    _ = (r : ℂ) / ((2 : ℝ) : ℂ) * (q * (‖m‖ : ℂ)) * conj z := by rw [hPhase]; ring
    _ = _ := by ring

private theorem weighted_phase (q m a b : ℂ) (hq : normSq q = 1) :
    let m' := m * (conj q) ^ 2
    ‖m'‖ ^ 2 * ((q * a) * conj (q * b)).re = ‖m‖ ^ 2 * (a * conj b).re ∧
    ‖m'‖ ^ 2 * (m' * (q * a) * (q * b)).re = ‖m‖ ^ 2 * (m * a * b).re := by
  have hNorm : ‖q‖ = 1 := by
    rw [normSq_eq_norm_sq] at hq
    simpa only [Real.sqrt_sq (norm_nonneg q), Real.sqrt_one] using congrArg Real.sqrt hq
  have hPair : (q * a) * conj (q * b) = a * conj b := by
    rw [map_mul]
    calc
      _ = (conj q * q) * (a * conj b) := by ring
      _ = _ := by rw [← normSq_eq_conj_mul_self, hq, ofReal_one, one_mul]
  have hCubic : m * (conj q) ^ 2 * (q * a) * (q * b) = m * a * b := by
    calc
      _ = m * (conj q) ^ 2 * (a * q) * (b * q) := by ring
      _ = _ := FormPullback.phase_variation q m a b hq
  dsimp only
  rw [BeltramiEnergy.phase_mu_norm q m hNorm, hPair, hCubic]
  exact ⟨rfl, rfl⟩

/-- The actual selected coefficient products can be evaluated on a common
chart, including the cubic term that uses the inverse square phase. -/
theorem selected_chart_densities
    (C : MeasurableFrame.Cover) (rho : ∀ i k, FrameRegularity.Patch i k → ℝ)
    (hr : FrameChange.Compatible rho) (hpos : ∀ i k p, 0 < rho i k p)
    (mu : ∀ i k, FrameRegularity.Patch i k → ℂ) (hmu : BeltramiEnergy.Compatible mu)
    (V W : ∀ p : Space, TangentSpace Ic p)
    (i : Bool) (k : Kind) (p : Space) (hp : p ∈ (chart i k).source) :
    let m := BeltramiEnergy.selected C mu p
    let a := selectedCov C rho V p
    let b := selectedCov C rho W p
    let m' := mu i k ⟨p, hp⟩
    let a' := localCov rho i k p hp (V p)
    let b' := localCov rho i k p hp (W p)
    ‖m‖ ^ 2 * (a * conj b).re = ‖m'‖ ^ 2 * (a' * conj b').re ∧
    ‖m‖ ^ 2 * (m * a * b).re = ‖m'‖ ^ 2 * (m' * a' * b').re := by
  obtain ⟨j, hj⟩ := C.mem_cell p
  have hOld := (C.cellLift j ⟨p, hj⟩).property
  dsimp only
  rw [BeltramiEnergy.selected_of_mem C mu hj,
    LocalMaximalityCurveCoefficient.coefficient_of_mem C rho V hj,
    LocalMaximalityCurveCoefficient.coefficient_of_mem C rho W hj,
    hmu (C.side j) i (C.kind j) k p hOld hp,
    local_covector_change rho hr hpos (C.side j) i (C.kind j) k p hOld hp (V p),
    local_covector_change rho hr hpos (C.side j) i (C.kind j) k p hOld hp (W p)]
  have h := weighted_phase (FrameChange.phase (C.side j) i (C.kind j) k p)
    (mu (C.side j) (C.kind j) ⟨p, hOld⟩)
    (localCov rho (C.side j) (C.kind j) p hOld (V p))
    (localCov rho (C.side j) (C.kind j) p hOld (W p))
    (FrameChange.phase_unit (C.side j) i (C.kind j) k p hOld hp)
  exact ⟨h.1.symm, h.2.symm⟩

end Bolza.ConeEnergyChartPhase

#print axioms Bolza.ConeEnergyChartPhase.local_covector_change
#print axioms Bolza.ConeEnergyChartPhase.selected_chart_densities
