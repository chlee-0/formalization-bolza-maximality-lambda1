/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KleinOctagonSquare
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-! Exact unweighted monomial integrals for the residual trial. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace Bolza.KYBall.KleinResidualWedgeMoments

open Set MeasureTheory
open ThinPartFermi (Plane)

/-- Wedge in normalized side coordinates. The residual trial uses
the slope `√2 - 1`. -/
def wedge (k : ℝ) : Set Plane :=
  {p | 0 < p.2 ∧ p.2 < k * p.1 ∧ p.1 < 1}

private theorem wedge_measurable (k : ℝ) : MeasurableSet (wedge k) := by
  unfold wedge
  measurability

private theorem coord_pos {k : ℝ} (hk : 0 < k) {p : Plane} (hp : p ∈ wedge k) :
    0 < p.1 :=
  (mul_pos_iff_of_pos_left hk).mp (hp.1.trans hp.2.1)

theorem integrableOn_wedge {k : ℝ} (hk : 0 < k) {f : Plane → ℝ}
    (hf : Continuous f) : IntegrableOn f (wedge k) :=
  (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (show wedge k ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) k from fun p hp =>
      ⟨⟨(coord_pos hk hp).le, hp.2.2.le⟩,
        ⟨hp.1.le, (hp.2.1.trans_le (mul_le_of_le_one_right hk.le hp.2.2.le)).le⟩⟩)

theorem integral_Ioo_pow {b : ℝ} (hb : 0 ≤ b) (n : ℕ) :
    (∫ x in Ioo 0 b, x ^ n) = b ^ (n + 1) / ((n : ℝ) + 1) := by
  have he : Ioo (0 : ℝ) b =ᵐ[(volume : Measure ℝ)] Ioc 0 b := by
    have hn : ∀ᵐ x : ℝ ∂volume, x ≠ b := by
      apply ae_iff.mpr
      simp only [not_not]
      change (volume : Measure ℝ) ({b} : Set ℝ) = 0
      exact measure_singleton b
    filter_upwards [hn] with x hx
    exact ⟨fun hx' => ⟨hx'.1, hx'.2.le⟩, fun hx' => ⟨hx'.1, lt_of_le_of_ne hx'.2 hx⟩⟩
  rw [setIntegral_congr_set he, ← intervalIntegral.integral_of_le hb, integral_pow,
    zero_pow (Nat.succ_ne_zero n), sub_zero]

/-- A monomial on the side-normal wedge integrates to one exact scalar.
This is the analytic rule before the rational and quadratic-field arithmetic. -/
theorem integral_wedge_monomial {k : ℝ} (hk : 0 < k) (i j : ℕ) :
    (∫ p in wedge k, p.1 ^ i * p.2 ^ j) =
      k ^ (j + 1) / (((j : ℝ) + 1) * ((i : ℝ) + (j : ℝ) + 2)) := by
  let f : Plane → ℝ := fun p => p.1 ^ i * p.2 ^ j
  have hi := (integrable_indicator_iff (wedge_measurable k)).mpr
    (integrableOn_wedge hk (f := f) (by unfold f; fun_prop))
  have hs (x : ℝ) :
      (∫ y : ℝ, (wedge k).indicator f (x, y)) =
        (Ioo (0 : ℝ) 1).indicator
          (fun u => (k ^ (j + 1) / ((j : ℝ) + 1)) * u ^ (i + j + 1)) x := by
    by_cases hx : x ∈ Ioo (0 : ℝ) 1
    · have he : (fun y : ℝ => (wedge k).indicator f (x, y)) =
          (Ioo (0 : ℝ) (k*x)).indicator (fun y => x ^ i * y ^ j) := by
        funext y
        by_cases hy : y ∈ Ioo (0 : ℝ) (k*x)
        · rw [indicator_of_mem hy, indicator_of_mem (show (x,y) ∈ wedge k from ⟨hy.1, hy.2, hx.2⟩)]
        · have hny : (x,y) ∉ wedge k := fun h => hy ⟨h.1, h.2.1⟩
          rw [indicator_of_notMem hy, indicator_of_notMem hny]
      rw [he, integral_indicator measurableSet_Ioo, integral_const_mul,
        integral_Ioo_pow (mul_nonneg hk.le hx.1.le), indicator_of_mem hx, mul_pow,
        show i + j + 1 = i + (j + 1) by omega, pow_add]
      ring
    · have he : (fun y : ℝ => (wedge k).indicator f (x, y)) = 0 := by
        funext y
        exact indicator_of_notMem (fun h => hx ⟨coord_pos hk h, h.2.2⟩) f
      rw [he, indicator_of_notMem hx]
      simp
  change (∫ p in wedge k, f p ∂((volume : Measure ℝ).prod volume)) = _
  rw [← integral_indicator (wedge_measurable k), integral_prod _ hi]
  simp_rw [hs]
  rw [integral_indicator measurableSet_Ioo, integral_const_mul, integral_Ioo_pow zero_le_one,
    one_pow, div_mul_div_comm, mul_one]
  push_cast
  ring

/-- Integrate a finite coefficient table by the same weight for each
monomial. This specializes to the squared mass and load polynomials. -/
theorem integral_wedge_polynomial {k : ℝ} (hk : 0 < k)
    (support : Finset (ℕ × ℕ)) (coeff : ℕ × ℕ → ℝ) :
    (∫ p in wedge k, ∑ m ∈ support, coeff m * (p.1 ^ m.1 * p.2 ^ m.2)) =
      ∑ m ∈ support, coeff m *
        (k ^ (m.2 + 1) / (((m.2 : ℝ) + 1) * ((m.1 : ℝ) + (m.2 : ℝ) + 2))) := by
  have hi (m : ℕ × ℕ) :
      IntegrableOn (fun p : Plane => coeff m * (p.1 ^ m.1 * p.2 ^ m.2)) (wedge k) :=
    integrableOn_wedge hk (by fun_prop)
  rw [integral_finsetSum _ (fun m _ => hi m)]
  apply Finset.sum_congr rfl
  intro m _
  rw [integral_const_mul, integral_wedge_monomial hk]

end Bolza.KYBall.KleinResidualWedgeMoments

#print axioms Bolza.KYBall.KleinResidualWedgeMoments.integrableOn_wedge
#print axioms Bolza.KYBall.KleinResidualWedgeMoments.integral_wedge_monomial

#print axioms Bolza.KYBall.KleinResidualWedgeMoments.integral_wedge_polynomial

#print axioms Bolza.KYBall.KleinResidualWedgeMoments.integral_Ioo_pow
