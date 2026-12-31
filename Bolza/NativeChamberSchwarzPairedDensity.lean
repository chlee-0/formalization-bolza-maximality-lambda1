/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.NativeChamberSchwarzConstants
public import Bolza.ThinPartVertexInverseDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The three Schwarz denominators on the conjugate slice used by the runner. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.NativeChamberSchwarzPairedDensity

open Complex Set MeasureTheory
open scoped ComplexConjugate
open NativeChamberSchwarzGerms (Chart)
open ThinPartVertexEulerIntegral (euler integrand base_slit integrand_integrable)
open ThinPartVertexDensityFactor (power power_ne)
open ThinPartVertexRealDensity (realPower)

/-- Complex conjugation preserves the Euler branch on its defining half-plane. -/
theorem euler_conj (a b c : ℝ) (hb : 0 < b) (hcb : 0 < c-b)
    (z : ℂ) (hz : z.re < 1) : euler a b c (conj z) = conj (euler a b c z) := by
  have hi := integrand_integrable a b c hb hcb z hz
  have hint : (∫ t in (0 : ℝ)..1, conj (integrand a b c z t)) =
      conj (∫ t in (0 : ℝ)..1, integrand a b c z t) :=
    Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm hi
  simp only [euler, map_div₀, conj_ofReal, ← hint]
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
  have hc := conj_cpow (1 - (t : ℂ) * z) (-(a : ℂ))
    (slitPlane_arg_ne_pi (base_slit z hz t ht))
  simp only [map_neg, conj_ofReal, map_sub, map_one, map_mul] at hc
  simp only [integrand, map_mul, conj_ofReal, hc]

/-- The two paired Euler rows have the real conjugation symmetry in every chart. -/
theorem chart_rows_conj (q : Chart) (z : ℂ) (hz : z.re < 1) :
    q.lowerEuler (conj z) = conj (q.lowerEuler z) ∧
      q.upperEuler (conj z) = conj (q.upperEuler z) := by
  have hg : 0 < q.b ∧ 0 < q.c - q.b ∧ 0 < q.upperB ∧ 0 < q.upperC - q.upperB := by
    cases q <;> norm_num [Chart.b, Chart.c, Chart.upperB, Chart.upperC, Chart.c₂,
      Chart.a, Chart.alpha₂, Chart.alpha₃, Chart.order, Chart.secondOrder, Chart.thirdOrder]
  exact ⟨euler_conj _ _ _ hg.1 hg.2.1 z hz, euler_conj _ _ _ hg.2.2.1 hg.2.2.2 z hz⟩

private theorem real_normSq (r : ℝ) : normSq (r : ℂ) = r ^ 2 := by
  simp [Complex.normSq_apply, pow_two]

/-- The literal paired denominator, with the separate power factor P. -/
def denominator (q : Chart) (z zs P : ℂ) : ℂ :=
  (q.cA : ℂ) * q.lowerEuler z * q.lowerEuler zs +
    (q.cB : ℂ) * P * q.upperEuler z * q.upperEuler zs

/-- On the conjugate slice the runner denominator equals the norm of the
lower row times the disk factor, with the literal coefficient cA. -/
theorem denominator_eq (q : Chart) (z : ℂ) (hz : z.re < 1) (hh : q.lowerEuler z ≠ 0) :
    denominator q z (conj z) (normSq (z ^ (1 - (q.c : ℂ))) : ℂ) =
      ((q.cA * normSq (q.lowerEuler z) * (1 - normSq (q.quotient z)) : ℝ) : ℂ) := by
  obtain ⟨hl, hu⟩ := chart_rows_conj q z hz
  have hs : q.diskScale ^ 2 = -q.cB / q.cA :=
    Real.sq_sqrt (div_nonneg (neg_nonneg.mpr q.cB_neg.le) q.cA_pos.le)
  have hQ : normSq (q.quotient z) =
      q.diskScale ^ 2 * normSq (z ^ (1 - (q.c : ℂ))) * normSq (q.upperEuler z) /
        normSq (q.lowerEuler z) := by
    rw [Chart.quotient, normSq_div, normSq_mul, normSq_mul, real_normSq]
  have hNorm (v : ℂ) : v * conj v = (normSq v : ℂ) := by
    rw [mul_comm, ← normSq_eq_conj_mul_self]
  have hReal : q.cA * normSq (q.lowerEuler z) +
      q.cB * normSq (z ^ (1 - (q.c : ℂ))) * normSq (q.upperEuler z) =
      q.cA * normSq (q.lowerEuler z) * (1 - normSq (q.quotient z)) := by
    rw [hQ, hs]
    field_simp [q.cA_pos.ne', (normSq_pos.mpr hh).ne'] <;> ring
  calc
    _ = ((q.cA * normSq (q.lowerEuler z) +
          q.cB * normSq (z ^ (1 - (q.c : ℂ))) * normSq (q.upperEuler z) : ℝ) : ℂ) := by
      rw [denominator, hl, hu]
      push_cast
      rw [← hNorm (q.lowerEuler z), ← hNorm (q.upperEuler z)]
      ring
    _ = _ := congrArg (fun u : ℝ => (u : ℂ)) hReal

/-- The Schwarz quotient gives the literal paired coefficient before
composition with the octahedral rational argument. -/
theorem coefficient_eq (q : Chart) (z : ℂ) (hz : z.re < 1) (hcut : z ∈ slitPlane)
    (hh : q.lowerEuler z ≠ 0) (hDisk : ‖q.quotient z‖ < 1) :
    4 * normSq (deriv q.quotient z) / (1 - normSq (q.quotient z)) ^ 2 =
      4 * q.k3 ^ 2 * normSq (z ^ (-(q.c : ℂ))) /
        ((denominator q z (conj z) (normSq (z ^ (1 - (q.c : ℂ))) : ℂ)).re ^ 2 *
          normSq (power (1-z) (q.c₂ : ℂ))) := by
  have hn : normSq (q.lowerEuler z) ≠ 0 := (normSq_pos.mpr hh).ne'
  have hp : normSq (power (1-z) (q.c₂ : ℂ)) ≠ 0 :=
    (normSq_pos.mpr (power_ne _ _)).ne'
  have hd : 1 - normSq (q.quotient z) ≠ 0 := by
    rw [normSq_eq_norm_sq]
    have hpos := norm_nonneg (q.quotient z)
    exact (show 0 < 1 - ‖q.quotient z‖ ^ 2 by nlinarith).ne'
  rw [(q.quotient_hasDerivAt z hz hcut hh).deriv, denominator_eq q z hz hh, ofReal_re]
  simp only [normSq_div, normSq_mul, real_normSq, map_pow]
  field_simp [hn, hp, hd, q.cA_pos.ne'] <;> ring

theorem normSq_power_real (z : ℂ) (a : ℝ) :
    normSq (power z (a : ℂ)) = realPower (normSq z) a := by
  rw [normSq_eq_norm_sq, normSq_eq_norm_sq, ThinPartVertexInverseDensity.power_norm,
    realPower, realPower, ← Real.exp_natCast_mul, Real.log_pow]
  congr 1
  ring

theorem normSq_cpow_real (z : ℂ) (a : ℝ) (hz : z ≠ 0) :
    normSq (z ^ (a : ℂ)) = realPower (normSq z) a := by
  rw [Complex.cpow_def_of_ne_zero hz]
  exact normSq_power_real _ _

/-- On the real slice the paired power factors use precisely the
runner exponents 1−c, −c and alpha₂, before rational pullback. -/
theorem coefficient_real_slice_eq (q : Chart) (z : ℂ) (hz : z.re < 1) (hcut : z ∈ slitPlane)
    (hh : q.lowerEuler z ≠ 0) (hDisk : ‖q.quotient z‖ < 1) :
    4 * normSq (deriv q.quotient z) / (1 - normSq (q.quotient z)) ^ 2 =
      4 * q.k3 ^ 2 * realPower (normSq z) (-q.c) /
        ((denominator q z (conj z) (realPower (normSq z) (1-q.c) : ℂ)).re ^ 2 *
          realPower (normSq (1-z)) q.alpha₂) := by
  have h₀ := slitPlane_ne_zero hcut
  have hP : normSq (z ^ (1 - (q.c : ℂ))) = realPower (normSq z) (1-q.c) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
    exact normSq_cpow_real _ _ h₀
  have hlead : normSq (z ^ (-(q.c : ℂ))) = realPower (normSq z) (-q.c) := by
    rw [← Complex.ofReal_neg]
    exact normSq_cpow_real _ _ h₀
  have he : q.c₂ = q.alpha₂ := by unfold Chart.c₂ Chart.a Chart.b; ring
  rw [coefficient_eq q z hz hcut hh hDisk, hP, hlead, he, normSq_power_real]

end Bolza.NativeChamberSchwarzPairedDensity

#print axioms Bolza.NativeChamberSchwarzPairedDensity.euler_conj
#print axioms Bolza.NativeChamberSchwarzPairedDensity.chart_rows_conj
#print axioms Bolza.NativeChamberSchwarzPairedDensity.denominator_eq
#print axioms Bolza.NativeChamberSchwarzPairedDensity.coefficient_eq
#print axioms Bolza.NativeChamberSchwarzPairedDensity.coefficient_real_slice_eq
#print axioms Bolza.NativeChamberSchwarzPairedDensity.normSq_power_real
#print axioms Bolza.NativeChamberSchwarzPairedDensity.normSq_cpow_real
