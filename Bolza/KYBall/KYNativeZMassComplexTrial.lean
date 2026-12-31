/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZMassRealGeometry

/-! Complex continuation of the squared octagon trial using two disk arguments.
On the real square the second argument is the conjugate of the first. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZMassComplexTrial

open Complex
open scoped ComplexConjugate BigOperators
open KleinDiskCoframe (diskToKlein)
open OctagonResidualTrial (coefficients polynomial)
open OctagonTrialColumns (trialZ)
open PaperSkeleton.SurfaceTheta.DoubleTrial.KleinDensity (d)

def polynomialC (s w : ℂ) : ℂ :=
  ((1 - s) * (2 - s) ^ 2 + w) / 4000000000 *
    ∑ j ∈ Finset.range 7, ∑ i ∈ Finset.range (27 - 4 * j),
      (((coefficients[j]?.getD #[])[i]?.getD 0 : ℤ) : ℂ) * (s - 3 / 5) ^ i * w ^ j

theorem polynomial_real (s w : ℝ) : polynomialC s w = (polynomial s w : ℂ) := by
  unfold polynomialC polynomial OctagonResidualTrial.sideFactor
  push_cast <;> rfl

theorem polynomial_conj (s w : ℂ) :
    polynomialC (conj s) (conj w) = conj (polynomialC s w) := by
  simp only [polynomialC, map_add, map_sub, map_one, map_mul, map_pow, map_div₀,
    map_ofNat, map_intCast, map_sum]

def radial (z w : ℂ) : ℂ := (1 - z * w) / (1 + z * w)

def klein (z w : ℂ) : ℂ := 2 * z / (1 + z * w)

def angle (z w : ℂ) : ℂ := (klein z w ^ 4 + klein w z ^ 4) / 2

def squareTrial (z w : ℂ) : ℂ :=
  radial z w ^ 3 *
    polynomialC ((Real.sqrt 2 : ℂ) * (1 - radial z w ^ 2)) (angle z w ^ 2 / 4) ^ 2

theorem squareTrial_swap (z w : ℂ) : squareTrial w z = squareTrial z w := by
  have hR : radial w z = radial z w := by simp only [radial, mul_comm w z]
  have hA : angle w z = angle z w := by simp only [angle, add_comm (klein w z ^ 4)]
  simp only [squareTrial, hR, hA]

theorem squareTrial_conj (z w : ℂ) :
    squareTrial (conj z) (conj w) = conj (squareTrial z w) := by
  have hR : radial (conj z) (conj w) = conj (radial z w) := by
    simp only [radial, map_div₀, map_sub, map_add, map_mul, map_one]
  have hK (a b : ℂ) : klein (conj a) (conj b) = conj (klein a b) := by
    simp only [klein, map_div₀, map_add, map_mul, map_one, map_ofNat]
  have hA : angle (conj z) (conj w) = conj (angle z w) := by
    simp only [angle, hK, map_div₀, map_add, map_pow, map_ofNat]
  have hs : (Real.sqrt 2 : ℂ) * (1 - radial (conj z) (conj w) ^ 2) =
      conj ((Real.sqrt 2 : ℂ) * (1 - radial z w ^ 2)) := by
    simp only [hR, map_mul, map_sub, map_one, map_pow, conj_ofReal]
  have hw : angle (conj z) (conj w) ^ 2 / 4 = conj (angle z w ^ 2 / 4) := by
    simp only [hA, map_div₀, map_pow, map_ofNat]
  rw [squareTrial, squareTrial, hs, hw, polynomial_conj, hR]
  simp only [map_mul, map_pow]

theorem squareTrial_real (z : ℂ) (hz : ‖z‖ < 1) :
    squareTrial z (conj z) = ((trialZ (diskToKlein z) ^ 2 : ℝ) : ℂ) := by
  let p := diskToKlein z
  let e : ℝ := (1 - normSq z) / (1 + normSq z)
  have hNorm : normSq z < 1 := by
    rw [normSq_eq_norm_sq]
    simpa only [one_pow] using (sq_lt_sq₀ (norm_nonneg z) zero_le_one).mpr hz
  have he : 0 ≤ e := div_nonneg (sub_nonneg.mpr hNorm.le)
    (add_nonneg zero_le_one (normSq_nonneg _))
  have hd : d p = e ^ 2 := KYNativeZMassRealGeometry.klein_defect z
  have hDef : 1 - e ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
    rw [← hd]
    unfold d
    ring
  have hRad : radial z (conj z) = (e : ℂ) := by
    rw [radial, mul_conj]
    push_cast [e] <;> rfl
  have hK : klein z (conj z) = (p.1 : ℂ) + (p.2 : ℂ) * I := by
    rw [klein, mul_conj]
    rw [show (1 : ℂ) + (normSq z : ℂ) = ((1 + normSq z : ℝ) : ℂ) by push_cast; rfl]
    apply Complex.ext <;>
      simp only [p, diskToKlein, div_ofReal_re, div_ofReal_im, add_re, add_im, mul_re, mul_im,
        ofReal_re, ofReal_im, I_re, I_im, zero_mul, mul_zero, mul_one,
        sub_zero, zero_sub, add_zero, zero_add] <;>
      simp only [show (2 : ℂ).re = 2 by rfl, show (2 : ℂ).im = 0 by rfl,
        zero_mul, sub_zero, add_zero, zero_add]
  have hKs : klein (conj z) z = (p.1 : ℂ) - (p.2 : ℂ) * I := by
    have h : klein (conj z) z = conj (klein z (conj z)) := by
      simp only [klein, map_div₀, map_mul, map_add, map_one, map_ofNat, conj_conj]
    rw [h, hK]
    simp only [map_add, map_mul, conj_ofReal, conj_I, mul_neg, ← sub_eq_add_neg]
  have hA : angle z (conj z) = ((p.1 ^ 4 - 6 * p.1 ^ 2 * p.2 ^ 2 + p.2 ^ 4 : ℝ) : ℂ) := by
    rw [angle, hK, hKs]
    push_cast
    have hI : I ^ 4 = (1 : ℂ) := by
      rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, I_sq]
      norm_num
    ring_nf
    simp only [I_sq, hI]
    ring
  have hAReal : p.1 ^ 4 - 6 * p.1 ^ 2 * p.2 ^ 2 + p.2 ^ 4 =
      (p.1 ^ 2 + p.2 ^ 2) ^ 2 - 8 * p.1 ^ 2 * p.2 ^ 2 := by ring
  let n := p.1 ^ 2 + p.2 ^ 2
  let A := n ^ 2 - 8 * p.1 ^ 2 * p.2 ^ 2
  have hReadout : trialZ p ^ 2 = e ^ 3 * polynomial (Real.sqrt 2 * n) (A ^ 2 / 4) ^ 2 :=
    KYNativeZMassRealGeometry.trial_square p he hd
  change squareTrial z (conj z) = ((trialZ p ^ 2 : ℝ) : ℂ)
  rw [squareTrial, hRad, hA, hAReal, hReadout]
  have hS : (Real.sqrt 2 : ℂ) * (1 - (e : ℂ) ^ 2) = (Real.sqrt 2 * n : ℝ) := by
    exact_mod_cast congrArg (fun a : ℝ => Real.sqrt 2 * a) hDef
  have hOmega : (((A : ℝ) : ℂ) ^ 2 / 4) = ((A ^ 2 / 4 : ℝ) : ℂ) := by push_cast; rfl
  change (e : ℂ) ^ 3 * polynomialC _ ((A : ℂ) ^ 2 / 4) ^ 2 =
    ((e ^ 3 * polynomial (Real.sqrt 2 * n) (A ^ 2 / 4) ^ 2 : ℝ) : ℂ)
  rw [hS, hOmega, polynomial_real]
  push_cast <;> rfl

theorem polynomial_analytic {s w : ℂ → ℂ} {x : ℂ}
    (hs : AnalyticAt ℂ s x) (hw : AnalyticAt ℂ w x) :
    AnalyticAt ℂ (fun z => polynomialC (s z) (w z)) x := by
  have h₁ : AnalyticAt ℂ (fun z => 1 - s z) x := analyticAt_const.sub hs
  have h₂ : AnalyticAt ℂ (fun z => 2 - s z) x := analyticAt_const.sub hs
  have finiteSum (n : ℕ) (F : ℕ → ℂ → ℂ) (hF : ∀ i, AnalyticAt ℂ (F i) x) :
      AnalyticAt ℂ (fun z => ∑ i ∈ Finset.range n, F i z) x := by
    induction n with
    | zero => simpa only [Finset.range_zero, Finset.sum_empty] using
        (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (0 : ℂ)) x)
    | succ n ih =>
      have hAdd : AnalyticAt ℂ (fun z => (∑ i ∈ Finset.range n, F i z) + F n z) x :=
        ih.add (hF n)
      simpa only [Finset.sum_range_succ] using hAdd
  have hTable : AnalyticAt ℂ (fun z => ∑ j ∈ Finset.range 7, ∑ i ∈ Finset.range (27 - 4 * j),
      (((coefficients[j]?.getD #[])[i]?.getD 0 : ℤ) : ℂ) * (s z - 3 / 5) ^ i * w z ^ j) x := by
    apply finiteSum
    intro j
    apply finiteSum
    intro i
    exact (analyticAt_const.mul ((hs.sub analyticAt_const).pow i)).mul (hw.pow j)
  have hSide : AnalyticAt ℂ (fun z => ((1 - s z) * (2 - s z) ^ 2 + w z) / 4000000000) x :=
    ((h₁.mul (h₂.pow 2)).add hw).div_const
  exact hSide.mul hTable

theorem squareTrial_analytic {f g : ℂ → ℂ} {x : ℂ}
    (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) (hDen : 1 + f x * g x ≠ 0) :
    AnalyticAt ℂ (fun z => squareTrial (f z) (g z)) x := by
  have hDenA : AnalyticAt ℂ (fun z => 1 + f z * g z) x := analyticAt_const.add (hf.mul hg)
  have hNumA : AnalyticAt ℂ (fun z => 1 - f z * g z) x := analyticAt_const.sub (hf.mul hg)
  have hR : AnalyticAt ℂ (fun z => radial (f z) (g z)) x := hNumA.div hDenA hDen
  have hK : AnalyticAt ℂ (fun z => klein (f z) (g z)) x :=
    (analyticAt_const.mul hf).div hDenA hDen
  have hKS : AnalyticAt ℂ (fun z => klein (g z) (f z)) x := by
    have h : AnalyticAt ℂ (fun z => 2 * g z / (1 + f z * g z)) x :=
      (analyticAt_const.mul hg).div hDenA hDen
    simpa only [klein, mul_comm (g _) (f _)] using h
  have hAngle : AnalyticAt ℂ (fun z => angle (f z) (g z)) x :=
    ((hK.pow 4).add (hKS.pow 4)).div_const
  have hs : AnalyticAt ℂ (fun z => (Real.sqrt 2 : ℂ) * (1 - radial (f z) (g z) ^ 2)) x :=
    analyticAt_const.mul (analyticAt_const.sub (hR.pow 2))
  have hw : AnalyticAt ℂ (fun z => angle (f z) (g z) ^ 2 / 4) x := (hAngle.pow 2).div_const
  exact (hR.pow 3).mul ((polynomial_analytic hs hw).pow 2)

end Bolza.KYBall.KYNativeZMassComplexTrial

#print axioms Bolza.KYBall.KYNativeZMassComplexTrial.polynomial_real
#print axioms Bolza.KYBall.KYNativeZMassComplexTrial.polynomial_conj
#print axioms Bolza.KYBall.KYNativeZMassComplexTrial.squareTrial_swap
#print axioms Bolza.KYBall.KYNativeZMassComplexTrial.squareTrial_conj
#print axioms Bolza.KYBall.KYNativeZMassComplexTrial.squareTrial_real
#print axioms Bolza.KYBall.KYNativeZMassComplexTrial.squareTrial_analytic
