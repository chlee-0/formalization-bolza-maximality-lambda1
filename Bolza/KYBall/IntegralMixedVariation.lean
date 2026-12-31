/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.IntegralRegularity
import Bolza.KYBall.AreaResponseDirections
import Bolza.T3NativeCharacterIdentity

noncomputable section

namespace Bolza.KYBall.IntegralMixedVariation

open GluedCurve MeasureTheory WPNativeBolzaEvaluation
open scoped BigOperators ENNReal

private theorem variation_add_coeff {Ω : Type*} [MeasurableSpace Ω] {vol : Measure Ω}
    (n m a b : Ω → ℂ)
    (hn : Integrable (fun p => (n p * a p * b p).re) vol)
    (hm : Integrable (fun p => (m p * a p * b p).re) vol) :
    FormPullback.variation vol (n + m) a b =
      FormPullback.variation vol n a b + FormPullback.variation vol m a b := by
  unfold FormPullback.variation
  have he : (fun p => ((n + m) p * a p * b p).re) =
      fun p => (n p * a p * b p).re + (m p * a p * b p).re := by
    funext p
    rw [Pi.add_apply, add_mul, add_mul, Complex.add_re]
  rw [he, integral_add hn hm]
  ring

private theorem two_block_variation {Ω : Type*} [MeasurableSpace Ω] {vol : Measure Ω}
    (n m : Fin 3 → Ω → ℂ) (a b : Ω → ℂ) (x y : Budgets.Triple)
    (hn : ∀ k, MemLp (n k) ∞ vol) (hm : ∀ k, MemLp (m k) ∞ vol)
    (ha : MemLp a 2 vol) (hb : MemLp b 2 vol) :
    FormPullback.variation vol ((∑ k, x k • n k) + ∑ k, y k • m k) a b =
      (∑ k, x k * FormPullback.variation vol (n k) a b) +
        ∑ k, y k * FormPullback.variation vol (m k) a b := by
  have hxn : MemLp (∑ k, x k • n k) ∞ vol := by
    change MemLp (fun p => (∑ k, x k • n k) p) ∞ vol
    simpa only [Finset.sum_apply] using
      (memLp_finsetSum Finset.univ (fun (k : Fin 3) _ => (hn k).const_smul (x k)))
  have hym : MemLp (∑ k, y k • m k) ∞ vol := by
    change MemLp (fun p => (∑ k, y k • m k) p) ∞ vol
    simpa only [Finset.sum_apply] using
      (memLp_finsetSum Finset.univ (fun (k : Fin 3) _ => (hm k).const_smul (y k)))
  have product (f : Ω → ℂ) (hf : MemLp f ∞ vol) :
      Integrable (fun p => (f p * a p * b p).re) vol := by
    have hi := Complex.reCLM.integrable_comp ((ha.integrable_mul hb).mul_of_top_right hf)
    simpa only [Function.comp_apply, Complex.reCLM_apply, Pi.mul_apply, mul_assoc] using hi
  rw [variation_add_coeff _ _ a b (product _ hxn) (product _ hym),
    T3NativeCharacterIdentity.variation_sum vol Finset.univ x n a b (fun k _ => product _ (hn k)),
    T3NativeCharacterIdentity.variation_sum vol Finset.univ y m a b (fun k _ => product _ (hm k))]

private theorem direction_sum (G : Geometry) (x y : Budgets.Triple) :
    T3NativeFullEnergy.nativeMu G x y =
      (∑ k, x k • Inputs.mu G k) + ∑ k, y k • (Complex.I • Inputs.mu G k) := by
  funext p
  rw [AreaResponseDirections.native_expansion G x y p]
  simp only [AreaResponseVariancePointwise.combine, Pi.add_apply, Finset.sum_apply,
    Pi.smul_apply, Complex.real_smul, smul_eq_mul, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl (fun k _ => by ring)

variable {G : Geometry} {A : ThinPartAmbientL2.Cover G.group G.disjoint}
local notation "μ" => BolzaSpectralInput.nativeVolume G
local notation "X" => EnergyFrame.X
local notation "dZ" => fun (P : Inputs.Frame G A) i => Reference.gradient G (Inputs.Z P i)

/-- Expand the native mixed variation on the two WP-normalized real bases. -/
theorem variation_axis_sum (P : Inputs.Frame G A) (inp : Inputs.Bounds P)
    (x y : Budgets.Triple) (i j : Fin 3) :
    FormPullback.variation μ (T3NativeFullEnergy.nativeMu G x y) (X P i) (dZ P j) =
      (∑ k, x k * FormPullback.variation μ (Inputs.mu G k) (X P i) (dZ P j)) +
        ∑ k, y k * FormPullback.variation μ (Complex.I • Inputs.mu G k) (X P i) (dZ P j) := by
  have hX : MemLp (X P i) 2 μ :=
    IntegralRegularity.gradient_memLp A _ (P.smooth i)
  have hZ : MemLp (dZ P j) 2 μ :=
    IntegralRegularity.gradient_memLp A _ (Inputs.smooth_Z P j)
  have hn (k : Fin 3) : MemLp (Inputs.mu G k) ∞ μ := IntegralRegularity.axis_top P inp k
  have hm (k : Fin 3) : MemLp (Complex.I • Inputs.mu G k) ∞ μ := (hn k).const_smul Complex.I
  rw [direction_sum G x y]
  exact two_block_variation (Inputs.mu G) (fun k => Complex.I • Inputs.mu G k)
    (X P i) (dZ P j) x y hn hm hX hZ

end Bolza.KYBall.IntegralMixedVariation
