/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.IntegralAlternatingWeight
import Bolza.KYBall.EnergyCubic

noncomputable section

namespace Bolza.KYBall.IntegralAlternatingLinear

open GluedCurve MeasureTheory WPNativeBolzaEvaluation
open IntegralMixedTransport EnergyIntegral EnergySymmetry AreaResponseVariancePointwise
open scoped BigOperators ComplexConjugate

variable {G : Geometry} {A : ThinPartAmbientL2.Cover G.group G.disjoint}

local notation "μ" => BolzaSpectralInput.nativeVolume G

private def factor (P : Inputs.Frame G A) (i : Fin 3) (p : Space) : ℝ :=
  ∑ j : Fin 3, lin (Inputs.mu G i p) (EnergyFrame.X P j p) (EnergyFrame.X P j p)

private theorem lin_scaled_phase (c n a n' a' : ℂ) (r s : ℝ)
    (hu : Complex.normSq c = 1) (hn : n * conj c ^ 2 = (r : ℂ) * n')
    (ha : a * c = (s : ℂ) * a') (hs : s ^ 2 = 1) :
    lin n a a = r * lin n' a' a' := by
  have hsc : (s : ℂ) ^ 2 = 1 := by exact_mod_cast hs
  have hphase := FormPullback.phase_variation c n a a hu
  have hprod : n * a * a = (r : ℂ) * (n' * a' * a') := by
    rw [← hphase, hn, ha]
    linear_combination ((r : ℂ) * n' * a' ^ 2) * hsc
  unfold lin
  rw [hprod, Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

private theorem diagonal_pull {Ω : Type*} [MeasurableSpace Ω] {vol : Measure Ω}
    (ch : FormPullback.Change vol) (hAnti : ch.anti = false)
    (n a n' a' : Ω → ℂ) (r s : ℝ)
    (hn : ch.beltrami n =ᵐ[vol] r • n') (ha : ch.covector a =ᵐ[vol] s • a')
    (hs : s ^ 2 = 1) :
    ∀ᵐ p ∂vol, lin (n (ch.map p)) (a (ch.map p)) (a (ch.map p)) =
      r * lin (n' p) (a' p) (a' p) := by
  filter_upwards [hn, ha, ch.unit] with p hp hq hu
  have hn' : n (ch.map p) * conj (ch.phase p) ^ 2 = (r : ℂ) * n' p := by
    simpa only [FormPullback.Change.beltrami, hAnti, FormPullback.twist, Bool.false_eq_true,
      if_false, Pi.smul_apply, Complex.real_smul] using hp
  have ha' : a (ch.map p) * ch.phase p = (s : ℂ) * a' p := by
    simpa only [FormPullback.Change.covector, hAnti, FormPullback.twist, Bool.false_eq_true,
      if_false, Pi.smul_apply, Complex.real_smul] using hq
  exact lin_scaled_phase (ch.phase p) (n (ch.map p)) (a (ch.map p)) (n' p) (a' p)
    r s hu hn' ha' hs

private theorem sign_sq (g : Rotation) (j : Fin 3) : g.sign j ^ 2 = 1 := by
  cases g <;> fin_cases j <;> norm_num [Rotation.sign]

private theorem sum_perm (g : Rotation) (f : Fin 3 → ℝ) :
    (∑ j, f (g.perm j)) = ∑ j, f j := by
  cases g
  · rfl
  · rfl
  · simp only [Fin.sum_univ_three]
    change f 2 + f 0 + f 1 = f 0 + f 1 + f 2
    ac_rfl
  · simp only [Fin.sum_univ_three]
    change f 1 + f 0 + f 2 = f 0 + f 1 + f 2
    ac_rfl

private theorem factor_pull (P : Inputs.Frame G A) (g : Rotation) (ch : FormPullback.Change μ)
    (hAnti : ch.anti = false)
    (hB : ∀ i, ch.beltrami (Inputs.mu G i) =ᵐ[μ] g.directionSign i • Inputs.mu G (g.perm i))
    (hX : ∀ i, ch.covector (EnergyFrame.X P i) =ᵐ[μ] g.sign i • EnergyFrame.X P (g.perm i))
    (i : Fin 3) :
    ∀ᵐ p ∂μ, factor P i (ch.map p) = g.directionSign i * factor P (g.perm i) p := by
  have hlin (j : Fin 3) : ∀ᵐ p ∂μ,
      lin (Inputs.mu G i (ch.map p))
        (EnergyFrame.X P j (ch.map p)) (EnergyFrame.X P j (ch.map p)) =
      g.directionSign i * lin (Inputs.mu G (g.perm i) p)
        (EnergyFrame.X P (g.perm j) p) (EnergyFrame.X P (g.perm j) p) :=
    diagonal_pull ch hAnti (Inputs.mu G i) (EnergyFrame.X P j) (Inputs.mu G (g.perm i))
      (EnergyFrame.X P (g.perm j)) (g.directionSign i) (g.sign j) (hB i) (hX j) (sign_sq g j)
  filter_upwards [ae_all_iff.mpr hlin] with p hp
  let f (j : Fin 3) := lin (Inputs.mu G (g.perm i) p) (EnergyFrame.X P j p) (EnergyFrame.X P j p)
  change (∑ j : Fin 3, lin (Inputs.mu G i (ch.map p))
      (EnergyFrame.X P j (ch.map p)) (EnergyFrame.X P j (ch.map p))) =
    g.directionSign i * ∑ j, f j
  calc
    _ = ∑ j, g.directionSign i * f (g.perm j) := Finset.sum_congr rfl fun j _ => hp j
    _ = _ := by
      rw [← Finset.mul_sum]
      exact congrArg (g.directionSign i * ·) (sum_perm g f)

/-- The KY odd-weight cancellation for the real-direction linear-gradient trace. -/
theorem oddReal (P : Inputs.Frame G A) (inp : Inputs.Bounds P) (x y : Budgets.Triple) :
    (∫ p, wMinus G x y p * LX P (ν G x 0) p ∂μ) = 0 := by
  have hX (j : Fin 3) : MemLp (EnergyFrame.X P j) 2 μ :=
    IntegralRegularity.gradient_memLp A (P.phi j) (P.smooth j)
  have hI (i : Fin 3) : Integrable (factor P i) μ :=
    integrable_finsetSum _ fun j _ =>
      lin_integrable (IntegralRegularity.mu_measurable G i).aestronglyMeasurable
        (IntegralRegularity.mu_bound P inp i) (hX j) (hX j)
  have h := IntegralAlternatingWeight.integral_zero P inp (factor P) hI (fun g => by
    obtain ⟨ch, _, ha, hb, hx, _⟩ := rotation_law P g
    exact ⟨ch, ha, hb, factor_pull P g ch ha hb hx⟩) x y x
  refine (integral_congr_ae (ae_of_all _ fun p => congrArg (wMinus G x y p * ·) ?_)).trans h
  simp only [LX, EnergyCubic.pairAt_one, factor, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [EnergySymmetry.ν, AreaResponseDirections.native_expansion, combine, Pi.zero_apply,
    Complex.ofReal_zero, zero_mul, Finset.sum_const_zero, mul_zero, add_zero,
    Fin.sum_univ_three, lin, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

end Bolza.KYBall.IntegralAlternatingLinear
