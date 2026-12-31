/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.IntegralAlternatingWeight
import Bolza.KYBall.EnergyCubic

noncomputable section

namespace Bolza.KYBall.IntegralAlternatingCross

open GluedCurve MeasureTheory WPNativeBolzaEvaluation
open IntegralMixedTransport EnergyIntegral EnergySymmetry
open scoped BigOperators ComplexConjugate

variable {G : Geometry} {A : ThinPartAmbientL2.Cover G.group G.disjoint}

local notation "μ" => BolzaSpectralInput.nativeVolume G

private def factor (P : Inputs.Frame G A) (i : Fin 3) (p : Space) : ℝ :=
  -base (EnergyFrame.X P i p) (Reference.gradient G (Inputs.Z P i) p)

private theorem factor_pull (P : Inputs.Frame G A) (g : Rotation) (ch : FormPullback.Change μ)
    (hAnti : ch.anti = false)
    (hX : ∀ i, ch.covector (EnergyFrame.X P i) =ᵐ[μ] g.sign i • EnergyFrame.X P (g.perm i))
    (hZ : ∀ i, ch.covector (Reference.gradient G (Inputs.Z P i)) =ᵐ[μ]
      g.det • Reference.gradient G (Inputs.Z P (g.perm i))) (i : Fin 3) :
    ∀ᵐ p ∂μ, factor P i (ch.map p) = g.directionSign i * factor P (g.perm i) p := by
  filter_upwards [hX i, hZ i, ch.unit] with p hx hz hu
  have hx' : EnergyFrame.X P i (ch.map p) * ch.phase p = (g.sign i : ℂ) *
      EnergyFrame.X P (g.perm i) p := by
    simpa only [FormPullback.Change.covector, hAnti, FormPullback.twist, Bool.false_eq_true,
      if_false, Pi.smul_apply, Complex.real_smul] using hx
  have hz' : Reference.gradient G (Inputs.Z P i) (ch.map p) * ch.phase p = (g.det : ℂ) *
      Reference.gradient G (Inputs.Z P (g.perm i)) p := by
    simpa only [FormPullback.Change.covector, hAnti, FormPullback.twist, Bool.false_eq_true,
      if_false, Pi.smul_apply, Complex.real_smul] using hz
  have hc : ch.phase p * conj (ch.phase p) = 1 := by
    rw [mul_comm, ← Complex.normSq_eq_conj_mul_self, hu]
    rfl
  have heq (a b : ℂ) :
      (a * ch.phase p) * conj (b * ch.phase p) = a * conj b := by
    rw [map_mul]
    linear_combination (a * conj b) * hc
  simp only [factor, base]
  rw [← heq, hx', hz']
  simp only [Rotation.directionSign, map_mul, Complex.conj_ofReal, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- The KY odd cross term vanishes, with the three native corrector-gradient factors. -/
theorem oddCross (P : Inputs.Frame G A) (inp : Inputs.Bounds P) (x y : Budgets.Triple) :
    (∫ p, wMinus G x y p * XY P x p ∂μ) = 0 := by
  have hX (i : Fin 3) : MemLp (EnergyFrame.X P i) 2 μ :=
    IntegralRegularity.gradient_memLp A (P.phi i) (P.smooth i)
  have hZ (i : Fin 3) : MemLp (Reference.gradient G (Inputs.Z P i)) 2 μ :=
    IntegralRegularity.gradient_memLp A (Inputs.Z P i) (Inputs.smooth_Z P i)
  have hI (i : Fin 3) : Integrable (factor P i) μ := (base_integrable (hX i) (hZ i)).neg
  have h := IntegralAlternatingWeight.integral_zero P inp (factor P) hI (fun g => by
    obtain ⟨ch, _, ha, hb, hx, hz⟩ := rotation_law P g
    exact ⟨ch, ha, hb, factor_pull P g ch ha hx hz⟩) x y x
  refine (integral_congr_ae (ae_of_all _ fun p => congrArg (wMinus G x y p * ·) ?_)).trans h
  simp only [XY, EnergyCubic.pairAt_one]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [EnergyFrame.Y, factor, base, map_neg, Complex.real_smul, map_mul, Complex.conj_ofReal,
    Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

end Bolza.KYBall.IntegralAlternatingCross
