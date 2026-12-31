/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.GradientForm
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section

namespace Bolza.KYBall.MassIntegral

open MeasureTheory
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

def size (f : X → ℝ) : ℝ := Real.sqrt (∫ p, f p ^ 2 ∂μ)

theorem size_sq (f : X → ℝ) : size (μ := μ) f ^ 2 = ∫ p, f p ^ 2 ∂μ :=
  Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

theorem abs_integral_mul_le {f g : X → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ p, f p * g p ∂μ| ≤ size (μ := μ) f * size (μ := μ) g := by
  have hfg : Integrable (fun p => ‖f p‖ * ‖g p‖) μ := hf.norm.integrable_mul hg.norm
  have hle : |∫ p, f p * g p ∂μ| ≤ ∫ p, ‖f p‖ * ‖g p‖ ∂μ := by
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le hfg (ae_of_all _ fun p => (norm_mul _ _).le)
  have hf' : MemLp f (ENNReal.ofReal (2 : ℝ)) μ := by simpa using hf
  have hg' : MemLp g (ENNReal.ofReal (2 : ℝ)) μ := by simpa using hg
  apply hle.trans
  simpa only [size, Real.rpow_two, ← Real.sqrt_eq_rpow, Real.norm_eq_abs, sq_abs] using
    integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hf' hg'

theorem integral_mul_sq_le {f g : X → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ p, f p * g p ∂μ) ^ 2 ≤ (∫ p, f p ^ 2 ∂μ) * (∫ p, g p ^ 2 ∂μ) := by
  have h := abs_integral_mul_le hf hg
  have h' := pow_le_pow_left₀ (abs_nonneg _) h 2
  rwa [sq_abs, mul_pow, size_sq, size_sq] at h'

private theorem integral_add_sq {f g : X → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ p, (f p + g p) ^ 2 ∂μ) = (∫ p, f p ^ 2 ∂μ) + (∫ p, g p ^ 2 ∂μ) +
      2 * (∫ p, f p * g p ∂μ) := by
  have hsq : Integrable (fun p => f p ^ 2 + g p ^ 2) μ :=
    hf.integrable_sq.add hg.integrable_sq
  have hprod : Integrable (fun p => 2 * (f p * g p)) μ :=
    (hf.integrable_mul hg).const_mul 2
  calc
    _ = ∫ p, (f p ^ 2 + g p ^ 2) + 2 * (f p * g p) ∂μ :=
      integral_congr_ae (ae_of_all _ fun p => by ring)
    _ = (∫ p, f p ^ 2 + g p ^ 2 ∂μ) + (∫ p, 2 * (f p * g p) ∂μ) :=
      integral_add hsq hprod
    _ = _ := by
      rw [integral_add hf.integrable_sq hg.integrable_sq, integral_const_mul]

theorem orthogonal_three {a b z : X → ℝ} (ha : MemLp a 2 μ) (hb : MemLp b 2 μ)
    (hz : MemLp z 2 μ) (hab : (∫ p, a p * b p ∂μ) = 0)
    (haz : (∫ p, a p * z p ∂μ) = 0) (hbz : (∫ p, b p * z p ∂μ) = 0) :
    (∫ p, (a p + b p + z p) ^ 2 ∂μ) =
      (∫ p, a p ^ 2 ∂μ) + (∫ p, b p ^ 2 ∂μ) + (∫ p, z p ^ 2 ∂μ) := by
  have haz' : Integrable (fun p => a p * z p) μ := ha.integrable_mul hz
  have hbz' : Integrable (fun p => b p * z p) μ := hb.integrable_mul hz
  have h : (∫ p, (a p + b p) * z p ∂μ) = 0 := calc
    _ = ∫ p, a p * z p + b p * z p ∂μ := integral_congr_ae
      (ae_of_all _ fun p => add_mul (a p) (b p) (z p))
    _ = _ := (integral_add haz' hbz').trans (by rw [haz, hbz, add_zero])
  have hab' : MemLp (fun p => a p + b p) 2 μ := ha.add hb
  calc
    _ = (∫ p, (a p + b p) ^ 2 ∂μ) + (∫ p, z p ^ 2 ∂μ) +
        2 * (∫ p, (a p + b p) * z p ∂μ) := integral_add_sq hab' hz
    _ = _ := by simp only [integral_add_sq ha hb, h, hab, mul_zero, add_zero]

theorem uncenter_square [IsFiniteMeasure μ] {F : X → ℝ} {area : ℝ}
    (hF : MemLp F 2 μ) (harea : 0 < area)
    (hvolume : (∫ _ : X, (1 : ℝ) ∂μ) = area) (hmean : (∫ p, F p ∂μ) = 3) :
    (∫ p, F p ^ 2 ∂μ) = (∫ p, (F p - 3 / area) ^ 2 ∂μ) + 9 / area := by
  have hc : MemLp (fun _ : X => (-(3 / area) : ℝ)) 2 μ := memLp_const _
  have hconst (k : ℝ) : (∫ _ : X, k ∂μ) = k * area := by
    rw [← hvolume, ← integral_const_mul]
    simp
  have hlinear : (∫ p, F p * (-(3 / area)) ∂μ) = 3 * (-(3 / area)) := by
    rw [integral_mul_const, hmean]
  have he := integral_add_sq hF hc
  simp only [← sub_eq_add_neg, hlinear] at he
  rw [hconst] at he
  rw [he]
  field_simp [harea.ne']
  <;> ring

theorem split_pairing {d a b z u : X → ℝ} (hd : MemLp d ∞ μ)
    (ha : Integrable a μ) (hb : Integrable b μ) (hz : Integrable z μ)
    (hu : Integrable u μ) (hmean : (∫ p, d p ∂μ) = 0) (C : ℝ) [IsFiniteMeasure μ] :
    -(∫ p, d p * (a p + b p + z p + u p + C) ∂μ) =
      -(∫ p, d p * (a p + b p) ∂μ) - (∫ p, d p * z p ∂μ) -
        (∫ p, d p * u p ∂μ) := by
  have hab : Integrable (fun p => d p * (a p + b p)) μ :=
    (ha.add hb).mul_of_top_right hd
  have hdz : Integrable (fun p => d p * z p) μ := hz.mul_of_top_right hd
  have hdu : Integrable (fun p => d p * u p) μ := hu.mul_of_top_right hd
  have hdC : Integrable (fun p => d p * C) μ := (integrable_const C).mul_of_top_right hd
  have habz : Integrable (fun p => d p * (a p + b p) + d p * z p) μ :=
    hab.add hdz
  have habzu : Integrable (fun p => d p * (a p + b p) + d p * z p + d p * u p) μ :=
    habz.add hdu
  rw [integral_congr_ae (ae_of_all _ fun p => show
    d p * (a p + b p + z p + u p + C) =
      ((d p * (a p + b p) + d p * z p) + d p * u p) + d p * C by ring)]
  rw [integral_add habzu hdC, integral_add habz hdu,
    integral_add hab hdz, integral_mul_const, hmean, zero_mul, add_zero]
  ring

end Bolza.KYBall.MassIntegral
