/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.EnergySymmetry
import Bolza.KYBall.EnergyCubic
import Bolza.KYBall.EnergyIntegrability

noncomputable section

namespace Bolza.KYBall.EnergyMemberCubic

open MeasureTheory GluedCurve WPNativeBolzaEvaluation EnergyIntegral EnergyIntegrability EnergySymmetry
open scoped BigOperators

variable {G : Geometry} {A : ThinPartAmbientL2.Cover G.group G.disjoint}
  {x y : Fin 3 → ℝ} {t : ℝ}

local notation "vol" => BolzaSpectralInput.nativeVolume G

private theorem weight_cap (P : Inputs.Frame G A) (hP : Inputs.Bounds P) {f : Space → ℝ}
    (hf : Integrable f vol) : Integrable (fun p => cap G t p * f p) vol := by
  have hm (i : Fin 3) : Measurable (Inputs.mu G i) := by
    rw [Inputs.mu_eq_nativeMu]
    exact T3NativeAnalyticInputsBoundEq.measurable G _ _
  have hS : AEStronglyMeasurable (Inputs.S G) vol := by
    unfold Inputs.S
    exact (Finset.measurable_sum _ fun i _ => (hm i).norm.pow_const 2).aestronglyMeasurable
  apply bounded_mul hf ((hS.aemeasurable.fun_mul aemeasurable_const).fun_div
    aemeasurable_const).aestronglyMeasurable (K := 2 * 0.378 ^ 2 * t ^ 2 / 2)
  filter_upwards [hP.beltrami] with p hp
  have hpos : 0 ≤ Inputs.S G p := Finset.sum_nonneg fun i _ => sq_nonneg _
  rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg hpos (sq_nonneg t)) (by norm_num))]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hp (sq_nonneg t)) (by norm_num)

private theorem weight_square (hS : S_B) (a b : Fin 3 → ℝ) {f : Space → ℝ}
    (hf : Integrable f vol) : Integrable (fun p => Surface.w G a b p * f p) vol :=
  bounded_mul hf ((T3NativeAnalyticInputsBoundEq.measurable G a b).norm.pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun p => by
      rw [Surface.w, Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (T3NativeAnalyticInputsBoundEq.pointwise_bound hS G a b p) 2)

private theorem weight_plus (hS : S_B) {f : Space → ℝ} (hf : Integrable f vol) :
    Integrable (fun p => wPlus G x y p * f p) vol := by
  have hsum : Integrable (fun p => Surface.w G x 0 p * f p +
      Surface.w G 0 y p * f p) vol := (weight_square hS x 0 hf).add (weight_square hS 0 y hf)
  simpa only [wPlus, Surface.w, add_mul] using hsum

private theorem weight_minus (hS : S_B) {f : Space → ℝ} (hf : Integrable f vol) :
    Integrable (fun p => wMinus G x y p * f p) vol := by
  have hsub : Integrable (fun p => Surface.w G x y p * f p - wPlus G x y p * f p) vol :=
    (weight_square hS x y hf).sub (weight_plus (x := x) (y := y) hS hf)
  simpa only [wMinus, sub_mul] using hsub

private theorem one_integrable (B : Space → ℂ → ℂ → ℝ) (a b : Fin 3 → Space → ℂ)
    (h : ∀ i, Integrable (fun p => B p (a i p) (b i p)) vol) :
    Integrable (fun p => pairAt 1 (B p) (fun i => a i p) (fun i => b i p)) vol := by
  simp only [EnergyCubic.pairAt_one]
  exact integrable_finsetSum _ fun i _ => h i

private theorem gradSquare_eq (P : Inputs.Frame G A) (p : Space) :
    pairAt 1 base (fun i => EnergyFrame.X P i p) (fun i => EnergyFrame.X P i p) =
      Inputs.gradSquare P p := by
  simp only [EnergyCubic.pairAt_one, base, EnergyFrame.X, Inputs.gradSquare, Inputs.gradPair]
  rfl

private theorem cap_average (P : Inputs.Frame G A) :
    (∫ p, cap G t p * Inputs.gradSquare P p ∂vol) = (3 / 4 : ℝ) * Inputs.D P * t ^ 2 := by
  unfold Inputs.D
  rw [show (fun p => cap G t p * Inputs.gradSquare P p) =
    (fun p => (t ^ 2 / 2) * (Inputs.S G p * Inputs.gradSquare P p)) by
      funext p; unfold cap; ring, integral_const_mul]
  ring

private theorem defect_average (P : Inputs.Frame G A) (hP : Inputs.Bounds P)
    (hS : S_B) (hCancel : Cancellation P x y t) (hg : Integrable (Inputs.gradSquare P) vol) :
    (∫ p, (cap G t p - wPlus G x y p) * Inputs.gradSquare P p ∂vol) =
      Inputs.D P * t ^ 2 / 4 := by
  have hwplus := weight_plus (x := x) (y := y) hS hg
  have hwm := weight_minus (x := x) (y := y) hS hg
  have hsplit : (∫ p, Surface.w G x y p * Inputs.gradSquare P p ∂vol) =
      (∫ p, wPlus G x y p * Inputs.gradSquare P p ∂vol) +
      (∫ p, wMinus G x y p * Inputs.gradSquare P p ∂vol) := by
    rw [← integral_add hwplus hwm]
    exact integral_congr_ae (ae_of_all _ fun p => by unfold wMinus; ring)
  simp only [sub_mul]
  rw [integral_sub (weight_cap P hP hg) hwplus, cap_average P]
  linarith only [hsplit, hCancel.squared, hCancel.oddSquared]

private theorem cross_zero (P : Inputs.Frame G A) (hS : S_B)
    (hCancel : Cancellation P x y t) (hXY : Integrable (XY P x) vol) :
    (∫ p, Surface.w G x y p * XY P x p ∂vol) = 0 := by
  rw [show (fun p => Surface.w G x y p * XY P x p) =
    (fun p => wPlus G x y p * XY P x p + wMinus G x y p * XY P x p) by
      funext p; unfold wMinus; ring,
    integral_add (weight_plus hS hXY) (weight_minus hS hXY),
    hCancel.evenCross, hCancel.oddCross, add_zero]

private theorem last_reduction (P : Inputs.Frame G A) (hS : S_B)
    (hDir : Direction G x y t) (hCan : Cancellation P x y t)
    (hx : Integrable (LX P (ν G x 0)) vol) (hy : Integrable (LX P (ν G 0 y)) vol) :
    (∫ p, Surface.w G x y p * LX P (ν G x y) p ∂vol) =
      ∫ p, wPlus G x y p * LX P (ν G 0 y) p ∂vol := by
  have hr : (∫ p, Surface.w G x y p * LX P (ν G x 0) p ∂vol) = 0 := by
    rw [show (fun p => Surface.w G x y p * LX P (ν G x 0) p) =
      (fun p => wPlus G x y p * LX P (ν G x 0) p +
        wMinus G x y p * LX P (ν G x 0) p) by funext p; unfold wMinus; ring,
      integral_add (weight_plus hS hx) (weight_minus hS hx), hCan.evenReal, hCan.oddReal, add_zero]
  have hi : (∫ p, Surface.w G x y p * LX P (ν G 0 y) p ∂vol) =
      ∫ p, wPlus G x y p * LX P (ν G 0 y) p ∂vol := by
    rw [show (fun p => Surface.w G x y p * LX P (ν G 0 y) p) =
      (fun p => wPlus G x y p * LX P (ν G 0 y) p +
        wMinus G x y p * LX P (ν G 0 y) p) by funext p; unfold wMinus; ring,
      integral_add (weight_plus hS hy) (weight_minus hS hy), hCan.oddImag, add_zero]
  rw [← hi, ← zero_add (∫ p, Surface.w G x y p * LX P (ν G 0 y) p ∂vol), ← hr,
    ← integral_add (weight_square hS x y hx) (weight_square hS x y hy)]
  apply integral_congr_ae
  exact ae_of_all _ fun p => by
    change Surface.w G x y p * LX P (ν G x y) p =
      Surface.w G x y p * LX P (ν G x 0) p + Surface.w G x y p * LX P (ν G 0 y) p
    unfold LX
    rw [hDir.split p]
    simp only [EnergyCubic.pairAt_one, lin, add_mul, Complex.add_re, mul_add,
      Fin.sum_univ_three]
    ring

private theorem lin_LX_integrable (P : Inputs.Frame G A) (hS : S_B)
    (hX : ∀ i, MemLp (EnergyFrame.X P i) 2 vol) (a b : Fin 3 → ℝ) :
    Integrable (LX P (ν G a b)) vol :=
  one_integrable _ _ _ fun i => lin_integrable
    (T3NativeAnalyticInputsBoundEq.measurable G a b).aestronglyMeasurable
    (ae_of_all vol (T3NativeAnalyticInputsBoundEq.pointwise_bound hS G a b)) (hX i) (hX i)

theorem cubic_bound (P : Inputs.Frame G A) (hP : Inputs.Bounds P) (hS : S_B)
    (hDir : Direction G x y t) (hc : Cancellation P x y t)
    (hX : ∀ i, MemLp (EnergyFrame.X P i) 2 vol)
    (hY : ∀ i, MemLp (EnergyFrame.Y P x i) 2 vol) :
    let Z := fun i p => EnergyFrame.Y P x i p + act (ν G x y p) (EnergyFrame.X P i p)
    2 * pairing vol 1 (fun p => lin (ν G x y p)) Z Z ≤
      0.35 * Budgets.euclideanNorm y * t ^ 2 := by
  let X := EnergyFrame.X P
  let Y := EnergyFrame.Y P x
  let Z := fun i p => Y i p + act (ν G x y p) (X i p)
  have hm := (T3NativeAnalyticInputsBoundEq.measurable G x y).aestronglyMeasurable (μ := vol)
  have hb := Statement.ae_le_k G hS x y
  have hZ (i : Fin 3) := corrected_memLp hm hb (hX i) (hY i)
  have hYY := one_integrable (fun p => lin (ν G x y p)) Y Y fun i =>
    lin_integrable hm hb (hY i) (hY i)
  have hXY : Integrable (XY P x) vol :=
    one_integrable (fun _ => base) X Y fun i => base_integrable (hX i) (hY i)
  have hgs : (fun p => pairAt 1 base (fun i => X i p) (fun i => X i p)) =
      Inputs.gradSquare P := funext (gradSquare_eq P)
  have hg : Integrable (Inputs.gradSquare P) vol := by
    rw [← hgs]
    exact one_integrable (fun _ => base) X X (fun i => base_integrable (hX i) (hX i))
  have hLX := lin_LX_integrable P hS hX x y
  have hInt : pairing vol 1 (fun p => lin (ν G x y p)) Z Z =
      ∫ p, wPlus G x y p * LX P (ν G 0 y) p ∂vol := by
    rw [pairing_integral vol _ _ Z Z (fun i j => lin_integrable hm hb (hZ i) (hZ j))]
    have expand (p : Space) :
        pairAt 1 (lin (ν G x y p)) (fun i => Z i p) (fun i => Z i p) =
          pairAt 1 (lin (ν G x y p)) (fun i => Y i p) (fun i => Y i p) +
            2 * (Surface.w G x y p * XY P x p) + Surface.w G x y p * LX P (ν G x y) p := by
      dsimp only [Z]
      simp only [XY, LX, Surface.w, EnergyCubic.pairAt_one, cubic_pair, X, Y, Fin.sum_univ_three]
      ring
    refine (integral_congr_ae (ae_of_all _ expand)).trans ?_
    have hYYXY : Integrable (fun p => pairAt 1 (lin (ν G x y p))
        (fun i => Y i p) (fun i => Y i p) + 2 * (Surface.w G x y p * XY P x p)) vol :=
      hYY.add ((weight_square hS x y hXY).const_mul 2)
    rw [integral_add hYYXY (weight_square hS x y hLX),
      integral_add hYY ((weight_square hS x y hXY).const_mul 2), integral_const_mul,
      hc.corrector, cross_zero P hS hc hXY, mul_zero]
    simp only [add_zero, zero_add]
    exact last_reduction P hS hDir hc (lin_LX_integrable P hS hX x 0)
      (lin_LX_integrable P hS hX 0 y)
  change 2 * pairing vol 1 (fun p => lin (ν G x y p)) Z Z ≤ _
  rw [hInt]
  have hy := lin_LX_integrable P hS hX 0 y
  have hDef : Integrable (fun p => (cap G t p - wPlus G x y p) * Inputs.gradSquare P p) vol := by
    simp only [sub_mul]
    exact (weight_cap (t := t) P hP hg).sub (weight_plus (x := x) (y := y) hS hg)
  refine EnergyCubic.remaining_term vol (ν G 0 y) (fun p i => X i p) (wPlus G x y)
    (cap G t) (Budgets.euclideanNorm y) (Inputs.D P) (t ^ 2) (Real.sqrt_nonneg _)
    (sq_nonneg _) hP.energy hDir.imag_bound hDir.cap_bound (weight_plus hS hy)
    (weight_cap P hP hy) ?_ hc.isotropic ?_
  · rwa [← hgs] at hDef
  · exact (integral_congr_ae (ae_of_all vol fun p =>
      congrArg ((cap G t p - wPlus G x y p) * ·) (gradSquare_eq P p))).trans
        (defect_average P hP hS hc hg)

end Bolza.KYBall.EnergyMemberCubic
