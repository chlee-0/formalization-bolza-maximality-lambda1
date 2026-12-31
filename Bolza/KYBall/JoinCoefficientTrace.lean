/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.NativeChangeInner

noncomputable section

namespace Bolza.KYBall.JoinCoefficientTrace

open MeasureTheory
open scoped BigOperators InnerProductSpace

private theorem norm_sq_transport {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (ch : FormPullback.Change μ) (f g : X → ℂ) (a : ℝ)
    (ha : a ^ 2 = 1) (h : ch.beltrami f = (a : ℂ) • g) :
    ∀ᵐ p ∂μ, ‖f (ch.map p)‖ ^ 2 = ‖g p‖ ^ 2 := by
  filter_upwards [NativeChangeInner.beltrami_inner ch f f] with p hp
  calc
    ‖f (ch.map p)‖ ^ 2 = ‖ch.beltrami f p‖ ^ 2 := by
      simpa only [real_inner_self_eq_norm_sq] using hp.symm
    _ = ‖g p‖ ^ 2 := by
      rw [h, Pi.smul_apply, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        ha, one_mul]

/-- The norm squares of a column transported by a signed permutation have the same sum. -/
theorem sum_norm_sq_transport {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (ch : FormPullback.Change μ) (f : Fin 3 → X → ℂ) (π : Fin 3 → Fin 3)
    (hπ : Function.Bijective π) (sign : Fin 3 → ℝ) (hs : ∀ i, sign i ^ 2 = 1)
    (hCoeff : ∀ i, ch.beltrami (f i) = (sign i : ℂ) • f (π i)) :
    ∀ᵐ p ∂μ, (∑ i, ‖f i (ch.map p)‖ ^ 2) = ∑ i, ‖f i p‖ ^ 2 := by
  have hcol (i : Fin 3) : ∀ᵐ p ∂μ, ‖f i (ch.map p)‖ ^ 2 = ‖f (π i) p‖ ^ 2 :=
    norm_sq_transport ch (f i) (f (π i)) (sign i) (hs i) (hCoeff i)
  have hcols : ∀ᵐ p ∂μ, ∀ i, ‖f i (ch.map p)‖ ^ 2 = ‖f (π i) p‖ ^ 2 :=
    ae_all_iff.mpr hcol
  filter_upwards [hcols] with p hp
  calc
    (∑ i, ‖f i (ch.map p)‖ ^ 2) = ∑ i, ‖f (π i) p‖ ^ 2 :=
      Finset.sum_congr rfl (fun i _ => hp i)
    _ = _ := Equiv.sum_comp (Equiv.ofBijective π hπ) (fun i => ‖f i p‖ ^ 2)

end Bolza.KYBall.JoinCoefficientTrace
