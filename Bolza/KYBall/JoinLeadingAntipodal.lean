/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.JoinLeading
import Bolza.NativeMixedCancellation
import Bolza.NativeChangeInner

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.JoinLeadingAntipodal

open GluedCurve MeasureTheory WPNativeBolzaEvaluation Bundle
open scoped Manifold InnerProductSpace

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

variable {G : Geometry} {A : ThinPartAmbientL2.Cover G.group G.disjoint}

local notation "μ" => BolzaSpectralInput.nativeVolume G
local notation "H" => Reference.H1 G A
local notation "val" => Reference.value G A
local notation "ϕ" => fun (P : Inputs.Frame G A) i =>
  Reference.lift G A (P.phi i) (P.smooth i)
local notation "dϕ" => fun (P : Inputs.Frame G A) i => Reference.gradient G (P.phi i)

private theorem gradPair_inner (P : Inputs.Frame G A) (i j : Fin 3) (p : Space) :
    Inputs.gradPair G (P.phi i) (P.phi j) p = 4 * inner ℝ (dϕ P i p) (dϕ P j p) := by
  simp only [Inputs.gradPair, Complex.inner, Complex.star_def, Complex.mul_re,
    Complex.conj_re, Complex.conj_im]
  ring

/-- The antipodal pullback exchanges the two mixed direction signs in KY
and preserves the pairing of the two odd frame entries. -/
theorem integral_eq (P : Inputs.Frame G A) (x y : Budgets.Triple) (i j : Fin 3) :
    (∫ p, Surface.w G (-x) y p * JoinLeading.columnPair P i j p ∂μ) =
      ∫ p, Surface.w G x y p * JoinLeading.columnPair P i j p ∂μ := by
  obtain ⟨R, ch, _, _, _, hMap, _, hCov, hReal, hImag, _, _, hOdd, _⟩ :=
    AntipodalFrame.antipodal_frame G A
  obtain ⟨_, _, _, D, _, hD⟩ := T3NativeH1Coefficient.quotient_admission G A
  have hLift (k : Fin 3) : R (ϕ P k) = -(ϕ P k) := by
    apply hOdd
    have hk := T3AxialBaseline.liftSmooth_ae G A (P.phi k) (P.smooth k)
    filter_upwards [ch.preserving.quasiMeasurePreserving.ae_eq_comp hk, hk] with p hp hq
    change val (ϕ P k) (ch.map p) = P.phi k (ch.map p) at hp
    change val (ϕ P k) p = P.phi k p at hq
    rw [hMap p] at hp
    change val (ϕ P k) (Antipodal.antipodal p) = -(val (ϕ P k) p)
    rw [hp, hq, P.odd]
  have hDphi (k : Fin 3) : D (ϕ P k) =ᵐ[μ] dϕ P k :=
    (hD (ϕ P k)).trans (T3NativeH1Coefficient.smooth_raw_ae G A (P.phi k) (P.smooth k))
  have hCovOdd (k : Fin 3) : ch.covector (D (ϕ P k)) =ᵐ[μ] -(D (ϕ P k)) := by
    have hk := hCov D hD (ϕ P k)
    rw [hLift k, map_neg] at hk
    exact hk.symm
  have hColumn : ∀ᵐ p ∂μ,
      JoinLeading.columnPair P i j (ch.map p) = JoinLeading.columnPair P i j p := by
    filter_upwards [NativeChangeInner.covector_inner ch (D (ϕ P i)) (D (ϕ P j)),
      hCovOdd i, hCovOdd j, hDphi i, hDphi j,
      ch.preserving.quasiMeasurePreserving.ae_eq_comp (hDphi i),
      ch.preserving.quasiMeasurePreserving.ae_eq_comp (hDphi j)] with p hInner hi hj hdi hdj hci hcj
    change ch.covector (D (ϕ P i)) p = -(D (ϕ P i) p) at hi
    change ch.covector (D (ϕ P j)) p = -(D (ϕ P j) p) at hj
    change D (ϕ P i) (ch.map p) = dϕ P i (ch.map p) at hci
    change D (ϕ P j) (ch.map p) = dϕ P j (ch.map p) at hcj
    unfold JoinLeading.columnPair
    rw [gradPair_inner, gradPair_inner, ← hci, ← hcj, ← hInner, hi, hj, hdi, hdj]
    rw [hMap p, P.odd, P.odd]
    simp only [inner_neg_left, inner_neg_right, neg_neg, neg_mul_neg]
  have hWeight : ∀ᵐ p ∂μ, Surface.w G x y (ch.map p) = Surface.w G (-x) y p :=
    NativeMixedCancellation.nativeMu_norm_swap G ch hReal hImag x y
  calc
    _ = ∫ p, (Surface.w G x y (ch.map p) * JoinLeading.columnPair P i j (ch.map p)) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hWeight, hColumn] with p hp hq
      change Surface.w G (-x) y p * JoinLeading.columnPair P i j p =
        Surface.w G x y (ch.map p) * JoinLeading.columnPair P i j (ch.map p)
      rw [hp, hq]
    _ = _ := ch.preserving.integral_comp' (fun p =>
      Surface.w G x y p * JoinLeading.columnPair P i j p)

end Bolza.KYBall.JoinLeadingAntipodal
