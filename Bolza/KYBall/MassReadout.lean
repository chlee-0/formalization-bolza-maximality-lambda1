/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.MassFields

noncomputable section

namespace Bolza.KYBall.MassReadout

open GluedCurve MeasureTheory WPNativeBolzaEvaluation NativeRegionTwoFamily
open Budgets (phiSquare trialRefMass w0)
open MassFields
open MassIdentity (trialValue native_memLp integral_quad_mul integral_phi_mul)
open scoped BigOperators ENNReal ContDiff Manifold
attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

variable {G : Geometry} {A : ThinPartAmbientL2.Cover G.group G.disjoint}

theorem integral_F (P : Inputs.Frame G A) : (∫ p, Inputs.F P p ∂vol G) = 3 := by
  unfold Inputs.F
  rw [integral_finsetSum _ (fun i _ => (native_memLp G 2 _ (P.smooth i).continuous).integrable_sq)]
  simp only [pow_two, integral_phi_mul, if_pos rfl]
  simp [Fin.sum_univ_three]

theorem integral_u_pair (P : Inputs.Frame G A) (gram : CorrectorGram P)
    (x : Budgets.Triple) (i j : Fin 3) :
    (∫ p, u P x p i * u P x p j ∂vol G) = x i * x j *
      (if i = j then Inputs.NZ P 0 else -(Inputs.NZ P 0) / 2) := by
  calc
    _ = ∫ p, (x i * x j) * (Inputs.Z P i p * Inputs.Z P j p) ∂vol G :=
      integral_congr_ae (ae_of_all _ fun p => by simp only [u]; ring)
    _ = _ := by rw [integral_const_mul, gram]

theorem integral_u_sq (P : Inputs.Frame G A) (gram : CorrectorGram P) (x : Budgets.Triple) :
    (∫ p, TraceQuadSlot.sq (u P x p) ∂vol G) = Inputs.NZ P 0 * TraceQuadSlot.sq x := by
  unfold TraceQuadSlot.sq
  rw [integral_finsetSum _ (fun i _ => (native_memLp G 2 _ (continuous_u P x i)).integrable_sq)]
  simp only [pow_two, integral_u_pair P gram, if_pos rfl, if_true, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem integral_uq (P : Inputs.Frame G A) (gram : CorrectorGram P) (x e : Budgets.Triple) :
    (∫ p, uq P x e p ∂vol G) = Inputs.NZ P 0 * Budgets.h x e := by
  have h := integral_quad_mul G (Budgets.W e) (fun i p => u P x p i)
    (fun _ => 1) (continuous_u P x) continuous_const
  simp only [one_mul] at h
  change (∫ p, Budgets.quad (Budgets.W e) (fun i => u P x p i) ∂vol G) = _
  rw [h]
  simp only [integral_u_pair P gram]
  norm_num [Budgets.W, Budgets.h, Budgets.quad, Budgets.U, Budgets.O, TraceQuadSlot.sq,
    Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_three] <;> ring

theorem integral_phiSquare (P : Inputs.Frame G A) (e : Budgets.Triple) :
    (∫ p, phiSquare P e p ∂vol G) = 3 := by
  have h := integral_quad_mul G (Budgets.W e) P.phi (fun _ => 1)
    (fun i => (P.smooth i).continuous) continuous_const
  simp only [one_mul] at h
  change (∫ p, Budgets.quad (Budgets.W e) (fun i => P.phi i p) ∂vol G) = _
  rw [h]
  norm_num [integral_phi_mul, Budgets.W, Budgets.U, Budgets.O, Matrix.one_apply,
    Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_three]

theorem weighted_ref_mass (P : Inputs.Frame G A) (gram : CorrectorGram P) (x e : Budgets.Triple) :
    trialRefMass P x e = 3 + Inputs.NZ P 0 * Budgets.h x e := by
  have hi : Integrable (phiSquare P e) (vol G) :=
    MassIdentity.native_integrable G _ (continuous_pair _ (fun i => (P.smooth i).continuous)
      (fun i => (P.smooth i).continuous))
  have hb := MassIdentity.native_integrable G _ (continuous_diagMix P x)
  have hd := MassIdentity.native_integrable G _ (continuous_offMix P x e)
  have he := MassIdentity.native_integrable G _ (continuous_uq P x e)
  have hib : Integrable (fun p => phiSquare P e p + diagMix P x p) (vol G) := hi.add hb
  have hibd : Integrable (fun p => phiSquare P e p + diagMix P x p + offMix P x e p) (vol G) :=
    hib.add hd
  rw [MassIdentity.trial_refMass]
  have h (p : Space) : (fun i => trialValue P x i p) = phi P p + u P x p := by
    ext i
    simp [trialValue, phi, u, sub_eq_add_neg]
  calc
    _ = ∫ p, phiSquare P e p + diagMix P x p + offMix P x e p + uq P x e p ∂vol G :=
      integral_congr_ae (ae_of_all _ fun p => by rw [h, MassPointwise.square_add] <;> rfl)
    _ = _ := by
      rw [integral_add hibd he, integral_add hib hd,
        integral_add hi hb, integral_phiSquare, integral_uq P gram,
        odd_integral A _ (diagMix_odd P x), odd_integral A _ (offMix_odd P x e)]
      simp

variable {x y : Budgets.Triple} {hS : S_B} {hs : T3NativeAnalyticInputsBoundEq.bound x y < 1}

theorem w_memLp (G : Geometry) (hS : S_B) (hs : T3NativeAnalyticInputsBoundEq.bound x y < 1) :
    MemLp (Surface.w G x y) 2 (vol G) := by
  letI nativeFinite : IsFiniteMeasure (vol G) := finite_native G
  obtain ⟨_, _, hb, hm, _⟩ := T3NativeAnalyticEnergyProofAlias.inputs hS G x y hs
  apply MemLp.of_bound (μ := vol G)
    (hm.aemeasurable.norm.pow_const (2 : ℕ)).aestronglyMeasurable 1
  exact ae_of_all _ fun p => by
    change ‖(‖T3NativeFullEnergy.nativeMu G x y p‖ ^ 2 : ℝ)‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact (pow_le_pow_left₀ (norm_nonneg _) (hb p).le 2).trans_eq (by norm_num)

theorem w0_memLp (G : Geometry) (hS : S_B) (hs : T3NativeAnalyticInputsBoundEq.bound x y < 1)
    (t : ℝ) : MemLp (w0 G x y t) 2 (vol G) := by
  letI nativeFinite : IsFiniteMeasure (vol G) := finite_native G
  exact (w_memLp G hS hs).sub (memLp_const _)

theorem w0_zero (ha : Reference.ReferenceArea G) {t : ℝ}
    (hm : HarmonicMass G x y t) (hS : S_B) (hs : T3NativeAnalyticInputsBoundEq.bound x y < 1) :
    (∫ p, w0 G x y t p ∂vol G) = 0 := by
  letI nativeFinite : IsFiniteMeasure (vol G) := finite_native G
  have hc : (∫ _ : Space, t ^ 2 / area ∂vol G) = t ^ 2 := by
    calc
      _ = ∫ _ : Space, (t ^ 2 / area) * 1 ∂vol G := by simp
      _ = _ := by
        rw [integral_const_mul, ha]
        exact div_mul_cancel₀ _ (by unfold area; positivity)
  have hw : Integrable (Surface.w G x y) (vol G) :=
    (w_memLp G hS hs).integrable (by norm_num)
  change (∫ p, Surface.w G x y p - t ^ 2 / area ∂vol G) = 0
  change (∫ p, Surface.w G x y p ∂vol G) = t ^ 2 at hm
  rw [integral_sub hw (integrable_const (t ^ 2 / area)), hm, hc, sub_self]

theorem w0_diagMix_zero (P : Inputs.Frame G A) (hS : S_B)
    (hs : T3NativeAnalyticInputsBoundEq.bound x y < 1)
    (t : ℝ) (hc : AlternatingCancellation P x y) :
    (∫ p, w0 G x y t p * diagMix P x p ∂vol G) = 0 := by
  have hw := w_memLp G hS hs
  have hg := native_memLp G 2 _ (continuous_diagMix P x)
  have hShift := shift_pair (w := Surface.w G x y) (g := diagMix P x) A (-1) fun p => by
    rw [diagMix_odd] <;> ring
  have hmul : Integrable (fun p => Surface.w G x y p * diagMix P x p) (vol G) :=
    hw.integrable_mul hg
  have hshiftMul : Integrable
      (fun p => Surface.w G x y (Antipodal.antipodal p) * diagMix P x p) (vol G) :=
    (hw.comp_measurePreserving (MassIdentity.antipodal_preserving G A)).integrable_mul hg
  have hW : (∫ p, Surface.w G x y p * diagMix P x p ∂vol G) = 0 := by
    have heq (p : Space) : wMinus G x y p * diagMix P x p =
        (Surface.w G x y p * diagMix P x p -
          Surface.w G x y (Antipodal.antipodal p) * diagMix P x p) / 2 := by
      unfold wMinus
      ring
    change (∫ p, wMinus G x y p * diagMix P x p ∂vol G) = 0 at hc
    rw [integral_congr_ae (ae_of_all _ heq), integral_div, integral_sub hmul hshiftMul, hShift] at hc
    linarith only [hc]
  have hconst : Integrable (fun p => (t ^ 2 / area) * diagMix P x p) (vol G) :=
    MassIdentity.native_integrable G _ (continuous_const.mul (continuous_diagMix P x))
  calc
    _ = ∫ p, Surface.w G x y p * diagMix P x p -
        (t ^ 2 / area) * diagMix P x p ∂vol G :=
      integral_congr_ae (ae_of_all _ fun p =>
        sub_mul (Surface.w G x y p) (t ^ 2 / area) (diagMix P x p))
    _ = _ := by
      rw [integral_sub hmul hconst, integral_const_mul, odd_integral A _ (diagMix_odd P x),
        hW, mul_zero, sub_zero]

theorem density_corrector {m : MemberCover G x y hS hs} (forms : Surface.Forms A m)
    (P : Inputs.Frame G A) (inp : Inputs.Bounds P) (gram : CorrectorGram P)
    (e : Budgets.Triple) (he : Budgets.euclideanNorm e ≤ 1) {t : ℝ}
    (hcap : EvenDensityCap G x y t) :
    -(∫ p, Surface.d m p * uq P x e p ∂vol G) ≤
      0.378 ^ 2 * t ^ 2 * Inputs.NZ P 0 * Budgets.h x e := by
  have hw := w_memLp G hS hs
  have hg := native_memLp G 2 _ (continuous_uq P x e)
  have hd := native_memLp G 2 _ (MassIdentity.d_continuous m)
  have hp (p : Space) : 0 ≤ uq P x e p := MassPointwise.quad_W_nonneg e _ he
  have hfirst : -(∫ p, Surface.d m p * uq P x e p ∂vol G) ≤
      ∫ p, Surface.w G x y p * uq P x e p ∂vol G := by
    rw [← integral_neg]
    apply integral_mono_ae (hd.integrable_mul hg).neg (hw.integrable_mul hg)
    filter_upwards [forms.lower] with p h
    change -(Surface.d m p * uq P x e p) ≤ Surface.w G x y p * uq P x e p
    rw [← neg_mul]
    exact mul_le_mul_of_nonneg_right (by dsimp [Surface.d]; linarith only [h]) (hp p)
  have hShift := shift_pair (w := Surface.w G x y) (g := uq P x e) A 1 fun p => by
    rw [one_mul, uq_even]
  have hi (p : Space) : wPlus G x y p * uq P x e p =
      (Surface.w G x y p * uq P x e p +
        Surface.w G x y (Antipodal.antipodal p) * uq P x e p) / 2 := by
    unfold wPlus
    ring
  have hwi : Integrable (fun p => Surface.w G x y p * uq P x e p) (vol G) :=
    hw.integrable_mul hg
  have hsi : Integrable
      (fun p => Surface.w G x y (Antipodal.antipodal p) * uq P x e p) (vol G) :=
    (hw.comp_measurePreserving (MassIdentity.antipodal_preserving G A)).integrable_mul hg
  have hmean : (∫ p, wPlus G x y p * uq P x e p ∂vol G) =
      ∫ p, Surface.w G x y p * uq P x e p ∂vol G := by
    rw [integral_congr_ae (ae_of_all _ hi), integral_div, integral_add hwi hsi, hShift]
    ring
  have hscaled : Integrable (fun p => (0.378 ^ 2 * t ^ 2) * uq P x e p) (vol G) :=
    MassIdentity.native_integrable G _ (continuous_const.mul (continuous_uq P x e))
  have hlast : (∫ p, wPlus G x y p * uq P x e p ∂vol G) ≤
      ∫ p, (0.378 ^ 2 * t ^ 2) * uq P x e p ∂vol G := by
    apply integral_mono_ae (((hwi.add hsi).div_const 2).congr (ae_of_all _ fun p => (hi p).symm))
      hscaled
    filter_upwards [hcap, inp.beltrami] with p h₁ h₂
    apply mul_le_mul_of_nonneg_right _ (hp p)
    exact h₁.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ (sq_nonneg t))
      (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring))
  rw [← hmean] at hfirst
  -- The right side of the first inequality is the even part.
  exact hfirst.trans (by
    rw [integral_const_mul, integral_uq P gram] at hlast
    simpa only [mul_assoc] using hlast)

end Bolza.KYBall.MassReadout
