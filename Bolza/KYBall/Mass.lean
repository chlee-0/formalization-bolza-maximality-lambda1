/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.FirstEnclosureClose
import Bolza.KYBall.NativeMarkedTrialUpper
import Bolza.KYBall.MassCenter
import Bolza.KYBall.MassEstimate
import Bolza.KYBall.MassReadout

noncomputable section

namespace Bolza.KYBall.Mass

open GluedCurve MeasureTheory WPNativeBolzaEvaluation NativeRegionTwoFamily
open MassFields MassReadout
open MassIdentity (trialValue native_memLp native_integrable)
open Budgets (AreaResponse InnerMass c euclideanNorm massLeading phiSquare trialRefMass trialMass w0)
open scoped BigOperators ENNReal ContDiff Manifold
attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

variable {G : Geometry} {A : ThinPartAmbientL2.Cover G.group G.disjoint}

private theorem F_half (P : Inputs.Frame G A)
    (hcap : ∀ p, Inputs.F P p ≤ 3 / (2 * Real.pi)) (p : Space) :
    Inputs.F P p ≤ 1 / 2 := by
  refine (hcap p).trans ((div_le_iff₀ (by positivity)).2 ?_)
  linarith only [MassArithmetic.area_lower]

theorem f_estimate (P : Inputs.Frame G A) (inp : Inputs.Bounds P)
    (ha : Reference.ReferenceArea G) (gram : CorrectorGram P)
    (hcap : ∀ p, Inputs.F P p ≤ 3 / (2 * Real.pi)) (hsign : EvenSignOrthogonality P)
    (x e : Budgets.Triple) (he : euclideanNorm e ≤ 1) {t : ℝ}
    (hr : t ^ 2 ≤ 0.09) (hx : TraceQuadSlot.sq x ≤ t ^ 2) :
    Inputs.l2 G (f P x e) < 0.30 + 0.62 * euclideanNorm e := by
  letI := finite_native G
  have ha' : 0 < area := by unfold area; positivity
  have hδ : 0 ≤ euclideanNorm e := Real.sqrt_nonneg _
  have hF := native_memLp G 2 _ (continuous_F P)
  have hF0 : MemLp (F0 P) 2 (vol G) := native_memLp G 2 _ ((continuous_F P).sub continuous_const)
  have hU := native_memLp G 2 _ (continuous_phiU P e)
  have hd := native_memLp G 2 _ (continuous_diagMix P x)
  have h1 : (∫ p, F0 P p ^ 2 ∂vol G) < 0.167 ^ 2 :=
    (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 0.167)).mp inp.eigenNorm
  have hF2 : (∫ p, Inputs.F P p ^ 2 ∂vol G) < 0.75 := by
    calc
      _ = (∫ p, F0 P p ^ 2 ∂vol G) + 9 / (4 * Real.pi) :=
        MassIntegral.uncenter_square (area := 4 * Real.pi) hF ha' ha (integral_F P)
      _ < (0.167 : ℝ) ^ 2 + 9 / (4 * Real.pi) :=
        add_lt_add_of_lt_of_le h1 (le_refl _)
      _ < 0.75 := MassArithmetic.frame_square MassArithmetic.area_lower
  have h2 : (∫ p, phiU P e p ^ 2 ∂vol G) ≤ 0.75 * euclideanNorm e ^ 2 := by
    calc
      _ ≤ ∫ p, euclideanNorm e ^ 2 * Inputs.F P p ^ 2 ∂vol G :=
        integral_mono_ae hU.integrable_sq (hF.integrable_sq.const_mul _)
          (ae_of_all _ fun p => MassPointwise.quad_U_sq_le e (phi P p))
      _ ≤ _ := by
        rw [integral_const_mul, mul_comm (0.75 : ℝ)]
        exact mul_le_mul_of_nonneg_left hF2.le (sq_nonneg _)
  have hu := native_integrable G (fun p => TraceQuadSlot.sq (u P x p))
    (continuous_finsetSum Finset.univ fun i _ => (continuous_u P x i).pow 2)
  have hN := (inp.correctorMass 0).1
  have h3 : (∫ p, diagMix P x p ^ 2 ∂vol G) ≤ 2 * Inputs.NZ P 0 * t ^ 2 := by
    calc
      _ ≤ ∫ p, 2 * TraceQuadSlot.sq (u P x p) ∂vol G :=
        integral_mono_ae hd.integrable_sq (hu.const_mul _)
          (ae_of_all _ fun p => MassPointwise.diagonal_cross_sq_le (phi P p) (u P x p) (F_half P hcap p))
      _ ≤ _ := by
        rw [integral_const_mul, integral_u_sq P gram, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left hx (by linarith only [hN])
  have hc₁ : (∫ p, F0 P p * diagMix P x p ∂vol G) = 0 :=
    odd_integral A _ fun p => by rw [F0_even, diagMix_odd, mul_neg]
  have hc₂ : (∫ p, phiU P e p * diagMix P x p ∂vol G) = 0 :=
    odd_integral A _ fun p => by rw [phiU_even, diagMix_odd, mul_neg]
  apply (Real.sqrt_lt' (by linarith only [hδ] : 0 < 0.30 + 0.62 * euclideanNorm e)).2
  change (∫ p, (F0 P p + phiU P e p + diagMix P x p) ^ 2 ∂vol G) < _
  rw [MassIntegral.orthogonal_three hF0 hU hd (hsign e) hc₁ hc₂]
  exact MassArithmetic.f_square hδ he (sq_nonneg t) hr (inp.correctorMass 0).2.le
    (add_le_add (add_le_add h1.le h2) h3)

theorem cross_estimate (P : Inputs.Frame G A) (inp : Inputs.Bounds P)
    (gram : CorrectorGram P) (hcap : ∀ p, Inputs.F P p ≤ 3 / (2 * Real.pi))
    (x e : Budgets.Triple) {t : ℝ} (ht : 0 ≤ t) (hx : TraceQuadSlot.sq x ≤ t ^ 2) :
    Inputs.l2 G (offMix P x e) ≤ euclideanNorm e * Real.sqrt (2 * Inputs.NZ P 0) * t := by
  have hu := native_integrable G (fun p => TraceQuadSlot.sq (u P x p))
    (continuous_finsetSum Finset.univ fun i _ => (continuous_u P x i).pow 2)
  have hg := native_memLp G 2 _ (continuous_offMix P x e)
  have hn : 0 ≤ 2 * Inputs.NZ P 0 := by linarith only [(inp.correctorMass 0).1]
  have hp :
      (∫ p, offMix P x e p ^ 2 ∂vol G) ≤ 2 * euclideanNorm e ^ 2 * Inputs.NZ P 0 * t ^ 2 := by
    calc
      _ ≤ ∫ p, (2 * euclideanNorm e ^ 2) * TraceQuadSlot.sq (u P x p) ∂vol G :=
        integral_mono_ae hg.integrable_sq (hu.const_mul _)
          (ae_of_all _ fun p => MassPointwise.weighted_cross_sq_le e (phi P p) (u P x p) (F_half P hcap p))
      _ ≤ _ := by
        rw [integral_const_mul, integral_u_sq P gram, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left hx
          (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by linarith only [hn]))
  have hδ : 0 ≤ euclideanNorm e := Real.sqrt_nonneg _
  apply (Real.sqrt_le_iff).2
  refine ⟨by positivity, hp.trans_eq ?_⟩
  rw [mul_pow, mul_pow, Real.sq_sqrt hn]
  ring

variable {x y : Budgets.Triple} {hS : S_B} {hs : T3NativeAnalyticInputsBoundEq.bound x y < 1}
  {m : MemberCover G x y hS hs}

theorem cancel_f (P : Inputs.Frame G A) (ha : Reference.ReferenceArea G)
    {t : ℝ} (hnorm : HarmonicMass G x y t) (hAlt : AlternatingCancellation P x y)
    (hS : S_B) (hs : T3NativeAnalyticInputsBoundEq.bound x y < 1) (e : Budgets.Triple) :
    (∫ p, w0 G x y t p * f P x e p ∂vol G) =
      ∫ p, w0 G x y t p * phiSquare P e p ∂vol G := by
  letI := finite_native G
  have hw := w0_memLp G hS hs t
  have hp : MemLp (phiSquare P e) 2 (vol G) :=
    native_memLp G 2 _ (continuous_pair _ (fun i => (P.smooth i).continuous)
      (fun i => (P.smooth i).continuous))
  have hwp : Integrable (fun p => w0 G x y t p * phiSquare P e p) (vol G) :=
    hw.integrable_mul hp
  have hconst : MemLp (fun _ : Space => 3 / area) 2 (vol G) := memLp_const _
  have hc : Integrable (fun p => w0 G x y t p * (3 / area)) (vol G) :=
    hw.integrable_mul (q := 2) hconst
  have hd : Integrable (fun p => w0 G x y t p * diagMix P x p) (vol G) :=
    hw.integrable_mul (native_memLp G 2 _ (continuous_diagMix P x))
  have hcentered : Integrable
      (fun p => w0 G x y t p * phiSquare P e p - w0 G x y t p * (3 / area)) (vol G) :=
    hwp.sub hc
  have heq (p : Space) : f P x e p = phiSquare P e p - 3 / area + diagMix P x p := by
    unfold phiSquare f F0 phiU
    rw [MassPointwise.square_decomp]
    change Inputs.F P p - 3 / area + Budgets.quad (Budgets.U e) (phi P p) + diagMix P x p =
      Inputs.F P p + Budgets.quad (Budgets.U e) (phi P p) - 3 / area + diagMix P x p
    ring
  calc
    _ = ∫ p, (w0 G x y t p * phiSquare P e p - w0 G x y t p * (3 / area)) +
        w0 G x y t p * diagMix P x p ∂vol G :=
      integral_congr_ae (ae_of_all _ fun p => by rw [heq, mul_add, mul_sub])
    _ = _ := by
      rw [integral_add hcentered hd, integral_sub hwp hc, integral_mul_const,
        w0_zero ha hnorm hS hs, w0_diagMix_zero P hS hs t hAlt, zero_mul, sub_zero, add_zero]

private theorem loss_split (forms : Surface.Forms A m) (P : Inputs.Frame G A)
    (e : Budgets.Triple) (ha : Surface.MemberArea m) (ha0 : Reference.ReferenceArea G) :
    trialRefMass P x e - trialMass forms P e =
      -(∫ p, Surface.d m p * f P x e p ∂vol G) -
      (∫ p, Surface.d m p * offMix P x e p ∂vol G) -
      (∫ p, Surface.d m p * uq P x e p ∂vol G) +
      Budgets.quad (Budgets.W e) (fun i => ∫ p, Surface.d m p * trialValue P x i p ∂vol G) / area := by
  rw [MassIdentity.trial_mass_loss forms P e ha]
  letI := finite_native G
  apply congrArg (· + Budgets.quad (Budgets.W e)
    (fun i => ∫ p, Surface.d m p * trialValue P x i p ∂vol G) / area)
  have heq (p : Space) : Budgets.quad (Budgets.W e) (fun i => trialValue P x i p) =
      F0 P p + (phiU P e p + diagMix P x p) + offMix P x e p + uq P x e p + 3 / area := by
    have hv : (fun i => trialValue P x i p) = phi P p + u P x p := by
      ext i
      simp [trialValue, phi, u, sub_eq_add_neg]
    rw [hv, MassPointwise.square_add, MassPointwise.square_decomp e (phi P p)]
    unfold F0 phiU diagMix offMix uq
    change Inputs.F P p + _ + _ + _ + _ = _
    ring
  simp only [heq]
  have hn := MassIntegral.split_pairing
    (native_memLp G ∞ (Surface.d m) (MassIdentity.d_continuous m))
    (native_integrable G (F0 P) ((continuous_F P).sub continuous_const))
    (native_integrable G (fun p => phiU P e p + diagMix P x p)
      ((continuous_phiU P e).add (continuous_diagMix P x)))
    (native_integrable G _ (continuous_offMix P x e))
    (native_integrable G _ (continuous_uq P x e))
    (MassIdentity.integral_d_zero m ha ha0) (3 / area)
  simpa only [f, add_assoc] using hn

/-- KY's centred mass lemma, with the standing ball and surface hypotheses exposed. -/
theorem innerMass_of_areaResponse_of_upstream (forms : Surface.Forms A m) (P : Inputs.Frame G A)
    (inp : Inputs.Bounds P) {t : ℝ} (ht : 0 < t) (htR : t ≤ 0.30)
    (hx : TraceQuadSlot.sq x + TraceQuadSlot.sq y = t ^ 2)
    (hk : Statement.k G x y ≤ 0.535 * t)
    (ha0 : Reference.ReferenceArea G) (ha : Surface.MemberArea m)
    (hcap : ∀ p, Inputs.F P p ≤ 3 / (2 * Real.pi))
    (hgram : CorrectorGram P) (hsign : EvenSignOrthogonality P)
    (hnorm : HarmonicMass G x y t) (hAlt : AlternatingCancellation P x y)
    (hwcap : EvenDensityCap G x y t) :
    AreaResponse m A t → InnerMass forms P t := by
  intro resp e he
  let d := Surface.d m
  let lam := BolzaSpectralInput.lambdaB G A
  let δ := euclideanNorm e
  let r := t ^ 2
  let c₀ := c G x y
  let N := Inputs.NZ P 0
  have hn : 0 < N := (show 0 < (0.336 : ℝ) by norm_num).trans (inp.correctorMass 0).1
  have hN := (inp.correctorMass 0).2.le
  have hδ : 0 ≤ δ := Real.sqrt_nonneg _
  have hlam : 0 ≤ lam := (FirstEnclosureClose.first_pos G A).le
  have hUpper : lam ≤ 3838887282 / 1000000000 :=
    (NativeMarkedTrialUpper.first_upper G A).trans (by norm_num)
  have hc : 0.974 ≤ c₀ := MassArithmetic.c_lower ENNReal.toReal_nonneg hk htR
  have hc0 : 0 ≤ c₀ := (show 0 ≤ (0.974 : ℝ) by norm_num).trans hc
  have hc1 : c₀ ≤ 1 := sub_le_self _ (sq_nonneg _)
  have hr : r ≤ 0.09 := (pow_le_pow_left₀ ht.le htR 2).trans_eq (by norm_num)
  have hx' : TraceQuadSlot.sq x ≤ r :=
    (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => sq_nonneg (y i))).trans_eq hx
  have hd : MemLp d 2 (vol G) :=
    native_memLp G 2 _ (MassIdentity.d_continuous m)
  have hfin : MemLp (f P x e) 2 (vol G) :=
    native_memLp G 2 _ ((((continuous_F P).sub continuous_const).add
      (continuous_phiU P e)).add (continuous_diagMix P x))
  have hresp := MassEstimate.response_pairing hd (w0_memLp G hS hs t) hfin
    resp.2.2 resp.2.1.le (f_estimate P inp ha0 hgram hcap hsign x e he hr hx').le
    (cancel_f P ha0 hnorm hAlt hS hs e)
  have hcross := MassEstimate.cross_pairing hd (native_memLp G 2 _ (continuous_offMix P x e))
    hc0 hlam
    (resp.1.trans resp.2.1.le) (cross_estimate P inp hgram hcap x e ht.le hx')
  have hlin₀ := mul_le_mul_of_nonneg_right
    (MassArithmetic.linear_coefficient hlam hUpper hδ hN ht.le htR).le (sq_nonneg t)
  have hlin : 0.85 * 0.315 * (0.30 + 0.62 * δ) * r +
      lam * (0.315 * r) * (δ * Real.sqrt (2 * N) * t) ≤ (0.081 + 0.47 * δ) * r := by
    convert hlin₀ using 1 <;> dsimp [r] <;> ring
  have hW : (Budgets.W e).PosSemidef := by
    apply WeightBounds.W_posSemidef e
    rw [← Real.sqrt_sq (show 0 ≤ Weights.length e from norm_nonneg _), Weights.length_sq]
    exact he
  have hV := MassArithmetic.ref_mass_bound hN (MassPointwise.h_nonneg x e he)
    (MassPointwise.h_le x e hx' he) hr
  have hq : Budgets.quad (Budgets.W e) (fun i => ∫ p, d p * trialValue P x i p ∂vol G) ≤
      MassIntegral.size (μ := vol G) d ^ 2 * 3.05 := by
    calc
      _ ≤ (∫ p, d p ^ 2 ∂vol G) *
          (∫ p, Budgets.quad (Budgets.W e) (fun i => trialValue P x i p) ∂vol G) :=
        MassCenter.weighted_cauchy hW (fun p i => trialValue P x i p)
          (fun i => native_memLp G 2 _ (MassIdentity.trialValue_continuous P x i)) d hd
      _ = MassIntegral.size (μ := vol G) d ^ 2 * (3 + N * Budgets.h x e) := by
        rw [← MassIdentity.trial_refMass P x e, weighted_ref_mass P hgram x e,
          MassIntegral.size_sq]
      _ ≤ _ := mul_le_mul_of_nonneg_left hV (sq_nonneg _)
  have hquart := MassEstimate.quartic_budget hc hc1 hlam hUpper MassArithmetic.area_lower hn.le
    hN (sq_nonneg t) (MassPointwise.h_le x e hx' he)
    (density_corrector forms P inp hgram e he hwcap) (Real.sqrt_nonneg _)
    (resp.1.trans resp.2.1.le) hq
  rw [loss_split forms P e ha ha0]
  change c₀ * lam * _ ≤ massLeading P x y e t + (0.081 + 0.38 * r + 0.47 * δ) * r
  change -(c₀ * lam) * _ ≤ massLeading P x y e t + _ at hresp
  change -(c₀ * lam) * _ ≤ lam * (0.315 * r) * (δ * Real.sqrt (2 * N) * t) at hcross
  calc
    _ ≤ massLeading P x y e t + (0.081 + 0.47 * δ) * r + 0.38 * r ^ 2 :=
      MassEstimate.combine_budget hresp hcross hlin hquart
    _ = _ := by ring

end Bolza.KYBall.Mass

#print axioms Bolza.KYBall.Mass.innerMass_of_areaResponse_of_upstream
