/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.ConformalBounds
import Bolza.KYBall.AreaResponseL2

noncomputable section

namespace Bolza.KYBall.AreaResponseMemberData

open GluedCurve MeasureTheory WPNativeBolzaEvaluation NativeRegionTwoFamily
open scoped ENNReal BigOperators

variable {G : Geometry} {A : ThinPartAmbientL2.Cover G.group G.disjoint}
variable {x y : Fin 3 → ℝ} {hS : S_B} {hs : T3NativeAnalyticInputsBoundEq.bound x y < 1}

theorem volume_eq_atlas (G : Geometry) :
    BolzaSpectralInput.nativeVolume G = LocalMaximalityCurveModelVolume.realAtlasVolume G.metric :=
  LocalMaximalityCurveDensityTransport.sourceVolume_eq_native G.metric G.group G.disjoint
    G.projection G.quotient G.projection_eq G.localDiffeo G.pullback

theorem volume_finite (G : Geometry) : IsFiniteMeasure (BolzaSpectralInput.nativeVolume G) := by
  rw [volume_eq_atlas G]
  exact T3NativeWPMeasure.finite_native_volume G

theorem w_integral (G : Geometry) (x y : Fin 3 → ℝ) :
    (∫ p, Surface.w G x y p ∂BolzaSpectralInput.nativeVolume G) =
      ∑ i : Fin 3, (x i ^ 2 + y i ^ 2) := by
  rw [volume_eq_atlas G]
  have h := T3NativeWPUnits.normalized_wpNormSq G x y
  rw [T3QuadraticDictionary.wpNormSq] at h
  exact h

theorem w_memLp (G : Geometry) (hS : S_B) (x y : Fin 3 → ℝ)
    (hs : T3NativeAnalyticInputsBoundEq.bound x y < 1) :
    MemLp (Surface.w G x y) 2 (BolzaSpectralInput.nativeVolume G) := by
  letI : IsFiniteMeasure (BolzaSpectralInput.nativeVolume G) := volume_finite G
  obtain ⟨_, _, hsmall, hmeas, _⟩ := T3NativeAnalyticEnergyProofAlias.inputs hS G x y hs
  have hw : AEStronglyMeasurable (Surface.w G x y) (BolzaSpectralInput.nativeVolume G) :=
    hmeas.norm.pow 2
  refine MemLp.of_bound (μ := BolzaSpectralInput.nativeVolume G) hw 1 ?_
  filter_upwards with p
  rw [Surface.w, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) (hsmall p).le 2

/-- The reciprocal conformal weight from KY. -/
def weight (m : MemberCover G x y hS hs) (p : Space) : ℝ :=
  Real.exp (-(2 * m.phi p))

theorem weight_bounds (A : ThinPartAmbientL2.Cover G.group G.disjoint)
    (m : MemberCover G x y hS hs) (p : Space) :
    1 - Statement.k G x y ^ 2 ≤ weight m p ∧ weight m p ≤ 1 := by
  obtain ⟨hlo, hhi, _, _⟩ := ConformalBounds.conformal_bounds G A m p
  have hk : 0 ≤ Statement.k G x y := ENNReal.toReal_nonneg
  have hk1 : Statement.k G x y < 1 := (Statement.k_le_bound G hS x y).trans_lt hs
  have hc : 0 < 1 - Statement.k G x y ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr hk1) (show 0 < 1 + Statement.k G x y by linarith)]
  rw [weight, Real.exp_neg]
  constructor
  · simpa only [inv_inv] using (inv_le_inv₀ (inv_pos.mpr hc) (Real.exp_pos _)).mpr hhi
  · simpa only [inv_one] using (inv_le_inv₀ (Real.exp_pos _) zero_lt_one).mpr hlo

theorem weight_meas {m : MemberCover G x y hS hs} (forms : Surface.Forms A m) :
    AEStronglyMeasurable (weight m) (BolzaSpectralInput.nativeVolume G) := by
  have hphi := (Lp.aestronglyMeasurable (Reference.value G A forms.phiH1)).congr forms.phi_eq
  exact (Real.continuous_exp.comp_aestronglyMeasurable (hphi.const_mul 2).neg)

theorem weight_norm (A : ThinPartAmbientL2.Cover G.group G.disjoint)
    (m : MemberCover G x y hS hs) : ∀ᵐ p ∂BolzaSpectralInput.nativeVolume G, ‖weight m p‖ ≤ 1 :=
  ae_of_all _ fun p => by
    have hw : 0 < weight m p := Real.exp_pos _
    rw [Real.norm_eq_abs, abs_of_pos hw]
    exact (weight_bounds A m p).2

theorem weight_memLp {m : MemberCover G x y hS hs} (forms : Surface.Forms A m) :
    MemLp (weight m) ∞ (BolzaSpectralInput.nativeVolume G) :=
  memLp_top_of_bound (weight_meas forms) 1 (weight_norm A m)

theorem area_identity (m : MemberCover G x y hS hs) (p : Space) :
    1 - weight m p = Surface.w G x y p + weight m p * Surface.d m p := by
  change 1 - Real.exp (-(2 * m.phi p)) =
    Surface.w G x y p +
      Real.exp (-(2 * m.phi p)) *
        (Real.exp (2 * m.phi p) * (1 - Surface.w G x y p) - 1)
  have hprod : Real.exp (-(2 * m.phi p)) * Real.exp (2 * m.phi p) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [mul_sub, ← mul_assoc, hprod]
  ring

theorem d_memLp {m : MemberCover G x y hS hs} (forms : Surface.Forms A m) :
    MemLp (Surface.d m) 2 (BolzaSpectralInput.nativeVolume G) := by
  letI := volume_finite G
  let k := Statement.k G x y
  have hm := (Lp.aestronglyMeasurable (Reference.value G A forms.phiH1)).congr forms.phi_eq
  have hw := (w_memLp G hS x y hs).aestronglyMeasurable
  have he := Real.continuous_exp.comp_aestronglyMeasurable (hm.const_mul 2)
  have hmeas : AEStronglyMeasurable (Surface.d m) (BolzaSpectralInput.nativeVolume G) :=
    (he.mul (aestronglyMeasurable_const.sub hw)).sub aestronglyMeasurable_const
  have hk : 0 ≤ k := ENNReal.toReal_nonneg
  have hk1 : k < 1 := (Statement.k_le_bound G hS x y).trans_lt hs
  have hc : 0 < 1 - k ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr hk1) (show 0 < 1 + k by linarith)]
  apply MemLp.of_bound hmeas (1 + (1 - k ^ 2)⁻¹)
  filter_upwards [forms.lower, forms.upper, Statement.ae_le_k G hS x y] with p hl hu hp
  have hp' : 0 ≤ 1 - Surface.w G x y p :=
    (sub_nonneg.mpr (by
      change ‖T3NativeFullEnergy.nativeMu G x y p‖ ^ 2 ≤ 1
      simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) (hp.trans hk1.le) 2))
  have hpos : 0 ≤ (1 - k ^ 2)⁻¹ := (inv_pos.mpr hc).le
  change Surface.density m p ≤ (1 - k ^ 2)⁻¹ at hu
  rw [Real.norm_eq_abs, abs_le, Surface.d]
  constructor <;> linarith only [hp'.trans hl, hu, hpos]

theorem d_integral {m : MemberCover G x y hS hs} (forms : Surface.Forms A m)
    (hbase : Reference.ReferenceArea G) (harea : Surface.MemberArea m) :
    (∫ p, Surface.d m p ∂BolzaSpectralInput.nativeVolume G) = 0 := by
  letI := volume_finite G
  have hd := (d_memLp forms).integrable (by norm_num)
  have hden : Integrable (Surface.density m) (BolzaSpectralInput.nativeVolume G) := by
    convert hd.add (integrable_const (1 : ℝ)) using 1
    funext p
    simp [Surface.d]
  unfold Reference.ReferenceArea at hbase
  unfold Surface.MemberArea at harea
  unfold Surface.d
  rw [integral_sub hden (integrable_const _), hbase, harea, sub_self]

end Bolza.KYBall.AreaResponseMemberData
