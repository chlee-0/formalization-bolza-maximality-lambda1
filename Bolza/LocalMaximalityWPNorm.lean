/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Bolza.LocalMaximalityCurveDensityTransport
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Filter Set
open scoped ENNReal
namespace Bolza.LocalMaximalityWPNorm
variable {X : Type*} [MeasurableSpace X]

def wpNormSq (μ : Measure X) (ν : X → ℂ) : ℝ := ∫ p, ‖ν p‖^2 ∂μ

def wpNorm (μ : Measure X) (ν : X → ℂ) : ℝ := Real.sqrt (wpNormSq μ ν)

def weightedNormSq (μ : Measure X) (ν : X → ℂ) (ρ : ℝ) : ℝ :=
  ∫ p, ‖ν p‖^2 / (1-ρ^2*‖ν p‖^2) ∂μ

def weightedNorm (μ : Measure X) (ν : X → ℂ) (ρ : ℝ) : ℝ :=
  Real.sqrt (weightedNormSq μ ν ρ)

theorem wpNormSq_nonneg (μ : Measure X) (ν : X → ℂ) : 0≤wpNormSq μ ν :=
  integral_nonneg (fun _ => sq_nonneg _)

theorem wpNormSq_smul (μ : Measure X) (ν : X → ℂ) (a : ℂ) :
    wpNormSq μ (fun p => a*ν p) = ‖a‖^2*wpNormSq μ ν := by
  simp only [wpNormSq,norm_mul,mul_pow,integral_const_mul]

theorem wpNorm_smul (μ : Measure X) (ν : X → ℂ) (a : ℂ) :
    wpNorm μ (fun p => a*ν p) = ‖a‖*wpNorm μ ν := by
  rw [wpNorm,wpNormSq_smul,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (norm_nonneg _)]
  rfl

theorem square_integrable (μ : Measure X) [IsFiniteMeasure μ] {ν : X → ℂ} {k : ℝ}
    (hν : AEStronglyMeasurable ν μ) (hk : 0≤k) (hb : ∀ᵐ p ∂μ,‖ν p‖≤k) :
    Integrable (fun p => ‖ν p‖^2) μ := by
  apply (integrable_const (k^2)).mono' (hν.norm.pow 2)
  filter_upwards [hb] with p hp
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) hp 2

theorem wpNormSq_le_area (μ : Measure X) [IsFiniteMeasure μ] {ν : X → ℂ} {k : ℝ}
    (hν : AEStronglyMeasurable ν μ) (hk : 0≤k) (hb : ∀ᵐ p ∂μ,‖ν p‖≤k) :
    wpNormSq μ ν ≤ μ.real univ*k^2 := by
  rw [wpNormSq,← smul_eq_mul,← integral_const]
  apply integral_mono_ae (square_integrable μ hν hk hb) (integrable_const _)
  filter_upwards [hb] with p hp
  exact pow_le_pow_left₀ (norm_nonneg _) hp 2

theorem wpNorm_le_area (μ : Measure X) [IsFiniteMeasure μ] {ν : X → ℂ} {k : ℝ}
    (hν : AEStronglyMeasurable ν μ) (hk : 0≤k) (hb : ∀ᵐ p ∂μ,‖ν p‖≤k) :
    wpNorm μ ν ≤ Real.sqrt (μ.real univ)*k := by
  have h := Real.sqrt_le_sqrt (wpNormSq_le_area μ hν hk hb)
  simpa only [Real.sqrt_mul (measureReal_nonneg),Real.sqrt_sq hk,wpNorm] using h

theorem denominator_bounds {ρ k x : ℝ} (hρ : 0≤ρ) (hk : 0≤k)
    (hρk : ρ*k<1) (hx : 0≤x) (hxk : x≤k) :
    0<1-ρ^2*k^2 ∧ 1-ρ^2*k^2≤1-ρ^2*x^2 ∧ 1-ρ^2*x^2≤1 := by
  have hprod : 0≤ρ*k := mul_nonneg hρ hk
  have hs : x^2≤k^2 := pow_le_pow_left₀ hx hxk 2
  refine ⟨by nlinarith,?_,?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hs (sq_nonneg ρ)]
  · nlinarith [mul_nonneg (sq_nonneg ρ) (sq_nonneg x)]

theorem weighted_pointwise {ρ k x : ℝ} (hρ : 0≤ρ) (hk : 0≤k)
    (hρk : ρ*k<1) (hx : 0≤x) (hxk : x≤k) :
    x^2 ≤ x^2/(1-ρ^2*x^2) ∧
      x^2/(1-ρ^2*x^2) ≤ x^2/(1-ρ^2*k^2) := by
  obtain ⟨hd,hlo,hhi⟩ := denominator_bounds hρ hk hρk hx hxk
  have hd' := hd.trans_le hlo
  exact ⟨(le_div_iff₀ hd').mpr (by nlinarith [sq_nonneg x]),
    div_le_div_of_nonneg_left (sq_nonneg _) hd hlo⟩

theorem weighted_integrable (μ : Measure X) [IsFiniteMeasure μ] {ν : X → ℂ} {ρ k : ℝ}
    (hν : AEStronglyMeasurable ν μ) (hk : 0≤k) (hb : ∀ᵐ p ∂μ,‖ν p‖≤k)
    (hρ : 0≤ρ) (hρk : ρ*k<1) :
    Integrable (fun p => ‖ν p‖^2/(1-ρ^2*‖ν p‖^2)) μ := by
  have hden : AEStronglyMeasurable (fun p => 1-ρ^2*‖ν p‖^2) μ :=
    aestronglyMeasurable_const.sub ((hν.norm.pow 2).const_mul (ρ^2))
  apply ((square_integrable μ hν hk hb).div_const (1-ρ^2*k^2)).mono'
    (((hν.norm.pow 2).aemeasurable.div hden.aemeasurable).aestronglyMeasurable)
  filter_upwards [hb] with p hp
  have H := weighted_pointwise hρ hk hρk (norm_nonneg (ν p)) hp
  change ‖‖ν p‖^2/(1-ρ^2*‖ν p‖^2)‖ ≤ _
  rw [Real.norm_eq_abs,abs_of_nonneg ((sq_nonneg _).trans H.1)]
  exact H.2

theorem weightedNormSq_bounds (μ : Measure X) [IsFiniteMeasure μ] {ν : X → ℂ} {ρ k : ℝ}
    (hν : AEStronglyMeasurable ν μ) (hk : 0≤k) (hb : ∀ᵐ p ∂μ,‖ν p‖≤k)
    (hρ : 0≤ρ) (hρk : ρ*k<1) :
    wpNormSq μ ν ≤ weightedNormSq μ ν ρ ∧
      weightedNormSq μ ν ρ ≤ wpNormSq μ ν/(1-ρ^2*k^2) := by
  have hi := weighted_integrable μ hν hk hb hρ hρk
  have hs := square_integrable μ hν hk hb
  constructor
  · apply integral_mono_ae hs hi
    filter_upwards [hb] with p hp
    exact (weighted_pointwise hρ hk hρk (norm_nonneg _) hp).1
  · rw [weightedNormSq,wpNormSq,← integral_div]
    apply integral_mono_ae hi (hs.div_const _)
    filter_upwards [hb] with p hp
    exact (weighted_pointwise hρ hk hρk (norm_nonneg _) hp).2

theorem weightedNorm_bounds (μ : Measure X) [IsFiniteMeasure μ] {ν : X → ℂ} {ρ k : ℝ}
    (hν : AEStronglyMeasurable ν μ) (hk : 0≤k) (hb : ∀ᵐ p ∂μ,‖ν p‖≤k)
    (hρ : 0≤ρ) (hρk : ρ*k<1) :
    wpNorm μ ν ≤ weightedNorm μ ν ρ ∧
      weightedNorm μ ν ρ ≤ wpNorm μ ν / Real.sqrt (1-ρ^2*k^2) := by
  obtain ⟨hl,hu⟩ := weightedNormSq_bounds μ hν hk hb hρ hρk
  refine ⟨Real.sqrt_le_sqrt hl,?_⟩
  simpa only [weightedNorm,wpNorm,Real.sqrt_div (wpNormSq_nonneg μ ν)] using
    Real.sqrt_le_sqrt hu

def growth (ρ m N : ℝ) : ℝ := (m+3*N/ρ)/(1+m/(3*N*ρ))

theorem growth_eq {ρ m N : ℝ} (hρ : 0<ρ) (hN : 0<N) (hm : 0≤m) :
    growth ρ m N = 3*N*(ρ*m+3*N)/(3*N*ρ+m) := by
  unfold growth
  field_simp
  <;> ring

theorem growth_mono_m {ρ a b N : ℝ} (hρ : 1<ρ) (hN : 0<N)
    (ha : 0≤a) (hab : a≤b) : growth ρ a N ≤ growth ρ b N := by
  have hρ0 : 0<ρ := by linarith
  have hb : 0≤b := ha.trans hab
  have hr2 : 0≤ρ^2-1 := by nlinarith
  rw [growth_eq hρ0 hN ha,growth_eq hρ0 hN hb]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have h := mul_nonneg (show 0≤9*N^2*(ρ^2-1) by positivity)
    (sub_nonneg.mpr hab)
  nlinarith

theorem growth_mono_N {ρ m A B : ℝ} (hρ : 1<ρ) (hm : 0≤m)
    (hA : 0<A) (hAB : A≤B) : growth ρ m A ≤ growth ρ m B := by
  have hρ0 : 0<ρ := by linarith
  have hB : 0<B := hA.trans_le hAB
  rw [growth_eq hρ0 hA hm,growth_eq hρ0 hB hm]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have h := mul_nonneg (sub_nonneg.mpr hAB)
    (show 0≤3*(ρ*m^2+3*m*(A+B)+9*ρ*A*B) by positivity)
  nlinarith

theorem chosen_rho {k : ℝ} (hk : 0<k) (hk3 : k<1/3) :
    1<1/(Real.sqrt 2*k) ∧ (1/(Real.sqrt 2*k))*k<1 ∧
      1-(1/(Real.sqrt 2*k))^2*k^2=1/2 := by
  have hs : 0<Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hss := Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)
  have hs3 : Real.sqrt 2<3 := by nlinarith
  have hden : 0<Real.sqrt 2*k := mul_pos hs hk
  have hden1 : Real.sqrt 2*k<1 := by nlinarith [mul_lt_mul_of_pos_left hk3 hs]
  refine ⟨(one_lt_div hden).mpr hden1,?_,?_⟩
  · rw [div_mul_eq_mul_div,one_mul]
    apply (div_lt_one hden).mpr
    nlinarith
  · field_simp
    nlinarith

theorem step4 {k m N : ℝ} (hk : 0<k) (hk3 : k<1/3)
    (hm : 0≤m) (hN : 0<N) (hupper : N≤Real.sqrt 2*m) :
    growth (1/(Real.sqrt 2*k)) m N ≤ m*(1+6*k)/(1+k/3) := by
  have hs : 0<Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hss := Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)
  have hm0 : 0<m := by nlinarith
  have hρ := (chosen_rho hk hk3).1
  have hmono := growth_mono_N hρ hm hN hupper
  apply hmono.trans_eq
  rw [growth_eq (by positivity) (mul_pos hs hm0) hm]
  field_simp
  nlinarith

def evaluationMass (sys : ℝ) : ℝ :=
  (4*Real.pi/3)*(1-(1-(Real.tanh (sys/4))^2)^3)

def evaluationConstant (sys : ℝ) : ℝ :=
  Real.sqrt (3/(4*Real.pi*(1-(1-(Real.tanh (sys/4))^2)^3)))

/-- A named input, not a theorem asserting the disk estimate. Harmonicity is explicit. -/
def WPEvaluation (μ : Measure X) (Harmonic : (X → ℂ) → Prop) (sys : ℝ) : Prop :=
  ∀ ν, Harmonic ν → ∀ p, ‖ν p‖^2*evaluationMass sys ≤ wpNormSq μ ν

theorem evaluationMass_pos {sys : ℝ} (hsys : 0<sys) : 0<evaluationMass sys := by
  have ht0 : 0<Real.tanh (sys/4) := by
    rw [Real.tanh_eq]
    exact div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith)))
      (add_pos (Real.exp_pos _) (Real.exp_pos _))
  have ht1 := Real.tanh_sq_lt_one (sys/4)
  have hb0 : 0≤1-(Real.tanh (sys/4))^2 := by linarith
  have hb1 : 1-(Real.tanh (sys/4))^2<1 := by nlinarith
  have hb3 : (1-(Real.tanh (sys/4))^2)^3<1 := pow_lt_one₀ hb0 hb1 (by norm_num)
  unfold evaluationMass
  exact mul_pos (by positivity) (by linarith)

theorem evaluationConstant_eq (sys : ℝ) :
    evaluationConstant sys = Real.sqrt (1/evaluationMass sys) := by
  unfold evaluationConstant evaluationMass
  congr 1
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

theorem evaluation_bound (μ : Measure X) (Harmonic : (X → ℂ) → Prop) {sys : ℝ}
    (hsys : 0<sys) (hWPEvaluation : WPEvaluation μ Harmonic sys)
    {ν : X → ℂ} (hν : Harmonic ν) (p : X) :
    ‖ν p‖ ≤ evaluationConstant sys*wpNorm μ ν := by
  have hc := evaluationMass_pos hsys
  have hh := (le_div_iff₀ hc).mpr (hWPEvaluation ν hν p)
  have h := Real.sqrt_le_sqrt hh
  rw [Real.sqrt_sq (norm_nonneg _),Real.sqrt_div (wpNormSq_nonneg μ ν)] at h
  rw [evaluationConstant_eq,Real.sqrt_div (by norm_num : (0:ℝ)≤1),Real.sqrt_one]
  simpa only [wpNorm,one_div,mul_comm,div_eq_mul_inv,one_mul] using h

theorem evaluation_sup_bound [Nonempty X] (μ : Measure X)
    (Harmonic : (X → ℂ) → Prop) {sys : ℝ}
    (hsys : 0<sys) (hWPEvaluation : WPEvaluation μ Harmonic sys)
    {ν : X → ℂ} (hν : Harmonic ν) :
    (⨆ p, ‖ν p‖) ≤ evaluationConstant sys*wpNorm μ ν := by
  exact ciSup_le (evaluation_bound μ Harmonic hsys hWPEvaluation hν)

theorem zero_bound_ae (μ : Measure X) {ν : X → ℂ}
    (hb : ∀ᵐ p ∂μ, ‖ν p‖≤0) : ν =ᵐ[μ] (fun _ => 0) := by
  filter_upwards [hb] with p hp
  exact norm_eq_zero.mp (le_antisymm hp (norm_nonneg _))

theorem wpNorm_eq_zero_pointwise (μ : Measure X)
    (Harmonic : (X → ℂ) → Prop) {sys : ℝ}
    (hsys : 0<sys) (hWPEvaluation : WPEvaluation μ Harmonic sys)
    {ν : X → ℂ} (hν : Harmonic ν) (hzero : wpNorm μ ν=0) : ν=0 := by
  funext p
  have h := evaluation_bound μ Harmonic hsys hWPEvaluation hν p
  rw [hzero,mul_zero] at h
  exact norm_eq_zero.mp (le_antisymm h (norm_nonneg _))

theorem evaluationConstant_sq {sys : ℝ} (hsys : 0<sys) :
    (evaluationConstant sys)^2 = 3/(4*Real.pi*(1-(1-(Real.tanh (sys/4))^2)^3)) := by
  rw [evaluationConstant]
  have he : 0≤3/(4*Real.pi*(1-(1-(Real.tanh (sys/4))^2)^3)) := by
    rw [show 3/(4*Real.pi*(1-(1-(Real.tanh (sys/4))^2)^3)) =
      1/evaluationMass sys by
        unfold evaluationMass
        simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
        ring]
    exact (one_div_pos.mpr (evaluationMass_pos hsys)).le
  exact Real.sq_sqrt he

theorem zero_bound_wpNorm (μ : Measure X) {ν : X → ℂ}
    (hb : ∀ᵐ p ∂μ, ‖ν p‖≤0) : wpNorm μ ν=0 := by
  have he : wpNormSq μ ν=0 := by
    unfold wpNormSq
    have h := zero_bound_ae μ hb
    calc
      (∫ p, ‖ν p‖^2 ∂μ) = ∫ p, (0:ℝ) ∂μ := by
        apply integral_congr_ae
        filter_upwards [h] with p hp
        simp [hp]
      _ = 0 := integral_zero _ _
  simp only [wpNorm,he,Real.sqrt_zero]

theorem weightedNorm_zero_wpNorm (μ : Measure X) [IsFiniteMeasure μ]
    {ν : X → ℂ} {ρ k : ℝ} (hν : AEStronglyMeasurable ν μ)
    (hk : 0≤k) (hb : ∀ᵐ p ∂μ,‖ν p‖≤k) (hρ : 0≤ρ) (hρk : ρ*k<1)
    (hz : weightedNorm μ ν ρ=0) : wpNorm μ ν=0 := by
  have h := (weightedNorm_bounds μ hν hk hb hρ hρk).1
  rw [hz] at h
  exact le_antisymm h (Real.sqrt_nonneg _)

theorem weightedNorm_chosen (μ : Measure X) [IsFiniteMeasure μ] {ν : X → ℂ} {k : ℝ}
    (hν : AEStronglyMeasurable ν μ) (hk : 0<k) (hk3 : k<1/3)
    (hb : ∀ᵐ p ∂μ, ‖ν p‖≤k) :
    wpNorm μ ν ≤ weightedNorm μ ν (1/(Real.sqrt 2*k)) ∧
      weightedNorm μ ν (1/(Real.sqrt 2*k)) ≤ Real.sqrt 2*wpNorm μ ν := by
  obtain ⟨hr,hrk,he⟩ := chosen_rho hk hk3
  obtain ⟨hl,hu⟩ := weightedNorm_bounds μ hν hk.le hb (by positivity) hrk
  refine ⟨hl,hu.trans_eq ?_⟩
  rw [he,Real.sqrt_div (by norm_num : (0:ℝ)≤1),Real.sqrt_one]
  simp only [one_div,div_inv_eq_mul,mul_comm]

section Native
open Topology Bundle
open scoped Manifold ContDiff UpperHalfPlane
open GluedCurve CurveAtlas ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts
local notation "P" => 𝓘(ℝ,Plane)
local notation "C" => 𝓘(ℝ,ℂ)
variable (g0 : RiemannianBundle (fun p : Space => TangentSpace C p))
  (Γ0 : Subgroup (ℍ ≃ᵢ ℍ)) (h0 : LocalDisjoint Γ0) (pr0 : ℍ → Space)
  (e0 : Ambient Γ0 ≃ₜ Space) (ep0 : ∀ z,e0 (ambientProjection Γ0 z)=pr0 z)
  (sm0 : letI := LocalMaximalityCurveModelVolume.baseMetric
    letI := ThinPartRealModel.chartedSpace Space
    IsLocalDiffeomorph C P ω pr0)
  (hg0 : ∀ (z : ℍ) (v w : TangentSpace C z),g0.g.inner (pr0 z)
    (mfderiv C C pr0 z v) (mfderiv C C pr0 z w)=
      upperMetric z (ThinPartFermiCovering.realTangent z v) (ThinPartFermiCovering.realTangent z w))
local notation "μ0" => LocalMaximalityCurveDensityTransport.sourceVolume g0 Γ0 h0 e0
local notation "dA0" => LocalMaximalityCurveModelVolume.realAtlasVolume g0
include ep0 sm0 hg0

theorem native_finite : IsFiniteMeasure μ0 := by
  letI := LocalMaximalityCurveModelVolume.baseMetric
  letI := ThinPartRealModel.chartedSpace Space
  letI : IsManifold P ω Space := ThinPartRealModel.analytic_manifold
  letI := LocalMaximalityModelMetric.bundle (gC := g0)
  exact LocalMaximalityModelSourceTrial.finite_volume Γ0 h0 pr0 e0 ep0 sm0
    (LocalMaximalityCurveDensityRegularity.cover_isometry g0 pr0 sm0 hg0)

theorem native_wpNormSq (ν : Space → ℂ) :
    wpNormSq μ0 ν = ∫ p, ‖ν p‖^2 ∂dA0 := by
  rw [wpNormSq,LocalMaximalityCurveDensityTransport.sourceVolume_eq_native
    g0 Γ0 h0 pr0 e0 ep0 sm0 hg0]

theorem native_bounds (mu : ∀ i k,FrameRegularity.Patch i k → ℂ)
    (cover : MeasurableFrame.Cover) {k ρ : ℝ} (hk : 0≤k)
    (hmu : AEStronglyMeasurable (BeltramiEnergy.selected cover mu) μ0)
    (hb : ∀ᵐ p ∂μ0,‖BeltramiEnergy.selected cover mu p‖≤k)
    (hρ : 0≤ρ) (hρk : ρ*k<1) :
    wpNorm μ0 (BeltramiEnergy.selected cover mu) ≤ Real.sqrt ((dA0).real univ)*k ∧
    wpNorm μ0 (BeltramiEnergy.selected cover mu) ≤ weightedNorm μ0 (BeltramiEnergy.selected cover mu) ρ ∧
    weightedNorm μ0 (BeltramiEnergy.selected cover mu) ρ ≤
      wpNorm μ0 (BeltramiEnergy.selected cover mu)/Real.sqrt (1-ρ^2*k^2) := by
  letI := native_finite g0 Γ0 h0 pr0 e0 ep0 sm0 hg0
  have he := LocalMaximalityCurveDensityTransport.sourceVolume_eq_native g0 Γ0 h0 pr0 e0 ep0 sm0 hg0
  have ha := wpNorm_le_area μ0 hmu hk hb
  have ha' : wpNorm μ0 (BeltramiEnergy.selected cover mu) ≤ Real.sqrt ((dA0).real univ)*k := by
    calc
      _ ≤ Real.sqrt ((μ0).real univ)*k := ha
      _ = _ := by rw [he]
  exact ⟨ha',weightedNorm_bounds μ0 hmu hk hb hρ hρk⟩
end Native

end Bolza.LocalMaximalityWPNorm

run_cmd do
  for n in [
      ``Bolza.LocalMaximalityWPNorm.wpNormSq,
      ``Bolza.LocalMaximalityWPNorm.wpNorm,
      ``Bolza.LocalMaximalityWPNorm.weightedNormSq,
      ``Bolza.LocalMaximalityWPNorm.weightedNorm,
      ``Bolza.LocalMaximalityWPNorm.wpNormSq_nonneg,
      ``Bolza.LocalMaximalityWPNorm.wpNormSq_smul,
      ``Bolza.LocalMaximalityWPNorm.wpNorm_smul,
      ``Bolza.LocalMaximalityWPNorm.square_integrable,
      ``Bolza.LocalMaximalityWPNorm.wpNormSq_le_area,
      ``Bolza.LocalMaximalityWPNorm.wpNorm_le_area,
      ``Bolza.LocalMaximalityWPNorm.denominator_bounds,
      ``Bolza.LocalMaximalityWPNorm.weighted_pointwise,
      ``Bolza.LocalMaximalityWPNorm.weighted_integrable,
      ``Bolza.LocalMaximalityWPNorm.weightedNormSq_bounds,
      ``Bolza.LocalMaximalityWPNorm.weightedNorm_bounds,
      ``Bolza.LocalMaximalityWPNorm.growth,
      ``Bolza.LocalMaximalityWPNorm.growth_eq,
      ``Bolza.LocalMaximalityWPNorm.growth_mono_m,
      ``Bolza.LocalMaximalityWPNorm.growth_mono_N,
      ``Bolza.LocalMaximalityWPNorm.chosen_rho,
      ``Bolza.LocalMaximalityWPNorm.step4,
      ``Bolza.LocalMaximalityWPNorm.evaluationMass,
      ``Bolza.LocalMaximalityWPNorm.evaluationConstant,
      ``Bolza.LocalMaximalityWPNorm.WPEvaluation,
      ``Bolza.LocalMaximalityWPNorm.evaluationMass_pos,
      ``Bolza.LocalMaximalityWPNorm.evaluationConstant_eq,
      ``Bolza.LocalMaximalityWPNorm.evaluation_bound,
      ``Bolza.LocalMaximalityWPNorm.evaluation_sup_bound,
      ``Bolza.LocalMaximalityWPNorm.zero_bound_ae,
      ``Bolza.LocalMaximalityWPNorm.wpNorm_eq_zero_pointwise,
      ``Bolza.LocalMaximalityWPNorm.evaluationConstant_sq,
      ``Bolza.LocalMaximalityWPNorm.zero_bound_wpNorm,
      ``Bolza.LocalMaximalityWPNorm.weightedNorm_zero_wpNorm,
      ``Bolza.LocalMaximalityWPNorm.weightedNorm_chosen,
      ``Bolza.LocalMaximalityWPNorm.native_finite,
      ``Bolza.LocalMaximalityWPNorm.native_wpNormSq,
      ``Bolza.LocalMaximalityWPNorm.native_bounds] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in value"

#print Bolza.LocalMaximalityWPNorm.wpNormSq
#print axioms Bolza.LocalMaximalityWPNorm.wpNormSq
#print Bolza.LocalMaximalityWPNorm.wpNorm
#print axioms Bolza.LocalMaximalityWPNorm.wpNorm
#print Bolza.LocalMaximalityWPNorm.weightedNormSq
#print axioms Bolza.LocalMaximalityWPNorm.weightedNormSq
#print Bolza.LocalMaximalityWPNorm.weightedNorm
#print axioms Bolza.LocalMaximalityWPNorm.weightedNorm
#print Bolza.LocalMaximalityWPNorm.wpNormSq_nonneg
#print axioms Bolza.LocalMaximalityWPNorm.wpNormSq_nonneg
#print Bolza.LocalMaximalityWPNorm.wpNormSq_smul
#print axioms Bolza.LocalMaximalityWPNorm.wpNormSq_smul
#print Bolza.LocalMaximalityWPNorm.wpNorm_smul
#print axioms Bolza.LocalMaximalityWPNorm.wpNorm_smul
#print Bolza.LocalMaximalityWPNorm.square_integrable
#print axioms Bolza.LocalMaximalityWPNorm.square_integrable
#print Bolza.LocalMaximalityWPNorm.wpNormSq_le_area
#print axioms Bolza.LocalMaximalityWPNorm.wpNormSq_le_area
#print Bolza.LocalMaximalityWPNorm.wpNorm_le_area
#print axioms Bolza.LocalMaximalityWPNorm.wpNorm_le_area
#print Bolza.LocalMaximalityWPNorm.denominator_bounds
#print axioms Bolza.LocalMaximalityWPNorm.denominator_bounds
#print Bolza.LocalMaximalityWPNorm.weighted_pointwise
#print axioms Bolza.LocalMaximalityWPNorm.weighted_pointwise
#print Bolza.LocalMaximalityWPNorm.weighted_integrable
#print axioms Bolza.LocalMaximalityWPNorm.weighted_integrable
#print Bolza.LocalMaximalityWPNorm.weightedNormSq_bounds
#print axioms Bolza.LocalMaximalityWPNorm.weightedNormSq_bounds
#print Bolza.LocalMaximalityWPNorm.weightedNorm_bounds
#print axioms Bolza.LocalMaximalityWPNorm.weightedNorm_bounds
#print Bolza.LocalMaximalityWPNorm.growth
#print axioms Bolza.LocalMaximalityWPNorm.growth
#print Bolza.LocalMaximalityWPNorm.growth_eq
#print axioms Bolza.LocalMaximalityWPNorm.growth_eq
#print Bolza.LocalMaximalityWPNorm.growth_mono_m
#print axioms Bolza.LocalMaximalityWPNorm.growth_mono_m
#print Bolza.LocalMaximalityWPNorm.growth_mono_N
#print axioms Bolza.LocalMaximalityWPNorm.growth_mono_N
#print Bolza.LocalMaximalityWPNorm.chosen_rho
#print axioms Bolza.LocalMaximalityWPNorm.chosen_rho
#print Bolza.LocalMaximalityWPNorm.step4
#print axioms Bolza.LocalMaximalityWPNorm.step4
#print Bolza.LocalMaximalityWPNorm.evaluationMass
#print axioms Bolza.LocalMaximalityWPNorm.evaluationMass
#print Bolza.LocalMaximalityWPNorm.evaluationConstant
#print axioms Bolza.LocalMaximalityWPNorm.evaluationConstant
#print Bolza.LocalMaximalityWPNorm.WPEvaluation
#print axioms Bolza.LocalMaximalityWPNorm.WPEvaluation
#print Bolza.LocalMaximalityWPNorm.evaluationMass_pos
#print axioms Bolza.LocalMaximalityWPNorm.evaluationMass_pos
#print Bolza.LocalMaximalityWPNorm.evaluationConstant_eq
#print axioms Bolza.LocalMaximalityWPNorm.evaluationConstant_eq
#print Bolza.LocalMaximalityWPNorm.evaluation_bound
#print axioms Bolza.LocalMaximalityWPNorm.evaluation_bound
#print Bolza.LocalMaximalityWPNorm.evaluation_sup_bound
#print axioms Bolza.LocalMaximalityWPNorm.evaluation_sup_bound
#print Bolza.LocalMaximalityWPNorm.zero_bound_ae
#print axioms Bolza.LocalMaximalityWPNorm.zero_bound_ae
#print Bolza.LocalMaximalityWPNorm.wpNorm_eq_zero_pointwise
#print axioms Bolza.LocalMaximalityWPNorm.wpNorm_eq_zero_pointwise
#print Bolza.LocalMaximalityWPNorm.evaluationConstant_sq
#print axioms Bolza.LocalMaximalityWPNorm.evaluationConstant_sq
#print Bolza.LocalMaximalityWPNorm.zero_bound_wpNorm
#print axioms Bolza.LocalMaximalityWPNorm.zero_bound_wpNorm
#print Bolza.LocalMaximalityWPNorm.weightedNorm_zero_wpNorm
#print axioms Bolza.LocalMaximalityWPNorm.weightedNorm_zero_wpNorm
#print Bolza.LocalMaximalityWPNorm.weightedNorm_chosen
#print axioms Bolza.LocalMaximalityWPNorm.weightedNorm_chosen
#print Bolza.LocalMaximalityWPNorm.native_finite
#print axioms Bolza.LocalMaximalityWPNorm.native_finite
#print Bolza.LocalMaximalityWPNorm.native_wpNormSq
#print axioms Bolza.LocalMaximalityWPNorm.native_wpNormSq
#print Bolza.LocalMaximalityWPNorm.native_bounds
#print axioms Bolza.LocalMaximalityWPNorm.native_bounds
