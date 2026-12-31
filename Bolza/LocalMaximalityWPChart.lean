/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.BanachSchwarzPick
public import Bolza.LocalMaximalityWPNorm
public import Mathlib.Analysis.Calculus.Deriv.Mul
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Metric Set MeasureTheory Filter
open scoped ENNReal
namespace Bolza.LocalMaximalityWPChart
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

def line (B : E → F) (κ : E) (ρ : ℝ) (s : ℂ) : F := B (((ρ:ℂ)*s) • κ)

theorem line_zero (B : E → F) (κ : E) (ρ : ℝ) (hB0 : B 0=0) :
    line B κ ρ 0=0 := by simpa only [line,mul_zero,zero_smul] using hB0

theorem line_evaluation (B : E → F) (κ : E) {ρ : ℝ} (hρ : 0<ρ) :
    line B κ ρ ((ρ⁻¹:ℝ):ℂ)=B κ := by
  simp only [line,Complex.ofReal_inv,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hρ.ne'),one_smul]

theorem line_derivative (B : E → F) (κ : E) (ρ : ℝ) (proj : E →L[ℂ] F)
    (hDB0 : HasFDerivAt B proj 0) :
    HasDerivAt (line B κ ρ) ((ρ:ℂ) • proj κ) 0 := by
  change HasDerivAt (fun s : ℂ => B (((ρ:ℂ)*s) • κ)) ((ρ:ℂ) • proj κ) 0
  have hline := ((hasDerivAt_id (0:ℂ)).const_mul (ρ:ℂ)).smul_const κ
  have h := hDB0.comp_hasDerivAt_of_eq (0:ℂ) hline (by simp)
  simpa only [line,map_smul,Function.comp_def,id_eq,mul_one] using h

theorem line_holomorphic (B : E → F) (κ : E) {ρ : ℝ}
    (hB : DifferentiableOn ℂ B (ball 0 1)) (hρ : 0≤ρ) (hρκ : ρ*‖κ‖<1) :
    DifferentiableOn ℂ (line B κ ρ) (ball 0 1) := by
  have hd : Differentiable ℂ (fun s : ℂ => ((ρ:ℂ)*s) • κ) :=
    (differentiable_id.const_mul (ρ:ℂ)).smul_const κ
  apply hB.comp hd.differentiableOn
  intro s hs
  rw [mem_ball_zero_iff] at hs ⊢
  have hnorm : ‖((ρ:ℂ)*s) • κ‖=ρ*‖s‖*‖κ‖ := by
    rw [norm_smul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hρ]
  rw [hnorm]
  calc
    ρ*‖s‖*‖κ‖ ≤ ρ*1*‖κ‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs.le hρ) (norm_nonneg _)
    _ < 1 := by simpa using hρκ
theorem line_derivative_norm (B : E → F) (κ : E) {ρ m : ℝ} (proj : E →L[ℂ] F)
    (hDB0 : HasFDerivAt B proj 0) (hρ : 0≤ρ) (hproj : ‖proj κ‖≤m) :
    ‖deriv (line B κ ρ) 0‖≤ρ*m := by
  rw [(line_derivative B κ ρ proj hDB0).deriv,norm_smul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hρ]
  exact mul_le_mul_of_nonneg_left hproj hρ

end Bolza.LocalMaximalityWPChart

namespace Bolza.LocalMaximalityWPChart

theorem scaled_fraction {a ρ x : ℝ} (ha : 0≤a) (hρ : 0≤ρ) (haρ : a≤ρ)
    (hx : 0≤x) (hρx : ρ*x<1) :
    0≤a^2*x^2/(1-a^2*x^2) ∧
      a^2*x^2/(1-a^2*x^2)≤ρ^2*(x^2/(1-ρ^2*x^2)) := by
  have hax : a*x<1 := (mul_le_mul_of_nonneg_right haρ hx).trans_lt hρx
  have hda : 0<1-a^2*x^2 := by nlinarith [mul_nonneg ha hx]
  have hdr : 0<1-ρ^2*x^2 := by nlinarith [mul_nonneg hρ hx]
  have hpow : a^2≤ρ^2 := pow_le_pow_left₀ ha haρ 2
  refine ⟨div_nonneg (by positivity) hda.le,?_⟩
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ hda hdr).mpr
  nlinarith [mul_le_mul_of_nonneg_right hpow (sq_nonneg x)]

variable {X : Type*} [MeasurableSpace X]

theorem scaled_weighted_integral (μ : Measure X) {ν : X → ℂ} {ρ k : ℝ} (a : ℂ)
    (hν : AEStronglyMeasurable ν μ) (hk : 0≤k) (hb : ∀ᵐ p ∂μ,‖ν p‖≤k)
    (hρ : 0≤ρ) (hρk : ρ*k<1) (haρ : ‖a‖≤ρ)
    (hi : Integrable (fun p => ‖ν p‖^2/(1-ρ^2*‖ν p‖^2)) μ) :
    Integrable (fun p => ‖a*ν p‖^2/(1-‖a*ν p‖^2)) μ ∧
    (∫ p, ‖a*ν p‖^2/(1-‖a*ν p‖^2) ∂μ) ≤
      ρ^2*(∫ p, ‖ν p‖^2/(1-ρ^2*‖ν p‖^2) ∂μ) := by
  have hsm := (hν.const_mul a).norm.pow 2
  have hden : AEMeasurable (fun p => (1:ℝ)-‖a*ν p‖^2) μ :=
    aemeasurable_const.sub hsm.aemeasurable
  have hmeas := (hsm.aemeasurable.div hden).aestronglyMeasurable
  have H : ∀ᵐ p ∂μ, 0≤‖a*ν p‖^2/(1-‖a*ν p‖^2) ∧
      ‖a*ν p‖^2/(1-‖a*ν p‖^2)≤ρ^2*(‖ν p‖^2/(1-ρ^2*‖ν p‖^2)) := by
    filter_upwards [hb] with p hp
    simpa only [norm_mul,mul_pow] using scaled_fraction (norm_nonneg a) hρ haρ
      (norm_nonneg (ν p)) ((mul_le_mul_of_nonneg_left hp hρ).trans_lt hρk)
  have hInt : Integrable (fun p => ‖a*ν p‖^2/(1-‖a*ν p‖^2)) μ := by
    apply (hi.const_mul (ρ^2)).mono' hmeas
    filter_upwards [H] with p hp
    change ‖‖a*ν p‖^2/(1-‖a*ν p‖^2)‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg hp.1]
    exact hp.2
  refine ⟨hInt,?_⟩
  rw [← integral_const_mul]
  exact integral_mono_ae hInt (hi.const_mul _) (H.mono (fun p hp => hp.2))

theorem square_integral_zero_ae (μ : Measure X) {ν : X → ℂ}
    (hi : Integrable (fun p => ‖ν p‖^2) μ)
    (hz : Real.sqrt (∫ p, ‖ν p‖^2 ∂μ)=0) : ν =ᵐ[μ] (fun _ => 0) := by
  have hnonneg : 0≤∫ p, ‖ν p‖^2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
  have hsq := Real.sq_sqrt hnonneg
  rw [hz,zero_pow (by norm_num : (2:ℕ)≠0)] at hsq
  have he := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ (fun p => sq_nonneg ‖ν p‖)) hi).mp hsq.symm
  filter_upwards [he] with p hp
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hp)
end Bolza.LocalMaximalityWPChart

namespace Bolza.LocalMaximalityWPChart
open MeasureTheory Filter Set Metric
open LocalMaximalityWPNorm
open scoped ENNReal ComplexConjugate
variable {X E F : Type*} [MeasurableSpace X]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

theorem line_input_mem_ball (κ : E) {ρ : ℝ} (hρ : 0≤ρ) (hρκ : ρ*‖κ‖<1)
    {s : ℂ} (hs : s∈ball (0:ℂ) 1) : ((ρ:ℂ)*s) • κ∈ball (0:E) 1 := by
  rw [mem_ball_zero_iff] at hs ⊢
  rw [norm_smul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hρ]
  calc
    ρ*‖s‖*‖κ‖ ≤ ρ*1*‖κ‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs.le hρ) (norm_nonneg _)
    _ < 1 := by simpa using hρκ

theorem line_norm_bound (μ : Measure X) [IsFiniteMeasure μ]
    (input : E → X → ℂ) (B : E → F) (κ : E) {ρ : ℝ}
    (hInput : ∀ η, AEStronglyMeasurable (input η) μ ∧ ∀ᵐ p ∂μ,‖input η p‖≤‖η‖)
    (hScalar : ∀ (a : ℂ) (η : E),input (a • η) =ᵐ[μ] (fun p => a*input η p))
    (hUnfolded : ∀ η∈ball (0:E) 1,‖B η‖^2≤9*weightedNormSq μ (input η) 1)
    (hρ : 0≤ρ) (hρκ : ρ*‖κ‖<1) {s : ℂ} (hs : s∈ball (0:ℂ) 1) :
    ‖line B κ ρ s‖≤3*ρ*weightedNorm μ (input κ) ρ := by
  let a : ℂ := (ρ:ℂ)*s
  have haρ : ‖a‖≤ρ := by
    change ‖(ρ:ℂ)*s‖≤ρ
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hρ]
    have hsn := (mem_ball_zero_iff.mp hs).le
    nlinarith
  have hi := weighted_integrable μ (hInput κ).1 (norm_nonneg κ) (hInput κ).2 hρ hρκ
  have hScale := scaled_weighted_integral μ a (hInput κ).1 (norm_nonneg κ)
    (hInput κ).2 hρ hρκ haρ hi
  have he : weightedNormSq μ (input (a • κ)) 1 =
      ∫ p,‖a*input κ p‖^2/(1-‖a*input κ p‖^2) ∂μ := by
    unfold weightedNormSq
    apply integral_congr_ae
    filter_upwards [hScalar a κ] with p hp
    simp only [hp,one_pow,one_mul]
  have hn : 0≤weightedNormSq μ (input κ) ρ :=
    (wpNormSq_nonneg μ (input κ)).trans
      (weightedNormSq_bounds μ (hInput κ).1 (norm_nonneg κ) (hInput κ).2 hρ hρκ).1
  have hsq := Real.sq_sqrt hn
  have hupper : ‖line B κ ρ s‖^2≤(3*ρ*weightedNorm μ (input κ) ρ)^2 := by
    have hU := hUnfolded (a • κ) (line_input_mem_ball κ hρ hρκ hs)
    rw [he] at hU
    have hScale9 := mul_le_mul_of_nonneg_left hScale.2 (show (0:ℝ)≤9 by norm_num)
    change ‖B (a • κ)‖^2≤_ 
    calc
      _ ≤ 9*(ρ^2*weightedNormSq μ (input κ) ρ) := hU.trans hScale9
      _ = _ := by unfold weightedNorm; rw [mul_pow,mul_pow,hsq]; ring
  have hNnonneg : 0≤weightedNorm μ (input κ) ρ := Real.sqrt_nonneg _
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hupper

theorem line_chart_bound [CompleteSpace F] (μ : Measure X) [IsFiniteMeasure μ]
    (input : E → X → ℂ) (B : E → F) (proj : E →L[ℂ] F) (κ : E) {ρ : ℝ}
    (hInput : ∀ η, AEStronglyMeasurable (input η) μ ∧ ∀ᵐ p ∂μ,‖input η p‖≤‖η‖)
    (hScalar : ∀ (a : ℂ) (η : E),input (a • η) =ᵐ[μ] (fun p => a*input η p))
    (hBHol : DifferentiableOn ℂ B (ball 0 1)) (hB0 : B 0=0)
    (hDB0 : HasFDerivAt B proj 0)
    (hProjectionBound : ‖proj κ‖≤wpNorm μ (input κ))
    (hUnfolded : ∀ η∈ball (0:E) 1,‖B η‖^2≤9*weightedNormSq μ (input η) 1)
    (hρ : 1<ρ) (hρκ : ρ*‖κ‖<1) (hN : 0<weightedNorm μ (input κ) ρ) :
    ‖B κ‖≤growth ρ (wpNorm μ (input κ)) (weightedNorm μ (input κ) ρ) := by
  have hρ0 : 0<ρ := zero_lt_one.trans hρ
  have hm : 0≤wpNorm μ (input κ) := Real.sqrt_nonneg _
  have hmN := (weightedNorm_bounds μ (hInput κ).1 (norm_nonneg κ)
    (hInput κ).2 hρ0.le hρκ).1
  have hM : 0<3*ρ*weightedNorm μ (input κ) ρ := by positivity
  have hα : ρ*wpNorm μ (input κ) ≤3*ρ*weightedNorm μ (input κ) ρ := by nlinarith
  have h := BanachSchwarzPick.banach_schwarz_pick
    (line_holomorphic B κ hBHol hρ0.le hρκ) (line_zero B κ ρ hB0) hM
    (fun s hs => line_norm_bound μ input B κ hInput hScalar hUnfolded hρ0.le hρκ hs)
    (line_derivative_norm B κ proj hDB0 hρ0.le hProjectionBound) hα
    (inv_nonneg.mpr hρ0.le) ((inv_lt_one₀ hρ0).mpr hρ)
  rw [line_evaluation B κ hρ0] at h
  convert h using 1 <;> unfold growth <;> field_simp <;> ring

theorem wpNorm_pos_of_nonzero (μ : Measure X) [IsFiniteMeasure μ] (input : E → X → ℂ)
    (hInput : ∀ η, AEStronglyMeasurable (input η) μ ∧ ∀ᵐ p ∂μ,‖input η p‖≤‖η‖)
    (hFaithful : ∀ η,input η =ᵐ[μ] (fun _ => 0) → η=0)
    {κ : E} (hκ : κ≠0) : 0<wpNorm μ (input κ) := by
  have hm : 0≤wpNorm μ (input κ) := Real.sqrt_nonneg _
  have hz : wpNorm μ (input κ)≠0 := by
    intro h
    exact hκ (hFaithful κ (square_integral_zero_ae μ
      (square_integrable μ (hInput κ).1 (norm_nonneg κ) (hInput κ).2) h))
  exact lt_of_le_of_ne hm hz.symm

theorem input_faithful_of_norm (μ : Measure X) (input : E → X → ℂ)
    (hInputNorm : ∀ η,eLpNorm (input η) ∞ μ=ENNReal.ofReal ‖η‖)
    (η : E) (hz : input η =ᵐ[μ] (fun _ => 0)) : η=0 := by
  have he : ENNReal.ofReal ‖η‖=0 := by
    rw [← hInputNorm η,eLpNorm_congr_ae hz]
    change eLpNorm (0:X → ℂ) ∞ μ=0
    exact eLpNorm_zero
  exact norm_eq_zero.mp (le_antisymm (ENNReal.ofReal_eq_zero.mp he) (norm_nonneg η))

/-- Named classical and normalization inputs remain hypotheses, not axioms.
The marked equality has its literal equality type. Projection orthogonality
includes integrability, so a total integral cannot make it vacuous. -/
theorem chart_named_inputs [CompleteSpace F] (μ : Measure X) [IsFiniteMeasure μ]
    (input : E → X → ℂ) (output : F → X → ℂ) (Harmonic : (X → ℂ) → Prop)
    (B : E → F) (proj : E →L[ℂ] F) {Marked : Type*}
    (sourceSurface : E → Marked) (harmonicSurface : F → Marked)
    (hInput : ∀ η, AEStronglyMeasurable (input η) μ ∧ ∀ᵐ p ∂μ,‖input η p‖≤‖η‖)
    (hScalar : ∀ (a : ℂ) (η : E),input (a • η) =ᵐ[μ] (fun p => a*input η p))
    (hInputNorm : ∀ η,eLpNorm (input η) ∞ μ = ENNReal.ofReal ‖η‖)
    (hNativeNorm : ∀ v,‖v‖=wpNorm μ (output v))
    (hProjectionHarmonic : ∀ η,Harmonic (output (proj η)))
    (hProjectionOrthogonal : ∀ η v,Harmonic v →
      Integrable (fun p => (input η p-output (proj η) p)*conj (v p)) μ ∧
        (∫ p,(input η p-output (proj η) p)*conj (v p) ∂μ)=0)
    (hProjectionBound : ∀ η,‖proj η‖≤wpNorm μ (input η))
    (hBHol : DifferentiableOn ℂ B (ball 0 1)) (hB0 : B 0=0)
    (hDB0 : HasFDerivAt B proj 0)
    (hUnfolded : ∀ η∈ball (0:E) 1,‖B η‖^2≤9*weightedNormSq μ (input η) 1)
    (hHarmonic : ∀ η∈ball (0:E) 1,Harmonic (output (B η)))
    (hMarked : ∀ η,‖η‖<1/3 → harmonicSurface (B η)=sourceSurface η)
    (κ : E) (hκ : ‖κ‖<1/3) :
    ∃ v : F, Harmonic (output v) ∧ harmonicSurface v=sourceSurface κ ∧
      ((κ=0 ∧ v=0 ∧ wpNorm μ (output v)=0) ∨
       (0<‖κ‖ ∧
        (∀ ρ,1<ρ → ρ*‖κ‖<1 → 0<weightedNorm μ (input κ) ρ ∧
          wpNorm μ (output v)≤growth ρ (wpNorm μ (input κ)) (weightedNorm μ (input κ) ρ)) ∧
        wpNorm μ (output v)≤wpNorm μ (input κ)*(1+6*‖κ‖)/(1+‖κ‖/3))) := by
  refine ⟨B κ,hHarmonic κ (mem_ball_zero_iff.mpr (by linarith)),hMarked κ hκ,?_⟩
  by_cases hzero : κ=0
  · left
    refine ⟨hzero,by simp only [hzero,hB0],?_⟩
    rw [← hNativeNorm,hzero,hB0,norm_zero]
  · right
    have hk : 0<‖κ‖ := norm_pos_iff.mpr hzero
    have hm := wpNorm_pos_of_nonzero μ input hInput
      (input_faithful_of_norm μ input hInputNorm) hzero
    have allρ : ∀ ρ,1<ρ → ρ*‖κ‖<1 → 0<weightedNorm μ (input κ) ρ ∧
        wpNorm μ (output (B κ))≤growth ρ (wpNorm μ (input κ)) (weightedNorm μ (input κ) ρ) := by
      intro ρ hρ hρκ
      have hmn := (weightedNorm_bounds μ (hInput κ).1 (norm_nonneg κ)
        (hInput κ).2 (by linarith : 0≤ρ) hρκ).1
      have hn := hm.trans_le hmn
      refine ⟨hn,?_⟩
      rw [← hNativeNorm]
      exact line_chart_bound μ input B proj κ hInput hScalar hBHol hB0 hDB0
        (hProjectionBound κ) hUnfolded hρ hρκ hn
    refine ⟨hk,allρ,?_⟩
    obtain ⟨hρ,hρκ,_⟩ := chosen_rho hk hκ
    obtain ⟨hn,hg⟩ := allρ (1/(Real.sqrt 2*‖κ‖)) hρ hρκ
    exact hg.trans (step4 hk hκ (Real.sqrt_nonneg _) hn
      (weightedNorm_chosen μ (hInput κ).1 hk hκ (hInput κ).2).2)
end Bolza.LocalMaximalityWPChart

namespace Bolza.LocalMaximalityWPChart
open Topology MeasureTheory Filter Set Bundle Metric
open LocalMaximalityWPNorm
open scoped Manifold ContDiff UpperHalfPlane ENNReal ComplexConjugate
open GluedCurve CurveAtlas ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts
local notation "P" => 𝓘(ℝ,Plane)
local notation "C" => 𝓘(ℝ,ℂ)
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

def nativeInput (cover : MeasurableFrame.Cover)
    (family : E → ∀ i k,FrameRegularity.Patch i k → ℂ) (η : E) : Space → ℂ :=
  BeltramiEnergy.selected cover (family η)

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

/-- Conditional native reference consumer. All physical Bers/Ahlfors-Weill,
coefficient/target realizations and marked equalities remain named inputs. -/
theorem native_chart_named_inputs
    (family : E → ∀ i k,FrameRegularity.Patch i k → ℂ)
    (hCompatible : ∀ η,BeltramiEnergy.Compatible (family η))
    (cover : MeasurableFrame.Cover) (output : F → Space → ℂ)
    (Harmonic : (Space → ℂ) → Prop) (B : E → F) (proj : E →L[ℂ] F)
    {Marked : Type*} (sourceSurface : E → Marked) (harmonicSurface : F → Marked)
    (hInput : ∀ η,AEStronglyMeasurable (nativeInput cover family η) μ0 ∧
      ∀ᵐ p ∂μ0,‖nativeInput cover family η p‖≤‖η‖)
    (hScalar : ∀ (a : ℂ) (η : E),nativeInput cover family (a • η) =ᵐ[μ0]
      (fun p => a*nativeInput cover family η p))
    (hInputNorm : ∀ η,eLpNorm (nativeInput cover family η) ∞ μ0=ENNReal.ofReal ‖η‖)
    (hNativeNorm : ∀ v,‖v‖=Real.sqrt (∫ p,‖output v p‖^2 ∂dA0))
    (hProjectionHarmonic : ∀ η,Harmonic (output (proj η)))
    (hProjectionOrthogonal : ∀ η v,Harmonic v →
      Integrable (fun p => (nativeInput cover family η p-output (proj η) p)*conj (v p)) μ0 ∧
        (∫ p,(nativeInput cover family η p-output (proj η) p)*conj (v p) ∂μ0)=0)
    (hProjectionBound : ∀ η,‖proj η‖≤wpNorm μ0 (nativeInput cover family η))
    (hBHol : DifferentiableOn ℂ B (ball 0 1)) (hB0 : B 0=0)
    (hDB0 : HasFDerivAt B proj 0)
    (hUnfolded : ∀ η∈ball (0:E) 1,‖B η‖^2≤9*weightedNormSq μ0 (nativeInput cover family η) 1)
    (hHarmonic : ∀ η∈ball (0:E) 1,Harmonic (output (B η)))
    (hMarked : ∀ η,‖η‖<1/3 → harmonicSurface (B η)=sourceSurface η)
    (κ : E) (hκ : ‖κ‖<1/3) :
    ∃ v : F, Harmonic (output v) ∧ harmonicSurface v=sourceSurface κ ∧
      ((κ=0 ∧ v=0 ∧ wpNorm μ0 (output v)=0) ∨
       (0<‖κ‖ ∧
        (∀ ρ,1<ρ → ρ*‖κ‖<1 → 0<weightedNorm μ0 (nativeInput cover family κ) ρ ∧
          wpNorm μ0 (output v)≤growth ρ (wpNorm μ0 (nativeInput cover family κ))
            (weightedNorm μ0 (nativeInput cover family κ) ρ)) ∧
        wpNorm μ0 (output v)≤wpNorm μ0 (nativeInput cover family κ)*(1+6*‖κ‖)/(1+‖κ‖/3))) := by
  letI := native_finite g0 Γ0 h0 pr0 e0 ep0 sm0 hg0
  have hNorm : ∀ v,‖v‖=wpNorm μ0 (output v) := by
    intro v
    calc
      ‖v‖ = Real.sqrt (∫ p,‖output v p‖^2 ∂dA0) := hNativeNorm v
      _ = wpNorm μ0 (output v) := by
        rw [wpNorm,native_wpNormSq g0 Γ0 h0 pr0 e0 ep0 sm0 hg0]
  exact chart_named_inputs μ0 (nativeInput cover family) output Harmonic B proj
    sourceSurface harmonicSurface hInput hScalar hInputNorm hNorm hProjectionHarmonic
    hProjectionOrthogonal hProjectionBound hBHol hB0 hDB0 hUnfolded hHarmonic hMarked κ hκ
end Bolza.LocalMaximalityWPChart

run_cmd do
  for n in [
      ``Bolza.LocalMaximalityWPChart.line,
      ``Bolza.LocalMaximalityWPChart.line_zero,
      ``Bolza.LocalMaximalityWPChart.line_evaluation,
      ``Bolza.LocalMaximalityWPChart.line_derivative,
      ``Bolza.LocalMaximalityWPChart.line_holomorphic,
      ``Bolza.LocalMaximalityWPChart.line_derivative_norm,
      ``Bolza.LocalMaximalityWPChart.scaled_fraction,
      ``Bolza.LocalMaximalityWPChart.scaled_weighted_integral,
      ``Bolza.LocalMaximalityWPChart.square_integral_zero_ae,
      ``Bolza.LocalMaximalityWPChart.line_input_mem_ball,
      ``Bolza.LocalMaximalityWPChart.line_norm_bound,
      ``Bolza.LocalMaximalityWPChart.line_chart_bound,
      ``Bolza.LocalMaximalityWPChart.wpNorm_pos_of_nonzero,
      ``Bolza.LocalMaximalityWPChart.input_faithful_of_norm,
      ``Bolza.LocalMaximalityWPChart.chart_named_inputs,
      ``Bolza.LocalMaximalityWPChart.nativeInput,
      ``Bolza.LocalMaximalityWPChart.native_chart_named_inputs] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in value"

#print Bolza.LocalMaximalityWPChart.line
#print axioms Bolza.LocalMaximalityWPChart.line
#print Bolza.LocalMaximalityWPChart.line_zero
#print axioms Bolza.LocalMaximalityWPChart.line_zero
#print Bolza.LocalMaximalityWPChart.line_evaluation
#print axioms Bolza.LocalMaximalityWPChart.line_evaluation
#print Bolza.LocalMaximalityWPChart.line_derivative
#print axioms Bolza.LocalMaximalityWPChart.line_derivative
#print Bolza.LocalMaximalityWPChart.line_holomorphic
#print axioms Bolza.LocalMaximalityWPChart.line_holomorphic
#print Bolza.LocalMaximalityWPChart.line_derivative_norm
#print axioms Bolza.LocalMaximalityWPChart.line_derivative_norm
#print Bolza.LocalMaximalityWPChart.scaled_fraction
#print axioms Bolza.LocalMaximalityWPChart.scaled_fraction
#print Bolza.LocalMaximalityWPChart.scaled_weighted_integral
#print axioms Bolza.LocalMaximalityWPChart.scaled_weighted_integral
#print Bolza.LocalMaximalityWPChart.square_integral_zero_ae
#print axioms Bolza.LocalMaximalityWPChart.square_integral_zero_ae
#print Bolza.LocalMaximalityWPChart.line_input_mem_ball
#print axioms Bolza.LocalMaximalityWPChart.line_input_mem_ball
#print Bolza.LocalMaximalityWPChart.line_norm_bound
#print axioms Bolza.LocalMaximalityWPChart.line_norm_bound
#print Bolza.LocalMaximalityWPChart.line_chart_bound
#print axioms Bolza.LocalMaximalityWPChart.line_chart_bound
#print Bolza.LocalMaximalityWPChart.wpNorm_pos_of_nonzero
#print axioms Bolza.LocalMaximalityWPChart.wpNorm_pos_of_nonzero
#print Bolza.LocalMaximalityWPChart.input_faithful_of_norm
#print axioms Bolza.LocalMaximalityWPChart.input_faithful_of_norm
#print Bolza.LocalMaximalityWPChart.chart_named_inputs
#print axioms Bolza.LocalMaximalityWPChart.chart_named_inputs
#print Bolza.LocalMaximalityWPChart.nativeInput
#print axioms Bolza.LocalMaximalityWPChart.nativeInput
#print Bolza.LocalMaximalityWPChart.native_chart_named_inputs
#print axioms Bolza.LocalMaximalityWPChart.native_chart_named_inputs
