/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Mathlib.Analysis.Complex.MeanValue
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Complex Metric Set MeasureTheory Real
open scoped Real ENNReal
namespace Bolza.WPDiskMeanValue

theorem circle_mean {q : ℂ → ℂ} (hq : DifferentiableOn ℂ q (ball 0 1))
    {r : ℝ} (hr : 0≤r) (hr1 : r<1) : circleAverage q 0 r=q 0 := by
  have hd : DiffContOnCl ℂ q (ball 0 |r|) :=
    hq.diffContOnCl_ball (closedBall_subset_ball (by simpa only [abs_of_nonneg hr] using hr1))
  exact hd.circleAverage

theorem circle_square_bound {q : ℂ → ℂ} (hq : DifferentiableOn ℂ q (ball 0 1))
    {r : ℝ} (hr : 0≤r) (hr1 : r<1) :
    ‖q 0‖^2 ≤ circleAverage (fun z => ‖q z‖^2) 0 r := by
  have hm := circle_mean (hq.pow 2) hr hr1
  have hn := norm_circleAverage_le_circleAverage_norm (f := fun z => q z^2) (c := 0) (R := r)
  change circleAverage (fun z => q z^2) 0 r=(q 0)^2 at hm
  rw [hm] at hn
  simpa only [norm_pow] using hn

theorem radial_integral (R : ℝ) :
    (∫ r in (0:ℝ)..R,r*(1-r^2)^2)=(1-(1-R^2)^3)/6 := by
  have he : (fun r : ℝ => r*(1-r^2)^2) = (fun r => r-2*r^3+r^5) := by funext r; ring
  rw [he,intervalIntegral.integral_add,intervalIntegral.integral_sub]
  · simp [intervalIntegral.integral_const_mul]
    <;> ring
  all_goals (apply Continuous.intervalIntegrable; fun_prop)

end Bolza.WPDiskMeanValue
namespace Bolza.WPDiskMeanValue

theorem polar_circle (r θ : ℝ) : Complex.polarCoord.symm (r,θ)=circleMap 0 r θ := by
  simp only [Complex.polarCoord_symm_apply,circleMap_zero,Complex.exp_ofReal_mul_I]

theorem angular_integral (f : ℂ → ℝ) (r : ℝ) :
    (∫ θ in Ioo (-π) π,f (circleMap 0 r θ))=2*π*circleAverage f 0 r := by
  have hp : Function.Periodic (fun θ => f (circleMap 0 r θ)) (2*π) :=
    fun θ => congrArg f (periodic_circleMap 0 r θ)
  have he := Function.Periodic.intervalIntegral_add_eq hp (-π) 0
  have hend : -π+2*π=π := by ring
  simp only [hend,zero_add] at he
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),he]
  simp only [circleAverage,smul_eq_mul]
  field_simp

theorem polar_integrable {f : ℂ → ℝ} {R : ℝ}
    (hf : ContinuousOn f (closedBall 0 R)) :
    IntegrableOn (fun p : ℝ×ℝ => p.1*f (circleMap 0 p.1 p.2))
      (Ioo 0 R ×ˢ Ioo (-π) π) (volume.prod volume) := by
  have hmap : MapsTo (fun p : ℝ×ℝ => circleMap 0 p.1 p.2)
      (Icc 0 R ×ˢ Icc (-π) π) (closedBall 0 R) := by
    intro p hp
    rw [mem_closedBall_zero_iff,norm_circleMap_zero,abs_of_nonneg hp.1.1]
    exact hp.1.2
  have hc : ContinuousOn (fun p : ℝ×ℝ => p.1*f (circleMap 0 p.1 p.2))
      (Icc 0 R ×ˢ Icc (-π) π) :=
    continuous_fst.continuousOn.mul (hf.comp circleMap.continuous.continuousOn hmap)
  exact (ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc) hc).mono_set
    (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)

theorem disk_polar {f : ℂ → ℝ} {R : ℝ} (hf : ContinuousOn f (closedBall 0 R)) :
    (∫ z in ball (0:ℂ) R,f z)=∫ r in Ioo (0:ℝ) R,r*(2*π*circleAverage f 0 r) := by
  let F : ℝ×ℝ → ℝ := fun p => p.1*f (circleMap 0 p.1 p.2)
  have he := Complex.integral_comp_polarCoord_symm ((ball (0:ℂ) R).indicator f)
  change (∫ p in Ioi (0:ℝ) ×ˢ Ioo (-π) π, p.1 • (ball (0:ℂ) R).indicator f (Complex.polarCoord.symm p)) = _ at he
  have hrestrict :
      (∫ p in Ioi (0:ℝ) ×ˢ Ioo (-π) π,
        p.1 • (ball (0:ℂ) R).indicator f (Complex.polarCoord.symm p)) =
      ∫ p in Ioo (0:ℝ) R ×ˢ Ioo (-π) π,F p := by
    calc
      _ = ∫ p in Ioi (0:ℝ) ×ˢ Ioo (-π) π,(Iio R ×ˢ (univ : Set ℝ)).indicator F p := by
        apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
        intro p hp
        change p.1 • (ball (0:ℂ) R).indicator f (Complex.polarCoord.symm p) =
          (Iio R ×ˢ (univ:Set ℝ)).indicator F p
        have hp0 : 0<p.1 := by simpa only [mem_Ioi] using hp.1
        have hb : Complex.polarCoord.symm p∈ball (0:ℂ) R ↔ p.1<R := by
          rw [mem_ball_zero_iff,Complex.norm_polarCoord_symm,abs_of_pos hp0]
        by_cases hpr : p.1<R
        · rw [Set.indicator_of_mem (hb.mpr hpr),
            Set.indicator_of_mem (show p∈Iio R ×ˢ (univ:Set ℝ) from ⟨hpr,mem_univ _⟩)]
          change p.1*f (Complex.polarCoord.symm p)=p.1*f (circleMap 0 p.1 p.2)
          rw [polar_circle p.1 p.2]
        · rw [Set.indicator_of_notMem (fun h => hpr (hb.mp h)),
            Set.indicator_of_notMem (show p∉Iio R ×ˢ (univ:Set ℝ) from fun h => hpr h.1)]
          simp
      _ = _ := by
        rw [setIntegral_indicator (measurableSet_Iio.prod MeasurableSet.univ)]
        have hs : (Ioi (0:ℝ) ×ˢ Ioo (-π) π) ∩ (Iio R ×ˢ (univ:Set ℝ)) =
            Ioo (0:ℝ) R ×ˢ Ioo (-π) π := by
          ext p
          constructor
          · intro hp; exact ⟨⟨hp.1.1,hp.2.1⟩,hp.1.2⟩
          · intro hp; exact ⟨⟨hp.1.1,hp.2⟩,⟨hp.1.2,mem_univ _⟩⟩
        rw [hs]
  have hball : (∫ z,(ball (0:ℂ) R).indicator f z)=∫ z in ball (0:ℂ) R,f z :=
    integral_indicator measurableSet_ball
  rw [hball,hrestrict] at he
  rw [← he,Measure.volume_eq_prod,setIntegral_prod F (polar_integrable hf)]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro r hr
  simp only [F,integral_const_mul,angular_integral,mul_assoc]
end Bolza.WPDiskMeanValue
namespace Bolza.WPDiskMeanValue

theorem weighted_continuous {q : ℂ → ℂ} (hq : DifferentiableOn ℂ q (ball 0 1))
    {R : ℝ} (hR : R<1) :
    ContinuousOn (fun z => ‖q z‖^2*(1-‖z‖^2)^2) (closedBall (0:ℂ) R) := by
  have hc := hq.continuousOn.mono (closedBall_subset_ball hR)
  exact (hc.norm.pow 2).mul ((continuousOn_const.sub (continuous_norm.continuousOn.pow 2)).pow 2)

theorem weighted_integrable {q : ℂ → ℂ} (hq : DifferentiableOn ℂ q (ball 0 1))
    {R : ℝ} (hR : R<1) :
    IntegrableOn (fun z => ‖q z‖^2*(1-‖z‖^2)^2) (ball (0:ℂ) R) :=
  (ContinuousOn.integrableOn_compact (isCompact_closedBall 0 R) (weighted_continuous hq hR)).mono_set ball_subset_closedBall

theorem weighted_circle (q : ℂ → ℂ) (r : ℝ) :
    circleAverage (fun z => ‖q z‖^2*(1-‖z‖^2)^2) 0 r =
      (1-r^2)^2*circleAverage (fun z => ‖q z‖^2) 0 r := by
  calc
    _ = circleAverage (fun z => (1-r^2)^2*‖q z‖^2) 0 r := by
      apply circleAverage_congr_sphere
      intro z hz
      have hz' : ‖z‖=|r| := mem_sphere_zero_iff_norm.mp hz
      change ‖q z‖^2*(1-‖z‖^2)^2=(1-r^2)^2*‖q z‖^2
      rw [hz',sq_abs]
      ring
    _ = _ := by
      change circleAverage (fun z => ((1-r^2)^2:ℝ) • ‖q z‖^2) 0 r =
        (1-r^2)^2 • circleAverage (fun z => ‖q z‖^2) 0 r
      exact circleAverage_fun_smul

theorem radial_average_continuous {f : ℂ → ℝ} {R : ℝ}
    (hf : ContinuousOn f (closedBall (0:ℂ) R)) :
    ContinuousOn (circleAverage f 0) (Icc 0 R) := by
  apply ContinuousOn.circleAverage (s := Icc 0 R) _ (fun r hr => hr.1)
  apply hf.mono
  intro z hz
  rw [mem_closedBall_zero_iff]
  simpa only [sub_zero] using hz.2

theorem weighted_area_bound {q : ℂ → ℂ} (hq : DifferentiableOn ℂ q (ball 0 1))
    {R : ℝ} (hR0 : 0≤R) (hR1 : R<1) :
    (π/3)*(1-(1-R^2)^3)*‖q 0‖^2 ≤
      ∫ z in ball (0:ℂ) R,‖q z‖^2*(1-‖z‖^2)^2 := by
  let f : ℂ → ℝ := fun z => ‖q z‖^2*(1-‖z‖^2)^2
  have hf : ContinuousOn f (closedBall 0 R) := weighted_continuous hq hR1
  have hiupper : IntegrableOn (fun r => r*(2*π*circleAverage f 0 r)) (Ioo 0 R) :=
    (ContinuousOn.integrableOn_compact isCompact_Icc
      (continuousOn_id.mul (continuousOn_const.mul (radial_average_continuous hf)))).mono_set Ioo_subset_Icc_self
  have hclower : Continuous (fun r : ℝ => r*(2*π*((1-r^2)^2*‖q 0‖^2))) := by fun_prop
  have hilower : IntegrableOn (fun r : ℝ => r*(2*π*((1-r^2)^2*‖q 0‖^2))) (Ioo 0 R) :=
    hclower.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hmono : (∫ r in Ioo (0:ℝ) R,r*(2*π*((1-r^2)^2*‖q 0‖^2))) ≤
      ∫ r in Ioo (0:ℝ) R,r*(2*π*circleAverage f 0 r) := by
    apply setIntegral_mono_on hilower hiupper measurableSet_Ioo
    intro r hr
    have hm := circle_square_bound hq hr.1.le (hr.2.trans hR1)
    have hw : 0≤r*(2*π*(1-r^2)^2) :=
      mul_nonneg hr.1.le (mul_nonneg (by positivity : (0:ℝ)≤2*π) (sq_nonneg _))
    have H := mul_le_mul_of_nonneg_left hm hw
    change _≤r*(2*π*circleAverage (fun z => ‖q z‖^2*(1-‖z‖^2)^2) 0 r)
    rw [weighted_circle]
    nlinarith only [H]
  have heval : (∫ r in Ioo (0:ℝ) R,r*(2*π*((1-r^2)^2*‖q 0‖^2)))=
      (π/3)*(1-(1-R^2)^3)*‖q 0‖^2 := by
    have he : (fun r : ℝ => r*(2*π*((1-r^2)^2*‖q 0‖^2)))=
        (fun r => (2*π*‖q 0‖^2)*(r*(1-r^2)^2)) := by funext r; ring
    rw [he,integral_const_mul,← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hR0,radial_integral]
    ring
  rw [heval] at hmono
  exact hmono.trans_eq (disk_polar hf).symm

end Bolza.WPDiskMeanValue
namespace Bolza.WPDiskMeanValue
open scoped ComplexConjugate

def density (z : ℂ) : ℝ := 4/(1-‖z‖^2)^2

def coefficient (q : ℂ → ℂ) (z : ℂ) : ℂ := conj (q z)*(((1-‖z‖^2)^2/4:ℝ):ℂ)

def diskWPSq (q : ℂ → ℂ) (R : ℝ) : ℝ :=
  ∫ z in ball (0:ℂ) R,‖coefficient q z‖^2*density z

def evaluationMass (R : ℝ) : ℝ := (4*π/3)*(1-(1-R^2)^3)

theorem density_identity (q : ℂ → ℂ) (z : ℂ) :
    ‖coefficient q z‖^2*density z=(1/4)*‖q z‖^2*(1-‖z‖^2)^2 := by
  unfold coefficient density
  rw [norm_mul,norm_conj,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (sq_nonneg _) (by norm_num : (0:ℝ)≤4))]
  by_cases hw : (1-‖z‖^2)^2=0
  · simp [hw]
  · field_simp
    <;> ring

theorem coefficient_zero (q : ℂ → ℂ) : coefficient q 0=conj (q 0)/4 := by
  simp [coefficient,div_eq_mul_inv]

theorem norm_coefficient_zero (q : ℂ → ℂ) : ‖coefficient q 0‖^2=‖q 0‖^2/16 := by
  rw [coefficient_zero]
  norm_num [norm_div,div_pow]

theorem diskWPSq_eq (q : ℂ → ℂ) (R : ℝ) :
    diskWPSq q R=(1/4)*∫ z in ball (0:ℂ) R,‖q z‖^2*(1-‖z‖^2)^2 := by
  simp only [diskWPSq,density_identity,mul_assoc,integral_const_mul]

theorem disk_integrable {q : ℂ → ℂ} (hq : DifferentiableOn ℂ q (ball 0 1))
    {R : ℝ} (hR : R<1) :
    IntegrableOn (fun z => ‖coefficient q z‖^2*density z) (ball (0:ℂ) R) := by
  simp only [density_identity,mul_assoc]
  exact (weighted_integrable hq hR).const_mul (1/4)

theorem disk_evaluation {q : ℂ → ℂ} (hq : DifferentiableOn ℂ q (ball 0 1))
    {R : ℝ} (hR0 : 0≤R) (hR1 : R<1) :
    evaluationMass R*‖coefficient q 0‖^2 ≤ diskWPSq q R := by
  rw [diskWPSq_eq,norm_coefficient_zero]
  have h := mul_le_mul_of_nonneg_left (weighted_area_bound hq hR0 hR1)
    (by norm_num : (0:ℝ)≤1/4)
  convert h using 1 <;> unfold evaluationMass <;> ring

theorem zero_radius (q : ℂ → ℂ) : evaluationMass 0=0 ∧ diskWPSq q 0=0 := by
  simp [evaluationMass,diskWPSq]

end Bolza.WPDiskMeanValue
namespace Bolza.WPDiskMeanValue

theorem evaluationMass_pos {R : ℝ} (hR0 : 0<R) (hR1 : R<1) : 0<evaluationMass R := by
  have hsq : 0<R^2 := sq_pos_of_pos hR0
  have hsq1 : R^2<1 := by nlinarith
  have hp : (1-R^2)^3<1 := pow_lt_one₀ (by linarith : (0:ℝ)≤1-R^2) (by linarith) (by decide)
  exact mul_pos (by positivity : (0:ℝ)<4*π/3) (by linarith)

theorem constant_square (a : ℂ) {R : ℝ} (hR0 : 0≤R) :
    diskWPSq (fun _ => a) R=evaluationMass R*(‖a‖^2/16) := by
  have hf : ContinuousOn (fun z : ℂ => ‖a‖^2*(1-‖z‖^2)^2) (closedBall 0 R) := by fun_prop
  have hp := disk_polar hf
  have hc : ∀ r : ℝ,circleAverage (fun z : ℂ => ‖a‖^2*(1-‖z‖^2)^2) 0 r =
      (1-r^2)^2*‖a‖^2 := by
    intro r
    simpa only [circleAverage_const] using weighted_circle (fun _ => a) r
  simp_rw [hc] at hp
  have he : (fun r : ℝ => r*(2*π*((1-r^2)^2*‖a‖^2)))=
      (fun r => (2*π*‖a‖^2)*(r*(1-r^2)^2)) := by funext r; ring
  conv_rhs at hp =>
    rw [he,integral_const_mul,← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hR0,radial_integral]
  rw [diskWPSq_eq,hp]
  unfold evaluationMass
  ring
end Bolza.WPDiskMeanValue

run_cmd do
  for n in [
      ``Bolza.WPDiskMeanValue.circle_mean,
      ``Bolza.WPDiskMeanValue.circle_square_bound,
      ``Bolza.WPDiskMeanValue.radial_integral,
      ``Bolza.WPDiskMeanValue.polar_circle,
      ``Bolza.WPDiskMeanValue.angular_integral,
      ``Bolza.WPDiskMeanValue.polar_integrable,
      ``Bolza.WPDiskMeanValue.disk_polar,
      ``Bolza.WPDiskMeanValue.weighted_continuous,
      ``Bolza.WPDiskMeanValue.weighted_integrable,
      ``Bolza.WPDiskMeanValue.weighted_circle,
      ``Bolza.WPDiskMeanValue.radial_average_continuous,
      ``Bolza.WPDiskMeanValue.weighted_area_bound,
      ``Bolza.WPDiskMeanValue.density,
      ``Bolza.WPDiskMeanValue.coefficient,
      ``Bolza.WPDiskMeanValue.diskWPSq,
      ``Bolza.WPDiskMeanValue.evaluationMass,
      ``Bolza.WPDiskMeanValue.density_identity,
      ``Bolza.WPDiskMeanValue.coefficient_zero,
      ``Bolza.WPDiskMeanValue.norm_coefficient_zero,
      ``Bolza.WPDiskMeanValue.diskWPSq_eq,
      ``Bolza.WPDiskMeanValue.disk_integrable,
      ``Bolza.WPDiskMeanValue.disk_evaluation,
      ``Bolza.WPDiskMeanValue.zero_radius,
      ``Bolza.WPDiskMeanValue.evaluationMass_pos,
      ``Bolza.WPDiskMeanValue.constant_square] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in value"

#print Bolza.WPDiskMeanValue.circle_mean
#print axioms Bolza.WPDiskMeanValue.circle_mean
#print Bolza.WPDiskMeanValue.circle_square_bound
#print axioms Bolza.WPDiskMeanValue.circle_square_bound
#print Bolza.WPDiskMeanValue.radial_integral
#print axioms Bolza.WPDiskMeanValue.radial_integral
#print Bolza.WPDiskMeanValue.polar_circle
#print axioms Bolza.WPDiskMeanValue.polar_circle
#print Bolza.WPDiskMeanValue.angular_integral
#print axioms Bolza.WPDiskMeanValue.angular_integral
#print Bolza.WPDiskMeanValue.polar_integrable
#print axioms Bolza.WPDiskMeanValue.polar_integrable
#print Bolza.WPDiskMeanValue.disk_polar
#print axioms Bolza.WPDiskMeanValue.disk_polar
#print Bolza.WPDiskMeanValue.weighted_continuous
#print axioms Bolza.WPDiskMeanValue.weighted_continuous
#print Bolza.WPDiskMeanValue.weighted_integrable
#print axioms Bolza.WPDiskMeanValue.weighted_integrable
#print Bolza.WPDiskMeanValue.weighted_circle
#print axioms Bolza.WPDiskMeanValue.weighted_circle
#print Bolza.WPDiskMeanValue.radial_average_continuous
#print axioms Bolza.WPDiskMeanValue.radial_average_continuous
#print Bolza.WPDiskMeanValue.weighted_area_bound
#print axioms Bolza.WPDiskMeanValue.weighted_area_bound
#print Bolza.WPDiskMeanValue.density
#print axioms Bolza.WPDiskMeanValue.density
#print Bolza.WPDiskMeanValue.coefficient
#print axioms Bolza.WPDiskMeanValue.coefficient
#print Bolza.WPDiskMeanValue.diskWPSq
#print axioms Bolza.WPDiskMeanValue.diskWPSq
#print Bolza.WPDiskMeanValue.evaluationMass
#print axioms Bolza.WPDiskMeanValue.evaluationMass
#print Bolza.WPDiskMeanValue.density_identity
#print axioms Bolza.WPDiskMeanValue.density_identity
#print Bolza.WPDiskMeanValue.coefficient_zero
#print axioms Bolza.WPDiskMeanValue.coefficient_zero
#print Bolza.WPDiskMeanValue.norm_coefficient_zero
#print axioms Bolza.WPDiskMeanValue.norm_coefficient_zero
#print Bolza.WPDiskMeanValue.diskWPSq_eq
#print axioms Bolza.WPDiskMeanValue.diskWPSq_eq
#print Bolza.WPDiskMeanValue.disk_integrable
#print axioms Bolza.WPDiskMeanValue.disk_integrable
#print Bolza.WPDiskMeanValue.disk_evaluation
#print axioms Bolza.WPDiskMeanValue.disk_evaluation
#print Bolza.WPDiskMeanValue.zero_radius
#print axioms Bolza.WPDiskMeanValue.zero_radius
#print Bolza.WPDiskMeanValue.evaluationMass_pos
#print axioms Bolza.WPDiskMeanValue.evaluationMass_pos
#print Bolza.WPDiskMeanValue.constant_square
#print axioms Bolza.WPDiskMeanValue.constant_square
