/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.AbelInversionTest
import Bolza.SpectralTrace.TwistedKernel
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The overlap step of the surface count. If every motion except the identity moves each point by at least
`s`, and the radial profile vanishes from the radius `r` on, and `2 * r ≤ s`, then at most one term of the
twisted kernel is nonzero. The row energy over a fundamental domain is then the identity term, and for the
half kernel of the triangular test it has an elementary bound at every scale `d`. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.OverlapStep

open MeasureTheory Set
open TwistedKernel (kernel summand)
open scoped ENNReal

section Kernel

variable {Γ X ι : Type*} [Group Γ] [MetricSpace X] [MulAction Γ X] [Fintype ι] [DecidableEq ι]

/-- The overlap step: two different motions cannot both bring `w` into the ball of radius `r` about `z`. -/
theorem motion_unique [IsIsometricSMul Γ X] {r s : ℝ} (hrs : 2 * r ≤ s)
    (hdisp : ∀ γ : Γ, γ ≠ 1 → ∀ x : X, s ≤ dist x (γ • x)) {z w : X} {γ γ' : Γ}
    (h : dist z (γ • w) < r) (h' : dist z (γ' • w) < r) : γ' = γ := by
  by_contra hne
  have h1 : γ⁻¹ * γ' ≠ 1 := fun he => hne (inv_mul_eq_one.mp he).symm
  have h2 := hdisp _ h1 w
  have h3 : dist w ((γ⁻¹ * γ') • w) = dist (γ • w) (γ' • w) := by
    rw [← dist_smul γ w, smul_smul, mul_inv_cancel_left]
  have h4 := dist_triangle_left (γ • w) (γ' • w) z
  linarith

theorem unitary_energy (U : Matrix.unitaryGroup ι ℂ) : ∑ i, ∑ j, ‖U.val i j‖ ^ 2 = Fintype.card ι := by
  have h : ∀ i, ∑ j, ‖U.val i j‖ ^ 2 = 1 := by
    intro i
    have h1 := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp U.2) i) i
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
    have h2 : ((∑ j, ‖U.val i j‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [← h1]
      push_cast
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.star_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      rfl
    exact_mod_cast h2
  simp [h]

/-- At most one term: the pointwise energy of the kernel is the sum over the group of the profile. -/
theorem kernel_energy [IsIsometricSMul Γ X] {r s : ℝ} (hrs : 2 * r ≤ s)
    (hdisp : ∀ γ : Γ, γ ≠ 1 → ∀ x : X, s ≤ dist x (γ • x))
    (χ : Γ →* Matrix.unitaryGroup ι ℂ) {φ : ℝ → ℂ} (hφ : ∀ t, r ≤ t → φ t = 0) (z w : X) :
    ENNReal.ofReal (∑ i, ∑ j, ‖kernel χ φ z w i j‖ ^ 2) =
      Fintype.card ι * ∑' γ : Γ, ENNReal.ofReal (‖φ (dist z (γ • w))‖ ^ 2) := by
  by_cases h : ∃ γ : Γ, dist z (γ • w) < r
  · obtain ⟨γ, hγ⟩ := h
    have h0 : ∀ γ' : Γ, γ' ≠ γ → φ (dist z (γ' • w)) = 0 := fun γ' hne =>
      hφ _ (le_of_not_gt fun h' => hne (motion_unique hrs hdisp hγ h'))
    have hk : kernel χ φ z w = summand χ φ z w γ :=
      finsum_eq_single _ γ fun γ' hne => by rw [summand, h0 γ' hne, zero_smul]
    rw [hk, tsum_eq_single γ fun γ' hne => by rw [h0 γ' hne]; simp]
    have he : ∑ i, ∑ j, ‖summand χ φ z w γ i j‖ ^ 2 = Fintype.card ι * ‖φ (dist z (γ • w))‖ ^ 2 := by
      rw [← unitary_energy (χ γ), Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [summand, Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow, mul_comm]
    rw [he, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  · have h0 : ∀ γ : Γ, φ (dist z (γ • w)) = 0 := fun γ => hφ _ (le_of_not_gt fun h' => h ⟨γ, h'⟩)
    simp [kernel, summand, h0]

theorem integral_le_of_lintegral_le {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {g : Y → ℝ} (hg : ∀ y, 0 ≤ g y)
    {C : ℝ} (hC : 0 ≤ C) (h : ∫⁻ y, ENNReal.ofReal (g y) ∂ν ≤ ENNReal.ofReal C) : ∫ y, g y ∂ν ≤ C := by
  by_cases hi : Integrable g ν
  · rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hg)] at h
    exact (ENNReal.ofReal_le_ofReal_iff hC).mp h
  · rw [integral_undef hi]
    exact hC

variable [MeasurableSpace X] [BorelSpace X] [Countable Γ]

set_option maxHeartbeats 1000000 in
/-- The right side of `finite_transform_sum_le` is at most degree times area times the energy of the profile. -/
theorem row_energy_le [IsIsometricSMul Γ X] {μ : Measure X} [SMulInvariantMeasure Γ X μ] {F : Set X}
    (hF : IsFundamentalDomain Γ F μ) (hfin : μ F < ∞) {r s : ℝ} (hrs : 2 * r ≤ s)
    (hdisp : ∀ γ : Γ, γ ≠ 1 → ∀ x : X, s ≤ dist x (γ • x))
    (χ : Γ →* Matrix.unitaryGroup ι ℂ) {φ : ℝ → ℂ} (hm : Measurable φ) (hφ : ∀ t, r ≤ t → φ t = 0)
    {I : ℝ} (hI0 : 0 ≤ I) (hI : ∀ z : X, ∫⁻ w, ENNReal.ofReal (‖φ (dist z w)‖ ^ 2) ∂μ ≤ ENNReal.ofReal I) :
    (∫ z in F, ∫ w in F, ∑ i, ∑ j, ‖kernel χ φ z w i j‖ ^ 2 ∂μ ∂μ) ≤ Fintype.card ι * I * μ.real F := by
  have h0 : ∀ z w : X, 0 ≤ ∑ i, ∑ j, ‖kernel χ φ z w i j‖ ^ 2 := fun z w => by positivity
  have hrow : ∀ z : X, (∫ w in F, ∑ i, ∑ j, ‖kernel χ φ z w i j‖ ^ 2 ∂μ) ≤ Fintype.card ι * I := by
    intro z
    refine integral_le_of_lintegral_le (h0 z) (by positivity) ?_
    have hg : Measurable fun w : X => ENNReal.ofReal (‖φ (dist z w)‖ ^ 2) :=
      ((hm.comp (continuous_const.dist continuous_id).measurable).norm.pow_const 2).ennreal_ofReal
    have hg' : ∀ γ : Γ, AEMeasurable (fun w : X => ENNReal.ofReal (‖φ (dist z (γ • w))‖ ^ 2)) (μ.restrict F) :=
      fun γ => (hg.comp (measurable_const_smul γ)).aemeasurable
    simp only [kernel_energy hrs hdisp χ hφ]
    rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _), lintegral_tsum hg',
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    rw [← hF.lintegral_eq_tsum'' (fun w => ENNReal.ofReal (‖φ (dist z w)‖ ^ 2))]
    exact mul_le_mul_of_nonneg_left (hI z) zero_le
  have h := norm_setIntegral_le_of_norm_le_const (μ := μ) (s := F)
    (f := fun z => ∫ w in F, ∑ i, ∑ j, ‖kernel χ φ z w i j‖ ^ 2 ∂μ) hfin
    (fun z _ => by rw [Real.norm_of_nonneg (integral_nonneg (h0 z))]; exact hrow z)
  exact (le_abs_self _).trans h

end Kernel

section Radial

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

theorem lintegral_sinh {b : ℝ} (hb : 0 ≤ b) :
    ∫⁻ t in Ioo 0 b, ENNReal.ofReal (2 * Real.pi * Real.sinh t) = ENNReal.ofReal (2 * Real.pi * (Real.cosh b - 1)) := by
  have hc : Continuous fun t : ℝ => 2 * Real.pi * Real.sinh t := continuous_const.mul Real.continuous_sinh
  have hi : IntegrableOn (fun t : ℝ => 2 * Real.pi * Real.sinh t) (Ioo 0 b) :=
    (hc.integrableOn_Icc (a := 0) (b := b)).mono_set Ioo_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hi, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hb, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => Real.hasDerivAt_cosh t)
      (Real.continuous_sinh.intervalIntegrable _ _), Real.cosh_zero]
  refine (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun t ht => ?_)
  have := Real.sinh_nonneg_iff.mpr ht.1.le
  change 0 ≤ 2 * Real.pi * Real.sinh t
  positivity

/-- Polar integration from the area of the balls (`HyperbolicPolarIntegral.disk_area` of the project). -/
theorem lintegral_radial {μ : Measure X}
    (harea : ∀ (z : X) (r : ℝ), 0 ≤ r → μ.real (Metric.ball z r) = 2 * Real.pi * (Real.cosh r - 1))
    (z : X) {R : ℝ} (hR : 0 < R) {g : ℝ → ℝ≥0∞} (hg : Measurable g) (h0 : ∀ t, R ≤ t → g t = 0) :
    ∫⁻ w, g (dist z w) ∂μ = ∫⁻ t in Ioo 0 R, ENNReal.ofReal (2 * Real.pi * Real.sinh t) * g t := by
  have hd : Measurable fun w : X => dist z w := (continuous_const.dist continuous_id).measurable
  have hs : Measurable fun t : ℝ => ENNReal.ofReal (2 * Real.pi * Real.sinh t) :=
    (measurable_const.mul Real.continuous_sinh.measurable).ennreal_ofReal
  have hball : ∀ b, 0 < b → μ (Metric.ball z b) = ENNReal.ofReal (2 * Real.pi * (Real.cosh b - 1)) := by
    intro b hb
    have h1 := harea z b hb.le
    have h2 : 0 < 2 * Real.pi * (Real.cosh b - 1) :=
      mul_pos (by positivity) (sub_pos.mpr (Real.one_lt_cosh.mpr hb.ne'))
    have h3 : μ (Metric.ball z b) ≠ ∞ := by
      intro h
      rw [measureReal_def, h, ENNReal.toReal_top] at h1
      exact h2.ne h1
    rw [← h1, measureReal_def, ENNReal.ofReal_toReal h3]
  let ν : Measure ℝ := (μ.map fun w => dist z w).restrict (Iio R)
  let ρ : Measure ℝ := (volume.restrict (Ioo 0 R)).withDensity fun t => ENNReal.ofReal (2 * Real.pi * Real.sinh t)
  have hν : ∀ a, ν (Iio a) = μ (Metric.ball z (min a R)) := by
    intro a
    rw [Measure.restrict_apply measurableSet_Iio, Iio_inter_Iio, Measure.map_apply hd measurableSet_Iio]
    congr 1
    ext w
    rw [Metric.mem_ball, dist_comm]
    rfl
  have hρ : ∀ a, ρ (Iio a) = μ (Metric.ball z (min a R)) := by
    intro a
    rw [withDensity_apply _ measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
    have hset : Iio a ∩ Ioo 0 R = Ioo 0 (min a R) := by
      ext t
      simp only [mem_inter_iff, mem_Iio, mem_Ioo, lt_min_iff]
      tauto
    rw [hset]
    rcases le_or_gt (min a R) 0 with h | h
    · rw [Ioo_eq_empty (not_lt.mpr h), Metric.ball_eq_empty.mpr h]
      simp
    · rw [lintegral_sinh h.le, hball _ h]
  have hνu : ν univ = μ (Metric.ball z R) := by
    have := hν R
    rw [min_self, Measure.restrict_apply measurableSet_Iio, inter_self] at this
    rw [Measure.restrict_apply_univ, this]
  have hρu : ρ univ = μ (Metric.ball z R) := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_sinh hR.le, hball _ hR]
  have : IsFiniteMeasure ν := ⟨by rw [hνu, hball _ hR]; exact ENNReal.ofReal_lt_top⟩
  have he : ν = ρ := by
    refine ext_of_generate_finite (range Iio) ?_ isPiSystem_Iio ?_ (hνu.trans hρu.symm)
    · rw [← borel_eq_generateFrom_Iio]
      exact BorelSpace.measurable_eq
    · rintro _ ⟨a, rfl⟩
      rw [hν, hρ]
  have h1 : ∫⁻ w, g (dist z w) ∂μ = ∫⁻ t, g t ∂ν := by
    rw [← lintegral_map hg hd, ← lintegral_indicator measurableSet_Iio]
    refine lintegral_congr fun t => ?_
    by_cases ht : t < R
    · rw [indicator_of_mem (mem_Iio.mpr ht)]
    · rw [indicator_of_notMem (by simpa using ht), h0 t (not_lt.mp ht)]
  rw [h1, he, lintegral_withDensity_eq_lintegral_mul _ hs hg]
  rfl

end Radial

section Profile

theorem sinh_div_mono {s x : ℝ} (hs : 0 < s) (hx : s ≤ x) : x * Real.sinh s ≤ s * Real.sinh x := by
  have hd : ∀ y : ℝ, HasDerivAt (fun y => s * Real.sinh y - y * Real.sinh s) (s * Real.cosh y - 1 * Real.sinh s) y :=
    fun y => ((Real.hasDerivAt_sinh y).const_mul s).sub ((hasDerivAt_id y).mul_const _)
  have h0 : ∀ y : ℝ, HasDerivAt (fun y => y * Real.cosh y - Real.sinh y) (y * Real.sinh y) y := fun y => by
    have := ((hasDerivAt_id y).mul (Real.hasDerivAt_cosh y)).sub (Real.hasDerivAt_sinh y)
    refine this.congr_deriv ?_
    simp only [id]
    ring
  have h1 : Real.sinh s ≤ s * Real.cosh s := by
    have hm : MonotoneOn (fun y => y * Real.cosh y - Real.sinh y) (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun y _ => (h0 y).continuousAt.continuousWithinAt)
        (fun y _ => (h0 y).differentiableAt.differentiableWithinAt) fun y hy => by
          rw [interior_Ici] at hy
          rw [(h0 y).deriv]
          exact mul_nonneg (le_of_lt hy) (Real.sinh_nonneg_iff.mpr (le_of_lt hy))
    have := hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr hs.le) hs.le
    simp only [zero_mul, Real.sinh_zero, sub_zero] at this
    linarith
  have hm : MonotoneOn (fun y => s * Real.sinh y - y * Real.sinh s) (Ici s) :=
    monotoneOn_of_deriv_nonneg (convex_Ici s) (fun y _ => (hd y).continuousAt.continuousWithinAt)
      (fun y _ => (hd y).differentiableAt.differentiableWithinAt) fun y hy => by
        rw [interior_Ici] at hy
        have hy' : s < y := hy
        rw [(hd y).deriv]
        have : Real.cosh s ≤ Real.cosh y := Real.cosh_le_cosh.mpr (by
          rw [abs_of_pos hs, abs_of_pos (hs.trans hy')]; exact hy'.le)
        nlinarith
  have := hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx
  simp only [sub_self] at this
  linarith

/-- The comparison of the hyperbolic with the flat distance of two radii. -/
theorem cosh_sub_ge {s x : ℝ} (hs : 0 < s) (hx : s ≤ x) :
    Real.sinh s / s * (x ^ 2 - s ^ 2) ≤ 2 * (Real.cosh x - Real.cosh s) := by
  have hd : ∀ y : ℝ, HasDerivAt (fun y => 2 * Real.cosh y - Real.sinh s / s * y ^ 2)
      (2 * Real.sinh y - Real.sinh s / s * (2 * y)) y := fun y => by
    refine (((Real.hasDerivAt_cosh y).const_mul 2).sub ((hasDerivAt_pow 2 y).const_mul _)).congr_deriv ?_
    norm_num
  have hm : MonotoneOn (fun y => 2 * Real.cosh y - Real.sinh s / s * y ^ 2) (Ici s) :=
    monotoneOn_of_deriv_nonneg (convex_Ici s) (fun y _ => (hd y).continuousAt.continuousWithinAt)
      (fun y _ => (hd y).differentiableAt.differentiableWithinAt) fun y hy => by
        rw [interior_Ici] at hy
        rw [(hd y).deriv]
        have h := sinh_div_mono hs (le_of_lt hy)
        have h2 : Real.sinh s / s * y ≤ Real.sinh y := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hs]
          linarith
        linarith
  have := hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx
  simp only at this
  linarith

theorem hasDerivAt_arcosh_div {s x : ℝ} (hs : 0 < s) (hx : s < x) :
    HasDerivAt (fun x => Real.arcosh (x / s)) (1 / Real.sqrt (x ^ 2 - s ^ 2)) x := by
  have h1 : 1 < x / s := (one_lt_div hs).mpr hx
  refine ((Real.hasDerivAt_arcosh h1).comp x ((hasDerivAt_id x).div_const s)).congr_deriv ?_
  have h2 : (x / s) ^ 2 - 1 = (x ^ 2 - s ^ 2) / s ^ 2 := by field_simp
  have h3 : 0 < Real.sqrt (x ^ 2 - s ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  change (Real.sqrt ((x / s) ^ 2 - 1))⁻¹ * (1 / s) = 1 / Real.sqrt (x ^ 2 - s ^ 2)
  rw [h2, Real.sqrt_div' _ (sq_nonneg s), Real.sqrt_sq hs.le]
  field_simp

theorem continuousOn_arcosh_div {s R : ℝ} (hs : 0 < s) : ContinuousOn (fun x => Real.arcosh (x / s)) (Icc s R) :=
  Real.continuousOn_arcosh.comp (continuousOn_id.div_const s) fun _ hx => (one_le_div hs).mpr hx.1

theorem integral_flat {s R : ℝ} (hs : 0 < s) (hR : s ≤ R) :
    IntegrableOn (fun x => 1 / Real.sqrt (x ^ 2 - s ^ 2)) (Ioo s R) ∧
      ∫ x in Ioo s R, 1 / Real.sqrt (x ^ 2 - s ^ 2) = Real.arcosh (R / s) := by
  have hi := intervalIntegral.integrableOn_deriv_of_nonneg (continuousOn_arcosh_div (R := R) hs)
    (fun x hx => hasDerivAt_arcosh_div hs hx.1) fun x _ => by positivity
  refine ⟨hi.mono_set Ioo_subset_Ioc_self, ?_⟩
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR (continuousOn_arcosh_div hs)
      (fun x hx => hasDerivAt_arcosh_div hs hx.1) ((intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mpr hi),
    div_self hs.ne', Real.arcosh_zero, sub_zero]

local notation "arg" => AbelInversionTest.pointPairArg

/-- The integral of `AbelTriangularHalfTest.phi_eq_triangular_integral`. -/
def profile (c R s : ℝ) : ℝ :=
  (∫ v in Ioo (arg s) (arg R), c / Real.sqrt (v * (v + 4)) / Real.sqrt (v - arg s)) / Real.pi

theorem arg_strictMono : StrictMonoOn arg (Ici 0) := fun x hx y hy h => by
  have : Real.cosh x < Real.cosh y := Real.cosh_lt_cosh.mpr (by rwa [abs_of_nonneg hx, abs_of_nonneg hy])
  unfold AbelInversionTest.pointPairArg
  linarith

theorem image_arg {s R : ℝ} (hs : 0 < s) (hR : s ≤ R) : arg '' Ioo s R = Ioo (arg s) (arg R) := by
  have hc : Continuous arg := continuous_const.mul (Real.continuous_cosh.sub continuous_const)
  refine Subset.antisymm ?_ (intermediate_value_Ioo hR hc.continuousOn)
  rintro _ ⟨x, hx, rfl⟩
  have hx0 : 0 < x := hs.trans hx.1
  exact ⟨arg_strictMono hs.le hx0.le hx.1, arg_strictMono hx0.le (hx0.trans hx.2).le hx.2⟩

theorem profile_eq {c R s : ℝ} (hs : 0 < s) (hR : s ≤ R) :
    profile c R s = (∫ x in Ioo s R, c / Real.sqrt (2 * (Real.cosh x - Real.cosh s))) / Real.pi := by
  unfold profile
  rw [← image_arg hs hR, integral_image_eq_integral_abs_deriv_smul (f := arg) (f' := fun x => 2 * Real.sinh x) measurableSet_Ioo
    (fun x _ => (((Real.hasDerivAt_cosh x).sub_const 1).const_mul 2).hasDerivWithinAt)
    (arg_strictMono.injOn.mono fun x hx => (hs.trans hx.1).le)]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  have h1 : 0 < 2 * Real.sinh x := mul_pos two_pos (Real.sinh_pos_iff.mpr (hs.trans hx.1))
  have h2 : arg x * (arg x + 4) = (2 * Real.sinh x) ^ 2 := by
    have := Real.cosh_sq x
    unfold AbelInversionTest.pointPairArg
    nlinarith
  have h3 : arg x - arg s = 2 * (Real.cosh x - Real.cosh s) := by unfold AbelInversionTest.pointPairArg; ring
  simp only [smul_eq_mul]
  rw [h2, Real.sqrt_sq h1.le, h3, abs_of_pos h1, ← mul_div_assoc, mul_div_cancel₀ _ h1.ne']

theorem profile_nonneg {c R s : ℝ} (hc : 0 ≤ c) : 0 ≤ profile c R s :=
  div_nonneg (integral_nonneg fun v => by positivity) Real.pi_pos.le

/-- The profile against the flat profile. -/
theorem profile_sq_le {c R s : ℝ} (hc : 0 ≤ c) (hs : 0 < s) (hR : s ≤ R) :
    Real.sinh s * profile c R s ^ 2 ≤ (c / Real.pi) ^ 2 * (s * Real.arcosh (R / s) ^ 2) := by
  have hsh : 0 < Real.sinh s := Real.sinh_pos_iff.mpr hs
  have hq : 0 < Real.sinh s / s := div_pos hsh hs
  obtain ⟨hi, he⟩ := integral_flat hs hR
  have h1 : (∫ x in Ioo s R, c / Real.sqrt (2 * (Real.cosh x - Real.cosh s))) ≤
      c / Real.sqrt (Real.sinh s / s) * Real.arcosh (R / s) := by
    rw [← he, ← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun x => by positivity) (hi.const_mul _)
      ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun x hx => ?_))
    have h2 : 0 < x ^ 2 - s ^ 2 := by nlinarith [hx.1]
    have h3 : 0 < Real.sqrt (Real.sinh s / s) * Real.sqrt (x ^ 2 - s ^ 2) :=
      mul_pos (Real.sqrt_pos.mpr hq) (Real.sqrt_pos.mpr h2)
    have h4 : Real.sqrt (Real.sinh s / s) * Real.sqrt (x ^ 2 - s ^ 2) ≤ Real.sqrt (2 * (Real.cosh x - Real.cosh s)) := by
      rw [← Real.sqrt_mul hq.le]
      exact Real.sqrt_le_sqrt (cosh_sub_ge hs hx.1.le)
    calc c / Real.sqrt (2 * (Real.cosh x - Real.cosh s))
        ≤ c / (Real.sqrt (Real.sinh s / s) * Real.sqrt (x ^ 2 - s ^ 2)) := div_le_div_of_nonneg_left hc h3 h4
      _ = c / Real.sqrt (Real.sinh s / s) * (1 / Real.sqrt (x ^ 2 - s ^ 2)) := by rw [div_mul_div_comm, mul_one]
  have h5 : profile c R s ≤ c / Real.sqrt (Real.sinh s / s) * Real.arcosh (R / s) / Real.pi := by
    rw [profile_eq hs hR]
    exact div_le_div_of_nonneg_right h1 Real.pi_pos.le
  calc Real.sinh s * profile c R s ^ 2
      ≤ Real.sinh s * (c / Real.sqrt (Real.sinh s / s) * Real.arcosh (R / s) / Real.pi) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (profile_nonneg hc) h5 2) hsh.le
    _ = (c / Real.pi) ^ 2 * (s * Real.arcosh (R / s) ^ 2) := by
        rw [div_pow, mul_pow, div_pow, Real.sq_sqrt hq.le]
        field_simp

/-- The antiderivative of `t * arcosh (R / t) ^ 2`. -/
def G (R t : ℝ) : ℝ :=
  t ^ 2 * Real.arcosh (R / t) ^ 2 / 2 - R * (Real.arcosh (R / t) * Real.sqrt (R ^ 2 - t ^ 2)) - R ^ 2 * Real.log t

theorem hasDerivAt_G {R t : ℝ} (ht : 0 < t) (hR : t < R) : HasDerivAt (G R) (t * Real.arcosh (R / t) ^ 2) t := by
  have hp : 0 < R ^ 2 - t ^ 2 := by nlinarith
  have hq : 0 < Real.sqrt (R ^ 2 - t ^ 2) := Real.sqrt_pos.mpr hp
  have hq2 : Real.sqrt (R ^ 2 - t ^ 2) ^ 2 = R ^ 2 - t ^ 2 := Real.sq_sqrt hp.le
  have h1 : 1 < R / t := (one_lt_div ht).mpr hR
  have ha : HasDerivAt (fun t => Real.arcosh (R / t)) (-(R / (t * Real.sqrt (R ^ 2 - t ^ 2)))) t := by
    have hdiv : HasDerivAt (fun t : ℝ => R / t) (-(R / t ^ 2)) t := by
      refine ((hasDerivAt_const t R).div (hasDerivAt_id t) ht.ne').congr_deriv ?_
      simp only [id]
      ring
    refine ((Real.hasDerivAt_arcosh h1).comp t hdiv).congr_deriv ?_
    have h2 : (R / t) ^ 2 - 1 = (R ^ 2 - t ^ 2) / t ^ 2 := by field_simp
    change (Real.sqrt ((R / t) ^ 2 - 1))⁻¹ * -(R / t ^ 2) =
      -(R / (t * Real.sqrt (R ^ 2 - t ^ 2)))
    rw [h2, Real.sqrt_div' _ (sq_nonneg t), Real.sqrt_sq ht.le]
    field_simp
  have hs : HasDerivAt (fun t => Real.sqrt (R ^ 2 - t ^ 2)) (-(t / Real.sqrt (R ^ 2 - t ^ 2))) t := by
    refine (((hasDerivAt_pow 2 t).const_sub (R ^ 2)).sqrt hp.ne').congr_deriv ?_
    field_simp
    norm_num
  refine (((((hasDerivAt_pow 2 t).mul (ha.pow 2)).div_const 2).sub ((ha.mul hs).const_mul R)).sub
    ((Real.hasDerivAt_log ht.ne').const_mul (R ^ 2))).congr_deriv ?_
  simp only [Pi.pow_apply]
  generalize Real.arcosh (R / t) = y
  generalize Real.sqrt (R ^ 2 - t ^ 2) = q at hq hq2
  field_simp
  push_cast
  ring_nf

theorem arcosh_le_log {x : ℝ} (hx : 1 ≤ x) : Real.arcosh x ≤ Real.log (2 * x) := by
  have h : Real.sqrt (x ^ 2 - 1) ≤ x := by
    rw [Real.sqrt_le_left (by linarith)]
    linarith
  rw [Real.arcosh]
  exact Real.log_le_log (by positivity) (by linarith)

theorem G_ge {R t : ℝ} (ht : 0 < t) (hR : t ≤ R) : -(R ^ 2 * Real.log (2 * R)) ≤ G R t := by
  have h0 : 0 < R := ht.trans_le hR
  have h1 : 1 ≤ R / t := (one_le_div ht).mpr hR
  have hy := Real.arcosh_nonneg h1
  have h2 : Real.sqrt (R ^ 2 - t ^ 2) ≤ R := by
    rw [Real.sqrt_le_left h0.le]
    nlinarith
  have h3 := arcosh_le_log h1
  have h4 : Real.log (2 * (R / t)) = Real.log (2 * R) - Real.log t := by
    rw [← mul_div_assoc, Real.log_div (by positivity) ht.ne']
  have h5 : Real.arcosh (R / t) * Real.sqrt (R ^ 2 - t ^ 2) ≤ (Real.log (2 * R) - Real.log t) * R := by
    rw [← h4]
    exact mul_le_mul h3 h2 (Real.sqrt_nonneg _) (hy.trans h3)
  have h6 : 0 ≤ t ^ 2 * Real.arcosh (R / t) ^ 2 / 2 := by positivity
  have h7 := mul_le_mul_of_nonneg_left h5 h0.le
  unfold G
  nlinarith

theorem G_end {R : ℝ} (hR : 0 < R) : G R R = -(R ^ 2 * Real.log R) := by simp [G, hR.ne']

theorem continuousOn_G {R a : ℝ} (ha : 0 < a) : ContinuousOn (G R) (Icc a R) := by
  have h0 : ∀ t ∈ Icc a R, t ≠ 0 := fun t ht => (ha.trans_le ht.1).ne'
  have h1 : ContinuousOn (fun t => Real.arcosh (R / t)) (Icc a R) :=
    Real.continuousOn_arcosh.comp (continuousOn_const.div continuousOn_id h0) fun t ht =>
      (one_le_div (ha.trans_le ht.1)).mpr ht.2
  have h2 : ContinuousOn (fun t => Real.sqrt (R ^ 2 - t ^ 2)) (Icc a R) := by fun_prop
  exact ((((continuousOn_id.pow 2).mul (h1.pow 2)).div_const 2).sub (continuousOn_const.mul (h1.mul h2))).sub
    (continuousOn_const.mul (Real.continuousOn_log.mono fun t ht => h0 t ht))

theorem lintegral_arcosh_le {R : ℝ} (hR : 0 < R) :
    ∫⁻ t in Ioo 0 R, ENNReal.ofReal (t * Real.arcosh (R / t) ^ 2) ≤ ENNReal.ofReal (R ^ 2 * Real.log 2) := by
  have hcut : ∀ a, 0 < a → a ≤ R →
      ∫⁻ t in Ioo a R, ENNReal.ofReal (t * Real.arcosh (R / t) ^ 2) ≤ ENNReal.ofReal (R ^ 2 * Real.log 2) := by
    intro a ha haR
    have hn : ∀ t ∈ Ioo a R, 0 ≤ t * Real.arcosh (R / t) ^ 2 := fun t ht =>
      mul_nonneg (ha.trans ht.1).le (sq_nonneg _)
    have hd : ∀ t ∈ Ioo a R, HasDerivAt (G R) (t * Real.arcosh (R / t) ^ 2) t := fun t ht =>
      hasDerivAt_G (ha.trans ht.1) ht.2
    have hi := intervalIntegral.integrableOn_deriv_of_nonneg (continuousOn_G ha) hd hn
    rw [← ofReal_integral_eq_lintegral_ofReal (hi.mono_set Ioo_subset_Ioc_self)
      ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ hn)), ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le haR, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le haR
        (continuousOn_G ha) hd ((intervalIntegrable_iff_integrableOn_Ioc_of_le haR).mpr hi)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := G_ge ha haR
    rw [Real.log_mul two_ne_zero hR.ne'] at h1
    rw [G_end hR]
    linarith
  have hu : Ioo 0 R = ⋃ n : ℕ, Ioo (R / (n + 1)) R := by
    ext t
    simp only [mem_Ioo, mem_iUnion]
    constructor
    · rintro ⟨h0, h1⟩
      obtain ⟨n, hn⟩ := exists_nat_gt (R / t)
      refine ⟨n, ?_, h1⟩
      rw [div_lt_iff₀ h0] at hn
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    · rintro ⟨n, h0, h1⟩
      exact ⟨lt_trans (by positivity) h0, h1⟩
  rw [hu, setLIntegral_iUnion_of_directed]
  · exact iSup_le fun n => hcut _ (by positivity) (div_le_self hR.le (by linarith [n.cast_nonneg (α := ℝ)]))
  · refine directed_of_isDirected_le fun m n hmn => Ioo_subset_Ioo_left ?_
    have : (m : ℝ) ≤ n := by exact_mod_cast hmn
    exact div_le_div_of_nonneg_left hR.le (by positivity) (by linarith)

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- The energy of the half kernel over the plane: at most `2 c² R² log 2 / π`. -/
theorem profile_energy {μ : Measure X}
    (harea : ∀ (z : X) (r : ℝ), 0 ≤ r → μ.real (Metric.ball z r) = 2 * Real.pi * (Real.cosh r - 1))
    {c R : ℝ} (hc : 0 ≤ c) (hR : 0 < R) {φ : ℝ → ℂ} (hm : Measurable φ) (hφ : ∀ t, R ≤ t → φ t = 0)
    (hval : ∀ t, 0 ≤ t → t < R → φ t = (profile c R t : ℂ)) (z : X) :
    ∫⁻ w, ENNReal.ofReal (‖φ (dist z w)‖ ^ 2) ∂μ ≤ ENNReal.ofReal (2 * c ^ 2 * R ^ 2 * Real.log 2 / Real.pi) := by
  rw [lintegral_radial harea z hR (g := fun t => ENNReal.ofReal (‖φ t‖ ^ 2)) (hm.norm.pow_const 2).ennreal_ofReal
    fun t ht => by simp [hφ t ht]]
  have hk : 0 ≤ 2 * Real.pi * (c / Real.pi) ^ 2 := by positivity
  calc ∫⁻ t in Ioo 0 R, ENNReal.ofReal (2 * Real.pi * Real.sinh t) * ENNReal.ofReal (‖φ t‖ ^ 2)
      ≤ ∫⁻ t in Ioo 0 R, ENNReal.ofReal (2 * Real.pi * (c / Real.pi) ^ 2) *
          ENNReal.ofReal (t * Real.arcosh (R / t) ^ 2) := by
        refine setLIntegral_mono' measurableSet_Ioo fun t ht => ?_
        have hsh := Real.sinh_nonneg_iff.mpr ht.1.le
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hk]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [hval t ht.1.le ht.2, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        have := mul_le_mul_of_nonneg_left (profile_sq_le hc ht.1 ht.2.le) (by positivity : 0 ≤ 2 * Real.pi)
        linarith
    _ = ENNReal.ofReal (2 * Real.pi * (c / Real.pi) ^ 2) *
          ∫⁻ t in Ioo 0 R, ENNReal.ofReal (t * Real.arcosh (R / t) ^ 2) := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (2 * Real.pi * (c / Real.pi) ^ 2) * ENNReal.ofReal (R ^ 2 * Real.log 2) := by
        gcongr
        exact lintegral_arcosh_le hR
    _ = _ := by
        rw [← ENNReal.ofReal_mul hk]
        congr 1
        have := Real.pi_pos.ne'
        field_simp

end Profile

section Count

variable {Γ X ι : Type*} [Group Γ] [MetricSpace X] [MulAction Γ X] [Fintype ι] [DecidableEq ι]
  [MeasurableSpace X] [BorelSpace X] [Countable Γ] [IsIsometricSMul Γ X]

/-- The half kernel at the scale `d`: height `1 / (4 d²)`, radius `2 d`. The overlap condition is `4 d ≤ s`. -/
theorem triangular_row_energy {μ : Measure X} [SMulInvariantMeasure Γ X μ] {F : Set X}
    (hF : IsFundamentalDomain Γ F μ) (hfin : μ F < ∞)
    (harea : ∀ (z : X) (r : ℝ), 0 ≤ r → μ.real (Metric.ball z r) = 2 * Real.pi * (Real.cosh r - 1))
    {d s : ℝ} (hd : 0 < d) (hds : 4 * d ≤ s) (hdisp : ∀ γ : Γ, γ ≠ 1 → ∀ x : X, s ≤ dist x (γ • x))
    (χ : Γ →* Matrix.unitaryGroup ι ℂ) {φ : ℝ → ℂ} (hm : Measurable φ) (hφ : ∀ t, 2 * d ≤ t → φ t = 0)
    (hval : ∀ t, 0 ≤ t → t < 2 * d → φ t = (profile (1 / (4 * d ^ 2)) (2 * d) t : ℂ)) :
    (∫ z in F, ∫ w in F, ∑ i, ∑ j, ‖kernel χ φ z w i j‖ ^ 2 ∂μ ∂μ) ≤
      Fintype.card ι * (Real.log 2 / (2 * Real.pi * d ^ 2)) * μ.real F := by
  have hl := Real.log_nonneg (one_le_two (α := ℝ))
  refine row_energy_le hF hfin (by linarith : 2 * (2 * d) ≤ s) hdisp χ hm hφ (by positivity) fun z => ?_
  refine (profile_energy harea (by positivity) (by positivity) hm hφ hval z).trans_eq ?_
  congr 1
  have := Real.pi_pos.ne'
  field_simp
  norm_num

/-- Four times the scale `3 / 4` is below the systole of the Bolza surface. -/
theorem three_lt_systole {s : ℝ} (hs0 : 0 ≤ s) (hs : Real.cosh s = 5 + 4 * Real.sqrt 2) : 3 < s := by
  have h1 : Real.exp 3 < 20.1 := by
    have h : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [h]
    calc Real.exp 1 ^ 3 < 2.7182818286 ^ 3 := pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by norm_num)
      _ < 20.1 := by norm_num
  have h2 : Real.exp (-3) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have h3 : (1.41 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h4 : Real.cosh 3 < Real.cosh s := by
    rw [hs, Real.cosh_eq]
    linarith
  have h5 := Real.cosh_lt_cosh.mp h4
  rwa [abs_of_nonneg hs0, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)] at h5

/-- Degree one, area `4 π`, scale `3 / 4`: the right side of `finite_transform_sum_le` is at most the
left side of `cap_lt_seven_modes`. -/
theorem degree_one_cap {μ : Measure X} [SMulInvariantMeasure Γ X μ] {F : Set X}
    (hF : IsFundamentalDomain Γ F μ) (hvol : μ.real F = 4 * Real.pi)
    (harea : ∀ (z : X) (r : ℝ), 0 ≤ r → μ.real (Metric.ball z r) = 2 * Real.pi * (Real.cosh r - 1))
    {s : ℝ} (hs0 : 0 ≤ s) (hs : Real.cosh s = 5 + 4 * Real.sqrt 2)
    (hdisp : ∀ γ : Γ, γ ≠ 1 → ∀ x : X, s ≤ dist x (γ • x))
    (hι : Fintype.card ι = 1) (χ : Γ →* Matrix.unitaryGroup ι ℂ) {φ : ℝ → ℂ} (hm : Measurable φ)
    (hφ : ∀ t, 3 / 2 ≤ t → φ t = 0) (hval : ∀ t, 0 ≤ t → t < 3 / 2 → φ t = (profile (4 / 9) (3 / 2) t : ℂ)) :
    (∫ z in F, ∫ w in F, ∑ i, ∑ j, ‖kernel χ φ z w i j‖ ^ 2 ∂μ ∂μ) ≤ 32 / 9 * Real.log 2 := by
  have hfin : μ F < ∞ := by
    refine lt_top_iff_ne_top.mpr fun h => ?_
    rw [measureReal_def, h, ENNReal.toReal_top] at hvol
    have := Real.pi_pos
    linarith
  have h2 : 2 * (3 / 4 : ℝ) = 3 / 2 := by norm_num
  have h4 : 1 / (4 * (3 / 4 : ℝ) ^ 2) = 4 / 9 := by norm_num
  have h := triangular_row_energy hF hfin harea (d := 3 / 4) (by norm_num)
    (by linarith [three_lt_systole hs0 hs] : 4 * (3 / 4) ≤ s) hdisp χ hm (by rwa [h2]) (by rwa [h2, h4])
  refine h.trans_eq ?_
  rw [hι, hvol]
  have := Real.pi_pos.ne'
  field_simp
  norm_num

end Count

end Bolza.SpectralTrace.OverlapStep

#print axioms Bolza.SpectralTrace.OverlapStep.motion_unique
#print axioms Bolza.SpectralTrace.OverlapStep.kernel_energy
#print axioms Bolza.SpectralTrace.OverlapStep.row_energy_le
#print axioms Bolza.SpectralTrace.OverlapStep.lintegral_radial
#print axioms Bolza.SpectralTrace.OverlapStep.profile_energy
#print axioms Bolza.SpectralTrace.OverlapStep.triangular_row_energy
#print axioms Bolza.SpectralTrace.OverlapStep.three_lt_systole
#print axioms Bolza.SpectralTrace.OverlapStep.degree_one_cap
