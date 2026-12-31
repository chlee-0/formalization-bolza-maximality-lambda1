/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinBalancedCut.Distance
public import Bolza.ThinBalancedCut.Integrals

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.ThinBalancedCut.Mass

open PaperSkeleton.Geodesics MeasureTheory Set Filter
open scoped ENNReal BigOperators InnerProductSpace
open Bolza.ThinBalancedCut.Distance Bolza.ThinBalancedCut.Integrals

/-- The radial mass deficit with its saturation at W. -/
def deficitWeight (W : ℝ) : ℝ → ℝ≥0∞ :=
  (Ioc 0 W).indicator (fun r => ENNReal.ofReal (Real.cos (Real.pi * r / (2 * W)) ^ 2))

private theorem deficitWeight_measurable (W : ℝ) : Measurable (deficitWeight W) :=
  (show Measurable (fun r : ℝ => ENNReal.ofReal (Real.cos (Real.pi * r / (2 * W)) ^ 2))
    by fun_prop).indicator measurableSet_Ioc

private theorem deficitWeight_ne_top (W r : ℝ) : deficitWeight W r ≠ ⊤ := by
  unfold deficitWeight
  by_cases hr : r ∈ Ioc 0 W
  · rw [indicator_of_mem hr]
    exact ENNReal.ofReal_ne_top
  · rw [indicator_of_notMem hr]
    exact ENNReal.zero_ne_top

private theorem deficitWeight_radial (W : ℝ) :
    (∫⁻ r in Ioi (0 : ℝ), deficitWeight W r * ENNReal.ofReal (Real.cosh r)) =
      ∫⁻ r in Ioc 0 W, ENNReal.ofReal (Real.cos (Real.pi * r / (2 * W)) ^ 2 * Real.cosh r) := by
  have he :
      (fun r => deficitWeight W r * ENNReal.ofReal (Real.cosh r)) =
        (Ioc 0 W).indicator (fun r =>
          ENNReal.ofReal (Real.cos (Real.pi * r / (2 * W)) ^ 2 * Real.cosh r)) := by
    funext r
    unfold deficitWeight
    by_cases hr : r ∈ Ioc 0 W
    · rw [indicator_of_mem hr, indicator_of_mem hr, ENNReal.ofReal_mul (sq_nonneg _)]
    · rw [indicator_of_notMem hr, indicator_of_notMem hr, zero_mul]
  rw [he, setLIntegral_indicator measurableSet_Ioc, Set.inter_eq_left.mpr
    (show Ioc (0 : ℝ) W ⊆ Ioi 0 from fun _ h => h.1)]

private theorem deficitWeight_toReal {W d : ℝ} (hW : 0 < W) (hd : 0 < d) :
    (deficitWeight W d).toReal = 1 - Real.sin (Real.pi * min d W / (2 * W)) ^ 2 := by
  by_cases h : d ≤ W
  · have hm : d ∈ Ioc 0 W := ⟨hd, h⟩
    rw [deficitWeight, indicator_of_mem hm,
      ENNReal.toReal_ofReal (sq_nonneg (Real.cos (Real.pi * d / (2 * W)))),
      min_eq_left h, profile_deficit_eq]
  · have hm : d ∉ Ioc 0 W := fun hc => h hc.2
    rw [deficitWeight, indicator_of_notMem hm, ENNReal.toReal_zero,
      min_eq_right (le_of_not_ge h)]
    rw [show Real.pi * W / (2 * W) = Real.pi / 2 by
      field_simp [hW.ne'] <;> ring, Real.sin_pi_div_two]
    norm_num

private theorem deficit_integral_real_le {X : PaperSkeleton.Model.Surface}
    (c : BalancedCut X) (b : Bool) (W : ℝ) (hW : 0 < W) (harea : SideAreaBound c b) :
    (∫⁻ x in c.side b, deficitWeight W (cutDistance c x) ∂PaperSkeleton.Model.volume X).toReal ≤
      c.total * deficit W := by
  have hrad :
      (∫⁻ r in Ioi (0 : ℝ), deficitWeight W r * ENNReal.ofReal (Real.cosh r)) ≠ ⊤ := by
    rw [deficitWeight_radial W]
    have hi : IntervalIntegrable (fun r : ℝ =>
        Real.cos (Real.pi * r / (2 * W)) ^ 2 * Real.cosh r) volume 0 W :=
      (show Continuous (fun r : ℝ =>
        Real.cos (Real.pi * r / (2 * W)) ^ 2 * Real.cosh r) by fun_prop).intervalIntegrable _ _
    exact (lintegral_ofReal_ne_top_iff_integrable hi.1.aestronglyMeasurable
      (Eventually.of_forall fun r => mul_nonneg (sq_nonneg _) (Real.cosh_pos r).le)).mpr hi.1
  have hnonneg (r : ℝ) : 0 ≤ Real.cos (Real.pi * r / (2 * W)) ^ 2 * Real.cosh r :=
    mul_nonneg (sq_nonneg _) (Real.cosh_pos r).le
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hrad)
    (harea (deficitWeight W) (deficitWeight_measurable W))
  have hL : 0 ≤ c.total := Finset.sum_nonneg (fun i _ => (c.curves i).positive.le)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hL,
    deficitWeight_radial W, ← integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall hnonneg) (by fun_prop)] at hreal
  rw [← intervalIntegral.integral_of_le hW.le] at hreal
  change _ ≤ c.total * deficit W at hreal
  exact hreal

/-- The half-area identity and radial area domination bound the actual trial mass below. -/
theorem side_mass_lower {X : PaperSkeleton.Model.Surface} (c : BalancedCut X)
    (b : Bool) (W : ℝ) (hW : 0 < W) (harea : SideAreaBound c b) :
    2 * Real.pi - c.total * deficit W ≤
      ∫ x, (sideTrial c b W x) ^ 2 ∂PaperSkeleton.Model.volume X := by
  let μ := PaperSkeleton.Model.volume X
  let ν := μ.restrict (c.side b)
  have hhalf : μ.real (c.side b) = 2 * Real.pi := c.halfArea b
  have hν : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    rw [show ν univ = μ (c.side b) from Measure.restrict_apply_univ (c.side b)]
    refine lt_top_iff_ne_top.mpr (fun ht => ?_)
    rw [measureReal_def, ht, ENNReal.toReal_top] at hhalf
    linarith [Real.pi_pos]
  letI := hν
  let u := sideTrial c b W
  have hu : Measurable u := sideTrial_measurable c b W
  have hu1 (x : X.carrier) : u x ^ 2 ≤ 1 := by
    classical
    by_cases hx : x ∈ c.side b
    · rw [show u x = _ from if_pos hx]
      exact Real.sin_sq_le_one _
    · rw [show u x = 0 from if_neg hx]
      norm_num
  have hsq : Integrable (fun x => u x ^ 2) ν :=
    (integrable_const (1 : ℝ)).mono' (hu.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        change ‖u x ^ 2‖ ≤ 1
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (u x))]
        exact hu1 x)
  have hdef := (integrable_const (μ := ν) (1 : ℝ)).sub hsq
  have hweight : (∫⁻ x, deficitWeight W (cutDistance c x) ∂ν) =
      ∫⁻ x, ENNReal.ofReal (1 - u x ^ 2) ∂ν := by
    apply setLIntegral_congr_fun (c.openSide b).measurableSet
    intro x hx
    change deficitWeight W (cutDistance c x) = ENNReal.ofReal (1 - u x ^ 2)
    have huEq : u x = Real.sin (Real.pi * min (cutDistance c x) W / (2 * W)) := by
      unfold u sideTrial
      exact if_pos hx
    rw [huEq, ← deficitWeight_toReal hW (cutDistance_pos c b hx)]
    exact (ENNReal.ofReal_toReal (deficitWeight_ne_top W (cutDistance c x))).symm
  have hreal := deficit_integral_real_le c b W hW harea
  rw [hweight] at hreal
  rw [← integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall
    (fun x : X.carrier => sub_nonneg.mpr (hu1 x))) hdef.aestronglyMeasurable] at hreal
  change (∫ x, 1 - u x ^ 2 ∂ν) ≤ c.total * deficit W at hreal
  rw [integral_sub (integrable_const (1 : ℝ)) hsq, integral_const] at hreal
  have hone : ν.real univ • (1 : ℝ) = 2 * Real.pi := by
    simpa only [smul_eq_mul, mul_one, measureReal_def, Measure.restrict_apply_univ, ν] using hhalf
  rw [hone] at hreal
  have hsupport : (fun x => u x ^ 2) = (c.side b).indicator (fun x => u x ^ 2) := by
    funext x
    change u x ^ 2 = (c.side b).indicator (fun y => u y ^ 2) x
    by_cases hx : x ∈ c.side b
    · rw [indicator_of_mem hx]
    · have huEq : u x = 0 := by
        unfold u sideTrial
        exact if_neg hx
      rw [indicator_of_notMem hx, huEq]
      norm_num
  have heq : (∫ x, u x ^ 2 ∂μ) = ∫ x, u x ^ 2 ∂ν := calc
    _ = ∫ x, (c.side b).indicator (fun x => u x ^ 2) x ∂μ := congrArg (integral μ) hsupport
    _ = _ := integral_indicator (c.openSide b).measurableSet
  change 2 * Real.pi - c.total * deficit W ≤ ∫ x, u x ^ 2 ∂μ
  rw [heq]
  linarith

/-- The mass estimate in the L2 norm used by the Rayleigh quotient. -/
theorem sideTrialLp_mass_lower {X : PaperSkeleton.Model.Surface} (c : BalancedCut X)
    (b : Bool) (W : ℝ) (hW : 0 < W) (harea : SideAreaBound c b) :
    2 * Real.pi - c.total * deficit W ≤ ‖sideTrialLp c b W‖ ^ 2 := by
  calc
    _ ≤ ∫ x, (sideTrial c b W x) ^ 2 ∂PaperSkeleton.Model.volume X :=
      side_mass_lower c b W hW harea
    _ = _ := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [sideTrialLp_ae c b W] with x hx
      rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

/-- Squared radial derivative, restricted to the relevant side. -/
def sideEnergyDensity {X : PaperSkeleton.Model.Surface} (c : BalancedCut X)
    (b : Bool) (W : ℝ) : X.carrier → ℝ :=
  (c.side b).indicator (fun x =>
    (Real.pi / (2 * W)) ^ 2 * (deficitWeight W (cutDistance c x)).toReal)

/-- Integrating the squared radial derivative gives the manuscript's upper energy budget. -/
theorem side_energy_upper {X : PaperSkeleton.Model.Surface} (c : BalancedCut X)
    (b : Bool) (W : ℝ) (hW : 0 < W) (harea : SideAreaBound c b)
    (e : X.carrier → ℝ) (he : Integrable e (PaperSkeleton.Model.volume X))
    (hgradient : ∀ᵐ x ∂PaperSkeleton.Model.volume X, e x ≤ sideEnergyDensity c b W x) :
    (∫ x, e x ∂PaperSkeleton.Model.volume X) ≤ c.total * energy W := by
  let μ := PaperSkeleton.Model.volume X
  let ν := μ.restrict (c.side b)
  have hν : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    rw [show ν univ = μ (c.side b) from Measure.restrict_apply_univ (c.side b)]
    refine lt_top_iff_ne_top.mpr (fun ht => ?_)
    have hhalf := c.halfArea b
    change (μ (c.side b)).toReal = 2 * Real.pi at hhalf
    rw [ht, ENNReal.toReal_top] at hhalf
    linarith [Real.pi_pos]
  letI := hν
  let q := fun x => (deficitWeight W (cutDistance c x)).toReal
  have hq : Measurable q :=
    ENNReal.measurable_toReal.comp ((deficitWeight_measurable W).comp (cutDistance_measurable c))
  have hq₀ (x : X.carrier) : 0 ≤ q x := ENNReal.toReal_nonneg
  have hq₁ (x : X.carrier) : q x ≤ 1 := by
    unfold q deficitWeight
    by_cases hx : cutDistance c x ∈ Ioc 0 W
    · rw [indicator_of_mem hx, ENNReal.toReal_ofReal (sq_nonneg _)]
      exact Real.cos_sq_le_one _
    · rw [indicator_of_notMem hx, ENNReal.toReal_zero]
      norm_num
  have hqi : Integrable q ν :=
    (integrable_const (1 : ℝ)).mono' hq.aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hq₀ x)]
        exact hq₁ x)
  let k := (Real.pi / (2 * W)) ^ 2
  have hi : Integrable (sideEnergyDensity c b W) μ :=
    (integrable_indicator_iff (c.openSide b).measurableSet).mpr (hqi.const_mul k)
  calc
    _ ≤ ∫ x, sideEnergyDensity c b W x ∂μ := integral_mono_ae he hi hgradient
    _ = k * ∫ x, q x ∂ν := by
      rw [sideEnergyDensity, integral_indicator (c.openSide b).measurableSet]
      exact integral_const_mul k q
    _ ≤ k * (c.total * deficit W) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hq₀) hq.aestronglyMeasurable]
      have hto (x : X.carrier) : ENNReal.ofReal (q x) = deficitWeight W (cutDistance c x) :=
        ENNReal.ofReal_toReal (deficitWeight_ne_top W (cutDistance c x))
      simp only [hto]
      exact deficit_integral_real_le c b W hW harea
    _ = _ := by rw [energy_eq]; dsimp [k]; ring

end Bolza.ThinBalancedCut.Mass
