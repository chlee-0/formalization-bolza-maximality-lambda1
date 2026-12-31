/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinBalancedCut.Distance
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.ThinBalancedCut.TrialLipschitz

open PaperSkeleton.Model PaperSkeleton.Geodesics
open ThinBalancedCut.Distance
open ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts
open ThinPartAmbientLengthMetric ThinPartIsometryAnalytic
open Filter Set MeasureTheory ThinPartHyperbolicDistance
open scoped ContDiff ENNReal Manifold NNReal UpperHalfPlane

private theorem cut_hit {X : Surface} (c : BalancedCut X) (b : Bool)
    (f : ℝ → X.carrier) (hf : Continuous f) (h0 : f 0 ∈ c.side b)
    (h1 : f 1 ∉ c.side b) :
    ∃ t ∈ Icc (0 : ℝ) 1, f t ∈ cutSet c := by
  by_contra! hn
  have hpre : IsPreconnected (f '' Icc (0 : ℝ) 1) :=
    isPreconnected_Icc.image f hf.continuousOn
  have hsub : f '' Icc (0 : ℝ) 1 ⊆ c.side false ∪ c.side true := by
    rintro _ ⟨t, ht, rfl⟩
    rw [c.complement]
    exact hn t ht
  have hstart : f 0 ∈ f '' Icc (0 : ℝ) 1 :=
    mem_image_of_mem f ⟨le_rfl, zero_le_one⟩
  have hend : f 1 ∈ f '' Icc (0 : ℝ) 1 :=
    mem_image_of_mem f ⟨zero_le_one, le_rfl⟩
  obtain hl | hr := hpre.subset_or_subset (c.openSide false) (c.openSide true)
    c.sides_disjoint hsub
  · cases b
    · exact h1 (hl hend)
    · exact Set.disjoint_left.mp c.sides_disjoint (hl hstart) h0
  · cases b
    · exact Set.disjoint_left.mp c.sides_disjoint h0 (hr hstart)
    · exact h1 (hr hend)

private theorem distance_le_of_opposite {X : Surface} (c : BalancedCut X) (b : Bool)
    (z w : ℍ) (hz : X.projection z ∈ c.side b) (hw : X.projection w ∉ c.side b) :
    cutDistance c (X.projection z) ≤ dist z w := by
  obtain ⟨G, hG, h0, h1, hL⟩ := exists_minimizing_path z w
  have hG1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 G := hG.of_le (by simp)
  have hf : Continuous (X.projection ∘ G) := X.localDiffeo.contMDiff.continuous.comp hG.continuous
  obtain ⟨t, ht, hcut⟩ := cut_hit c b (X.projection ∘ G) hf
    (by simpa only [Function.comp_apply, h0] using hz)
    (by simpa only [Function.comp_apply, h1] using hw)
  have he : (∫ s in (0 : ℝ)..1, speed G s) = dist z w := by
    rw [conformalPathLength_eq_integral G hG1, edist_dist] at hL
    have hp : 0 ≤ ∫ s in Icc (0 : ℝ) 1, speed G s :=
      integral_nonneg (speed_nonneg G)
    have hh := congrArg ENNReal.toReal hL
    rw [ENNReal.toReal_ofReal hp, ENNReal.toReal_ofReal dist_nonneg] at hh
    rw [intervalIntegral.integral_of_le zero_le_one, restrict_Ioc_eq_restrict_Icc, hh]
  calc
    cutDistance c (X.projection z) ≤ dist z (G t) :=
      cutDistance_le_lift_dist c z (G t) hcut
    _ ≤ ∫ s in (0 : ℝ)..t, speed G s := by
      rw [← h0]
      exact dist_le_integral_speed G hG1 0 t ht.1
    _ ≤ ∫ s in (0 : ℝ)..1, speed G s :=
      intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
        (Eventually.of_forall (speed_nonneg G)) ((speed_continuous G hG1).intervalIntegrable _ _)
    _ = dist z w := he

private theorem projection_edist_le (X : Surface) (z w : ℍ) :
    @edist X.carrier (intrinsicPseudoMetric X).toEDist (X.projection z) (X.projection w) ≤
      edist z w := by
  letI := emetric X.group X.disjoint (groups_analytic X.group)
  letI := intrinsicPseudoMetric X
  have hq : Isometry X.quotient := PaperSkeleton.SystoleGeodesic.SurfaceMetric.quotient_isometry X
  rw [← X.projection_eq z, ← X.projection_eq w, hq.edist_eq]
  simpa only [ENNReal.coe_one, one_mul] using
    (projection_lipschitz X.group X.disjoint (groups_analytic X.group) z w)

theorem cutDistance_lift_lipschitz {X : Surface} (c : BalancedCut X) :
    LipschitzWith 1 (cutDistance c ∘ X.projection) := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  simp only [Real.dist_eq, NNReal.coe_one, one_mul, Function.comp_apply, abs_le]
  have hzw := ENNReal.toReal_mono (edist_lt_top z w).ne (projection_edist_le X z w)
  have hwz := ENNReal.toReal_mono (edist_lt_top w z).ne (projection_edist_le X w z)
  rw [edist_dist, ENNReal.toReal_ofReal dist_nonneg] at hzw hwz
  rw [dist_comm w z] at hwz
  constructor <;> linarith [cutDistance_le_add c (X.projection z) (X.projection w),
    cutDistance_le_add c (X.projection w) (X.projection z)]

private theorem profile_lipschitz (W : ℝ) :
    LipschitzWith ‖Real.pi / (2 * W)‖₊
      (fun r : ℝ => Real.sin (Real.pi * min r W / (2 * W))) := by
  have hs := Real.lipschitzWith_sin.comp
    ((lipschitzWith_smul (β := ℝ) (Real.pi / (2 * W))).comp
      ((LipschitzWith.id (α := ℝ)).min_const W))
  have he (r : ℝ) : Real.pi / (2 * W) * min r W = Real.pi * min r W / (2 * W) := by
    rw [div_mul_eq_mul_div]
  simpa only [Function.comp_def, id_eq, smul_eq_mul, one_mul, mul_one, he] using hs

private theorem lift_trial_dist_le {X : Surface} (c : BalancedCut X) (b : Bool)
    (W : ℝ) (hW : 0 < W) (z w : ℍ) (hz : X.projection z ∈ c.side b)
    (hw : X.projection w ∉ c.side b) :
    dist (sideTrial c b W (X.projection z)) (sideTrial c b W (X.projection w)) ≤
      (‖Real.pi / (2 * W)‖₊ : ℝ) * dist z w := by
  classical
  simp only [sideTrial, if_pos hz, if_neg hw]
  have hf := (profile_lipschitz W).dist_le_mul (cutDistance c (X.projection z)) 0
  rw [min_eq_left hW.le, mul_zero, zero_div, Real.sin_zero] at hf
  have hr : dist (Real.sin (Real.pi * min (cutDistance c (X.projection z)) W / (2 * W))) 0 ≤
      (‖Real.pi / (2 * W)‖₊ : ℝ) * cutDistance c (X.projection z) := by
    have hd : |cutDistance c (X.projection z)| = cutDistance c (X.projection z) :=
      abs_of_nonneg (by unfold cutDistance; exact ENNReal.toReal_nonneg)
    have he : dist (cutDistance c (X.projection z)) 0 = cutDistance c (X.projection z) := by
      rw [dist_zero_right, Real.norm_eq_abs, hd]
    rw [he] at hf
    simpa only [dist_zero_right, Real.norm_eq_abs] using hf
  exact hr.trans (mul_le_mul_of_nonneg_left (distance_le_of_opposite c b z w hz hw)
    (NNReal.coe_nonneg _))

set_option backward.isDefEq.respectTransparency false in
/-- The manuscript's zero-extended trial is Lipschitz on the supplied cover. -/
theorem sideTrial_lift_lipschitz {X : Surface} (c : BalancedCut X) (b : Bool)
    (W : ℝ) (hW : 0 < W) :
    LipschitzWith ‖Real.pi / (2 * W)‖₊ (sideTrial c b W ∘ X.projection) := by
  classical
  apply LipschitzWith.of_dist_le_mul
  intro z w
  change dist (sideTrial c b W (X.projection z)) (sideTrial c b W (X.projection w)) ≤ _
  by_cases hz : X.projection z ∈ c.side b
  · by_cases hw : X.projection w ∈ c.side b
    · have hd := (cutDistance_lift_lipschitz c).dist_le_mul z w
      rw [NNReal.coe_one, one_mul] at hd
      change dist (cutDistance c (X.projection z)) (cutDistance c (X.projection w)) ≤ dist z w at hd
      simp only [sideTrial, if_pos hz, if_pos hw]
      exact ((profile_lipschitz W).dist_le_mul _ _).trans
        (mul_le_mul_of_nonneg_left hd (NNReal.coe_nonneg _))
    · exact lift_trial_dist_le c b W hW z w hz hw
  · by_cases hw : X.projection w ∈ c.side b
    · rw [dist_comm z w, dist_comm (sideTrial c b W (X.projection z))]
      exact lift_trial_dist_le c b W hW w z hw hz
    · simp only [sideTrial, if_neg hz, if_neg hw, dist_self]
      exact mul_nonneg (NNReal.coe_nonneg _) dist_nonneg

/-- The zero extension is Lipschitz for the installed physical surface metric. -/
theorem sideTrial_lipschitz {X : Surface} (c : BalancedCut X) (b : Bool)
    (W : ℝ) (hW : 0 < W) :
    letI := intrinsicPseudoMetric X
    LipschitzWith ‖Real.pi / (2 * W)‖₊ (sideTrial c b W) := by
  letI := emetric X.group X.disjoint (groups_analytic X.group)
  letI := intrinsicPseudoMetric X
  have hq : Isometry X.quotient := PaperSkeleton.SystoleGeodesic.SurfaceMetric.quotient_isometry X
  intro x y
  obtain ⟨z, rfl⟩ := projection_surjective X x
  obtain ⟨w, rfl⟩ := projection_surjective X y
  rw [← X.projection_eq z, ← X.projection_eq w, hq.edist_eq,
    projection_edist X.group X.disjoint (groups_analytic X.group)]
  obtain ⟨g, hg⟩ := ThinPartNativeDirichlet.closest_orbit X.group X.disjoint w z
  have he : (⨅ k : X.group, edist z ((k : ℍ ≃ᵢ ℍ) w)) = edist z ((g : ℍ ≃ᵢ ℍ) w) := by
    refine le_antisymm (iInf_le _ g) (le_iInf fun k => ?_)
    simpa only [edist_dist] using ENNReal.ofReal_le_ofReal (hg k)
  rw [he, X.projection_eq z, X.projection_eq w]
  have hproj : X.projection ((g : ℍ ≃ᵢ ℍ) w) = X.projection w := by
    rw [← X.projection_eq, ← X.projection_eq w, projection_invariant]
  have hb := sideTrial_lift_lipschitz c b W hW z ((g : ℍ ≃ᵢ ℍ) w)
  simpa only [Function.comp_apply, hproj] using hb

end Bolza.ThinBalancedCut.TrialLipschitz
