/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartEuclideanTranslation

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartMollifierError
open Topology MeasureTheory Set Filter Metric ContinuousLinearMap
open scoped ENNReal ContDiff Convolution Pointwise
open ThinPartFermi ThinPartEuclideanSmoothing ThinPartEuclideanApproximation ThinPartEuclideanTranslation
local notation "M" => (lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)
local instance planeHaar : Measure.IsAddHaarMeasure (volume : Measure Plane) :=
  ThinPartEuclideanSmoothing.planeHaar

/-- The raw translation error is square integrable and has the literal L2 increment mass. -/
theorem translation_error_square (f : L2) (b : Plane) :
    Integrable (fun x => (f (x-b)-f x)^2) volume ∧
      (∫ x, (f (x-b)-f x)^2) = ‖translate (-b) f-f‖^2 := by
  let F := translate (-b) f-f
  have hi := (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable F)).mp (Lp.memLp F)
  have he : (fun x => (F x)^2) =ᵐ[volume] fun x => (f (x-b)-f x)^2 := by
    filter_upwards [Lp.coeFn_sub (translate (-b) f) f,translate_ae (-b) f] with x hx hy
    change ((translate (-b) f-f) x)^2 = _
    rw [hx,Pi.sub_apply,hy]
    simp only [sub_eq_add_neg]
  refine ⟨hi.congr he,?_⟩
  exact (integral_congr_ae he).symm.trans (norm_sq F).symm

/-- Literal normalized smoothing errors obey pointwise Jensen with the genuine translation errors. -/
theorem kernel_increment_square (f : L2) (k : Plane → ℝ) (hk : Continuous k)
    (hc : HasCompactSupport k) (hpos : ∀ y, 0 ≤ k y) (hmass : (∫ y, k y) = 1) (x : Plane) :
    ((f ⋆[M,volume] k) x-f x)^2 ≤ ∫ y, (f (x-y)-f x)^2*k y := by
  have hk2 := (ThinPartEuclideanH1.compact_euclidean k hk hc).1
  have hkT := (ThinPartEuclideanH1.compact_euclidean k hk hc).2
  have hf2 := (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  have i1 : Integrable (fun y => f (x-y)*k y) volume := by
    have hh := ConvolutionExists.of_memLp_memLp M hk2 (Lp.memLp f) x
    change Integrable (fun y => k y*f (x-y)) volume at hh
    apply hh.congr
    filter_upwards with y
    exact mul_comm _ _
  have i2 : Integrable (fun y => (f (x-y))^2*k y) volume := by
    have hh := ConvolutionExists.of_memLp_memLp M hkT (memLp_one_iff_integrable.mpr hf2) x
    change Integrable (fun y => k y*(f (x-y))^2) volume at hh
    apply hh.congr
    filter_upwards with y
    exact mul_comm _ _
  have iC : Integrable (fun y => (2*f x)*(f (x-y)*k y)) volume := i1.const_mul _
  have iA : Integrable (fun y => (f (x-y))^2*k y-(2*f x)*(f (x-y)*k y)) volume := i2.sub iC
  have iB : Integrable (fun y => (f x)^2*k y) volume := (hk.integrable_of_hasCompactSupport hc).const_mul _
  have he : (fun y => (f (x-y)-f x)^2*k y) =
      fun y => (f (x-y))^2*k y-(2*f x)*(f (x-y)*k y)+(f x)^2*k y := by funext y; ring
  rw [he,integral_add iA iB,integral_sub i2 iC,integral_const_mul,integral_const_mul,hmass]
  have hI1 : (∫ y, f (x-y)*k y) = (f ⋆[M,volume] k) x := (convolution_eq_swap M).symm
  have hI2 : (∫ y, (f (x-y))^2*k y) = ((fun y => (f y)^2) ⋆[M,volume] k) x := by
    have hh := convolution_eq_swap (f := fun y => (f y)^2) (g := k) (x := x) (μ := volume) M
    exact hh.symm
  rw [hI1,hI2]
  nlinarith [convolution_sq_le f k hk hc hpos hmass x]

/-- Every actual translated L2 difference has the genuine twice-norm bound. -/
theorem translation_error_le (f : L2) (b : Plane) : ‖translate b f-f‖ ≤ 2*‖f‖ := by
  calc
    _ ≤ ‖translate b f‖+‖f‖ := norm_sub_le _ _
    _ = _ := by rw [translate_norm]; ring

/-- The literal joint weighted translation error, with shift first and point second. -/
def weightedError (f : L2) (k : Plane → ℝ) (p : Plane × Plane) : ℝ :=
  (f (p.2-p.1)-f p.2)^2*k p.1

/-- Each genuine spatial slice is integrable and has exactly the actual L2 translation mass. -/
theorem weighted_error_slice (f : L2) (k : Plane → ℝ) (hpos : ∀ y, 0 ≤ k y) (y : Plane) :
    Integrable (fun x => weightedError f k (y,x)) volume ∧
    (∫ x, weightedError f k (y,x)) = k y*‖translate (-y) f-f‖^2 ∧
    (∫ x, ‖weightedError f k (y,x)‖) = k y*‖translate (-y) f-f‖^2 := by
  have hi := translation_error_square f y
  unfold weightedError
  refine ⟨hi.1.mul_const (k y),?_,?_⟩
  · change (∫ x, (f (x-y)-f x)^2*k y) = _
    rw [integral_mul_const,hi.2,mul_comm]
  · change (∫ x, ‖(f (x-y)-f x)^2*k y‖) = _
    simp_rw [norm_mul,Real.norm_eq_abs,abs_pow,sq_abs,abs_of_nonneg (hpos y)]
    rw [integral_mul_const,hi.2,mul_comm]

/-- Genuine selected L2 functions give a measurable joint translation-error integrand. -/
theorem weighted_error_measurable (f : L2) (k : Plane → ℝ) (hk : Continuous k) :
    Measurable (weightedError f k) := by
  have hf : Measurable (f : Plane → ℝ) := (Lp.stronglyMeasurable f).measurable
  unfold weightedError
  fun_prop

/-- The joint weighted error is integrable for every L2 value; the kernel supplies an
actual integrable bound, without a Lipschitz or compactness premise on the input. -/
theorem weighted_error_integrable (f : L2) (k : Plane → ℝ) (hk : Continuous k)
    (hc : HasCompactSupport k) (hpos : ∀ y, 0 ≤ k y) :
    Integrable (weightedError f k) ((volume : Measure Plane).prod volume) := by
  have hm : AEStronglyMeasurable (weightedError f k) ((volume : Measure Plane).prod volume) :=
    (weighted_error_measurable f k hk).aestronglyMeasurable
  apply (integrable_prod_iff hm).mpr
  refine ⟨Eventually.of_forall (fun y => (weighted_error_slice f k hpos y).1),?_⟩
  have hi : Integrable (fun y => k y*(2*‖f‖)^2) volume :=
    (hk.integrable_of_hasCompactSupport hc).mul_const _
  apply hi.mono' hm.norm.integral_prod_right'
  filter_upwards with y
  rw [(weighted_error_slice f k hpos y).2.2]
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hpos _) (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_left
    ((sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 2*‖f‖)).mpr (translation_error_le f (-y))) (hpos _)

/-- Actual normalized smoothing error-square is controlled by the full kernel average of
actual translated L2 error-squares. Joint integrability and both mass identities are derived. -/
theorem kernel_error_square (f : L2) (k : Plane → ℝ) (hk : Continuous k)
    (hc : HasCompactSupport k) (hpos : ∀ y, 0 ≤ k y) (hmass : (∫ y, k y) = 1) :
    Integrable (fun y => k y*‖translate (-y) f-f‖^2) volume ∧
    ‖smoothing k hk hc hpos hmass f-f‖^2 ≤ ∫ y, k y*‖translate (-y) f-f‖^2 := by
  have hi := weighted_error_integrable f k hk hc hpos
  have hj : Integrable (fun y => k y*‖translate (-y) f-f‖^2) volume := by
    apply hi.integral_prod_left.congr
    filter_upwards with y
    exact (weighted_error_slice f k hpos y).2.1
  have hmassError : (∫ x, ∫ y, weightedError f k (y,x)) = ∫ y, k y*‖translate (-y) f-f‖^2 := by
    rw [← integral_integral_swap (f := fun y x => weightedError f k (y,x)) hi]
    apply integral_congr_ae
    filter_upwards with y
    exact (weighted_error_slice f k hpos y).2.1
  let F := smoothing k hk hc hpos hmass f-f
  have hL2 := (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable F)).mp (Lp.memLp F)
  have he : (fun x => (F x)^2) =ᵐ[volume] fun x => ((f ⋆[M,volume] k) x-f x)^2 := by
    filter_upwards [Lp.coeFn_sub (smoothing k hk hc hpos hmass f) f,
      smoothing_ae k hk hc hpos hmass f] with x hx hy
    change ((smoothing k hk hc hpos hmass f-f) x)^2 = _
    rw [hx,Pi.sub_apply,hy]
  refine ⟨hj,?_⟩
  calc
    _ = ∫ x, ((f ⋆[M,volume] k) x-f x)^2 := (norm_sq F).trans (integral_congr_ae he)
    _ ≤ ∫ x, ∫ y, weightedError f k (y,x) :=
      integral_mono (hL2.congr he) hi.integral_prod_right (fun x => kernel_increment_square f k hk hc hpos hmass x)
    _ = _ := hmassError

/-- A compact normalized kernel with radius r has error at most r times the derived L2
translation constant. No unproved uniform approximation premise is used. -/
theorem kernel_error_radius (f : L2) (k : Plane → ℝ) (hk : Continuous k)
    (hc : HasCompactSupport k) (hpos : ∀ y, 0 ≤ k y) (hmass : (∫ y, k y) = 1)
    (r : ℝ) (hr : 0 ≤ r) (hs : tsupport k ⊆ closedBall 0 r)
    (A : ℝ) (hA : 0 ≤ A) (hb : ∀ b, ‖translate b f-f‖ ≤ ‖b‖*A) :
    ‖smoothing k hk hc hpos hmass f-f‖ ≤ r*A := by
  have hj := kernel_error_square f k hk hc hpos hmass
  have hbound (y : Plane) : k y*‖translate (-y) f-f‖^2 ≤ k y*(r*A)^2 := by
    by_cases hy : k y = 0
    · simp [hy]
    have hnorm : ‖y‖ ≤ r := by
      simpa only [mem_closedBall,dist_zero_right] using hs (subset_tsupport k hy)
    have hn : ‖translate (-y) f-f‖ ≤ r*A := by
      calc
        _ ≤ ‖-y‖*A := hb (-y)
        _ = ‖y‖*A := by rw [norm_neg]
        _ ≤ r*A := mul_le_mul_of_nonneg_right hnorm hA
    exact mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ (norm_nonneg _) (mul_nonneg hr hA)).mpr hn) (hpos y)
  have hi : Integrable (fun y => k y*(r*A)^2) volume :=
    (hk.integrable_of_hasCompactSupport hc).mul_const _
  have hsq : ‖smoothing k hk hc hpos hmass f-f‖^2 ≤ (r*A)^2 := by
    apply hj.2.trans
    calc
      _ ≤ ∫ y, k y*(r*A)^2 := integral_mono hj.1 hi hbound
      _ = _ := by rw [integral_mul_const,hmass,one_mul]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hr hA)).mp hsq

/-- The literal normalized bump family has its exact inverse-natural-radius L2 error bound. -/
theorem mollify_error_radius (f : L2) (A : ℝ) (hA : 0 ≤ A)
    (hb : ∀ b, ‖translate b f-f‖ ≤ ‖b‖*A) (n : ℕ) :
    ‖mollify n f-f‖ ≤ (1/((n : ℝ)+1))*A := by
  unfold mollify
  apply kernel_error_radius
  · positivity
  · rw [(ThinPartLocalRigidity.bump n).tsupport_normed_eq]
    exact Subset.rfl
  · exact hA
  · exact hb

open scoped UpperHalfPlane Manifold
open ThinPartEmbeddedCollar ThinPartAmbientCharts ThinPartAmbientScalarH1
variable (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
variable (C : ThinPartAmbientL2.Cover Γ h) (z : ℍ) (a : Plane → ℝ)
variable (ha' : ContDiff ℝ 1 a) (hc : HasCompactSupport a)
variable (hs : tsupport a ⊆ (localChart Γ h z).target)

include hs in
/-- The actual localized complete H1 smoothing error has a radius bound uniform in the input. -/
theorem localized_mollify_error :
    letI := scalarNormedGroup C ha
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (n : ℕ) (u : ScalarH1 C ha),
      ‖mollify n (ThinPartEuclideanH1.localizedValue Γ h ha C z a ha' hc u)-
        ThinPartEuclideanH1.localizedValue Γ h ha C z a ha' hc u‖ ≤ (1/((n : ℝ)+1))*B*‖u‖ := by
  letI := scalarNormedGroup C ha
  obtain ⟨B,hB,hbound⟩ := localized_uniform_translation Γ h ha C z a ha' hc hs
  refine ⟨B,hB,fun n u => ?_⟩
  have hh := mollify_error_radius (ThinPartEuclideanH1.localizedValue Γ h ha C z a ha' hc u)
    (B*‖u‖) (mul_nonneg hB (norm_nonneg _))
    (fun b => by simpa only [mul_assoc] using hbound u b) n
  simpa only [mul_assoc] using hh

include hs in
/-- A single index makes the actual smoothing error small relative to H1 norm for every input. -/
theorem localized_mollify_uniform :
    letI := scalarNormedGroup C ha
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ u : ScalarH1 C ha,
      ‖mollify n (ThinPartEuclideanH1.localizedValue Γ h ha C z a ha' hc u)-
        ThinPartEuclideanH1.localizedValue Γ h ha C z a ha' hc u‖ ≤ ε*‖u‖ := by
  letI := scalarNormedGroup C ha
  obtain ⟨B,hB,hbound⟩ := localized_mollify_error Γ h ha C z a ha' hc hs
  intro ε hε
  have ht : Tendsto (fun n : ℕ => (1/((n : ℝ)+1))*B) atTop (𝓝 0) := by
    have hbase := ThinPartLocalRigidity.bump_radius.mul_const B
    have he : (fun n : ℕ => (ThinPartLocalRigidity.bump n).rOut*B) =
        fun n : ℕ => (1/((n : ℝ)+1))*B := by funext n; rfl
    rw [he] at hbase
    simpa only [zero_mul] using hbase
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hε))
  refine ⟨N,fun n hn u => (hbound n u).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (hN n hn).le (norm_nonneg _)

/-- Genuine cyclic nonzero localized data realize the actual quantitative mollifier rate. -/
theorem genuine_cyclic_mollifier_rate :
    let Γ := periodGroup 1
    let h := ThinPartAmbientCharts.cyclic_localDisjoint 1
    let ha := ThinPartAmbientCharts.cyclic_analytic 1
    let C := ThinPartAmbientL2.canonicalCover Γ h
    ∃ (z : ℍ) (a : Plane → ℝ) (ha' : ContDiff ℝ 1 a) (hc : HasCompactSupport a)
      (hs : tsupport a ⊆ (localChart Γ h z).target) (u : ScalarH1 C ha),
      let f := ThinPartEuclideanH1.localizedValue Γ h ha C z a ha' hc u
      f ≠ 0 ∧ ∃ A : ℝ, 0 ≤ A ∧ ∀ n : ℕ, ‖mollify n f-f‖ ≤ (1/((n : ℝ)+1))*A := by
  obtain ⟨z,a,ha',hc,hs,u,hu⟩ := ThinPartEuclideanH1.genuine_cyclic_localization
  let Γ := periodGroup 1
  let h := ThinPartAmbientCharts.cyclic_localDisjoint 1
  let ha := ThinPartAmbientCharts.cyclic_analytic 1
  let C := ThinPartAmbientL2.canonicalCover Γ h
  letI := scalarNormedGroup C ha
  obtain ⟨B,hB,hbound⟩ := localized_mollify_error Γ h ha C z a ha' hc hs
  refine ⟨z,a,ha',hc,hs,u,hu,B*‖u‖,mul_nonneg hB (norm_nonneg _),fun n => ?_⟩
  simpa only [mul_assoc] using hbound n u

end Bolza.ThinPartMollifierError
