/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartEuclideanH1

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartEuclideanSmoothing
open Topology MeasureTheory Set Filter Metric ContinuousLinearMap
open scoped ENNReal ContDiff Convolution Pointwise
open ThinPartFermi
local notation "M" => (lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)
local instance planeHaar : Measure.IsAddHaarMeasure (volume : Measure Plane) := by
  change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod volume)
  infer_instance
abbrev L2 := Lp ℝ 2 (volume : Measure Plane)

/-- Ordinary Euclidean L2 mass is the literal square integral. -/
theorem norm_sq (f : L2) : ‖f‖^2 = ∫ x, (f x)^2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards with x
  simp [pow_two]

/-- Reflect a genuine L2 kernel through a point using actual Haar invariance. -/
def reflected (x : Plane) (k : L2) : L2 :=
  Lp.compMeasurePreserving (fun y => x-y) ((volume : Measure Plane).measurePreserving_sub_left x) k

theorem reflected_ae (x : Plane) (k : L2) : ∀ᵐ y, reflected x k y = k (x-y) :=
  Lp.coeFn_compMeasurePreserving k ((volume : Measure Plane).measurePreserving_sub_left x)

theorem reflected_norm (x : Plane) (k : L2) : ‖reflected x k‖ = ‖k‖ :=
  Lp.norm_compMeasurePreserving k ((volume : Measure Plane).measurePreserving_sub_left x)

/-- Convolution at every point is an actual Hilbert pairing of two L2 classes. -/
theorem convolution_inner (f k : L2) (x : Plane) :
    (f ⋆[M,volume] k) x = inner ℝ f (reflected x k) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [reflected_ae x k] with y hy
  change f y*k (x-y) = reflected x k y*f y
  rw [hy,mul_comm]

/-- Pointwise smoothing bounds depend on L2 kernel mass, not pointwise H1 values. -/
theorem convolution_bound (f k : L2) (x : Plane) :
    ‖(f ⋆[M,volume] k) x‖ ≤ ‖f‖*‖k‖ := by
  rw [convolution_inner]
  simpa only [reflected_norm] using norm_inner_le_norm f (reflected x k)

/-- Every compact continuous scalar kernel has an actual L2 class. -/
def kernel (k : Plane → ℝ) (hk : Continuous k) (hc : HasCompactSupport k) : L2 :=
  (ThinPartEuclideanH1.compact_euclidean k hk hc).1.toLp k

theorem kernel_ae (k : Plane → ℝ) (hk : Continuous k) (hc : HasCompactSupport k) :
    ∀ᵐ x, kernel k hk hc x = k x :=
  (ThinPartEuclideanH1.compact_euclidean k hk hc).1.coeFn_toLp

/-- Kernel representatives can be exchanged everywhere in convolution. -/
theorem convolution_kernel (f : L2) (k : Plane → ℝ) (hk : Continuous k) (hc : HasCompactSupport k) :
    (f ⋆[M,volume] kernel k hk hc) = f ⋆[M,volume] k :=
  convolution_congr M Filter.EventuallyEq.rfl (kernel_ae k hk hc)

/-- A compact continuous genuine kernel smooths every L2 value continuously. -/
theorem convolution_continuous (f : L2) (k : Plane → ℝ) (hk : Continuous k) (hc : HasCompactSupport k) :
    Continuous (f ⋆[M,volume] k) :=
  hc.continuous_convolution_right M ((Lp.memLp f).locallyIntegrable (by norm_num)) hk

/-- Full directional weak derivatives commute pointwise with actual compact C1 smoothing. -/
theorem convolution_weak_derivative (f g : L2) (v : Plane) (k : Plane → ℝ)
    (hk : ContDiff ℝ 1 k) (hc : HasCompactSupport k)
    (hw : ∀ φ : Plane → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      (∫ y, f y*fderiv ℝ φ y v) = -(∫ y, g y*φ y)) (x : Plane) :
    fderiv ℝ (f ⋆[M,volume] k) x v = (g ⋆[M,volume] k) x := by
  have hf := (Lp.memLp f).locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hd := hc.hasFDerivAt_convolution_right M hf hk x
  have he := congrArg (fun A : Plane →L[ℝ] ℝ => A v) hd.fderiv
  rw [he,convolution_precompR_apply M hf (hc.fderiv ℝ) (hk.continuous_fderiv one_ne_zero)]
  change (∫ y, f y*fderiv ℝ k (x-y) v) = ∫ y, g y*k (x-y)
  have ht : ContDiff ℝ 1 (fun y : Plane => k (x-y)) := hk.comp (contDiff_const.sub contDiff_id)
  have htc : HasCompactSupport (fun y : Plane => k (x-y)) := hc.comp_homeomorph (Homeomorph.subLeft x)
  have hder (y : Plane) : fderiv ℝ (fun t : Plane => k (x-t)) y v = -fderiv ℝ k (x-y) v := by
    have hh := (hk.differentiable one_ne_zero (x-y)).hasFDerivAt.comp y
      ((hasFDerivAt_const x y).sub (hasFDerivAt_id y))
    have hh' : HasFDerivAt (fun t : Plane => k (x-t))
        ((fderiv ℝ k (x-y)).comp (0-ContinuousLinearMap.id ℝ Plane)) y := by
      apply hh.congr_of_eventuallyEq
      filter_upwards with t
      rfl
    have he := congrArg (fun A : Plane →L[ℝ] ℝ => A v) hh'.fderiv
    simpa using he
  have hweak := hw _ ht htc
  simp_rw [hder,mul_neg,integral_neg] at hweak
  linarith

/-- The square convolution used to dominate a normalized smoothing is genuinely integrable. -/
theorem square_convolution_integrable (f : L2) (k : Plane → ℝ) (hk : Continuous k) (hc : HasCompactSupport k) :
    Integrable ((fun y => (f y)^2) ⋆[M,volume] k) volume := by
  have hf := (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  exact hf.integrable_convolution M (hk.integrable_of_hasCompactSupport hc)

/-- A direct variance identity proves Jensen for each literal normalized nonnegative convolution. -/
theorem convolution_sq_le (f : L2) (k : Plane → ℝ) (hk : Continuous k) (hc : HasCompactSupport k)
    (hpos : ∀ x, 0 ≤ k x) (hmass : (∫ x, k x) = 1) (x : Plane) :
    ((f ⋆[M,volume] k) x)^2 ≤ ((fun y => (f y)^2) ⋆[M,volume] k) x := by
  let a := (f ⋆[M,volume] k) x
  let W : Plane → ℝ := fun y => k (x-y)
  have hW : Integrable W volume :=
    ((volume : Measure Plane).measurePreserving_sub_left x).integrable_comp_of_integrable
      (hk.integrable_of_hasCompactSupport hc)
  have iW : (∫ y, W y) = 1 :=
    (((volume : Measure Plane).measurePreserving_sub_left x).integral_comp (Homeomorph.subLeft x).measurableEmbedding k).trans hmass
  have i1 : Integrable (fun y => f y*W y) volume :=
    (ConvolutionExists.of_memLp_memLp M (Lp.memLp f) (ThinPartEuclideanH1.compact_euclidean k hk hc).1 x)
  have hf2 := (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  have i2 : Integrable (fun y => (f y)^2*W y) volume :=
    (ConvolutionExists.of_memLp_memLp M (memLp_one_iff_integrable.mpr hf2) (ThinPartEuclideanH1.compact_euclidean k hk hc).2 x)
  have hQ : (fun y => (f y-a)^2*W y) =
      fun y => (f y)^2*W y-(2*a)*(f y*W y)+a^2*W y := by funext y; ring
  have hnon : 0 ≤ ∫ y, (f y-a)^2*W y := integral_nonneg (fun y => mul_nonneg (sq_nonneg _) (hpos _))
  have iC : Integrable (fun y => (2*a)*(f y*W y)) volume := i1.const_mul (2*a)
  have iA : Integrable (fun y => (f y)^2*W y-(2*a)*(f y*W y)) volume := i2.sub iC
  have iB : Integrable (fun y => a^2*W y) volume := hW.const_mul (a^2)
  rw [hQ,integral_add iA iB,integral_sub i2 iC,
    integral_const_mul,integral_const_mul,iW] at hnon
  have hI : (∫ y, f y*W y) = a := rfl
  rw [hI] at hnon
  change a^2 ≤ ∫ y, (f y)^2*W y
  nlinarith

/-- Every normalized nonnegative compact kernel is an actual Euclidean L2 contraction. -/
theorem convolution_memLp_norm (f : L2) (k : Plane → ℝ) (hk : Continuous k) (hc : HasCompactSupport k)
    (hpos : ∀ x, 0 ≤ k x) (hmass : (∫ x, k x) = 1) :
    MemLp (f ⋆[M,volume] k) 2 volume ∧
      ∫ x, ((f ⋆[M,volume] k) x)^2 ≤ ‖f‖^2 := by
  have hF := square_convolution_integrable f k hk hc
  have hS : Integrable (fun x => ((f ⋆[M,volume] k) x)^2) volume := by
    apply hF.mono' ((convolution_continuous f k hk hc).pow 2).aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact convolution_sq_le f k hk hc hpos hmass x
  refine ⟨(memLp_two_iff_integrable_sq (convolution_continuous f k hk hc).aestronglyMeasurable).mpr hS,?_⟩
  calc
    _ ≤ ∫ x, ((fun y => (f y)^2) ⋆[M,volume] k) x :=
      integral_mono hS hF (convolution_sq_le f k hk hc hpos hmass)
    _ = (∫ y, (f y)^2)*(∫ x, k x) := integral_convolution M
      ((memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable f)).mp (Lp.memLp f))
      (hk.integrable_of_hasCompactSupport hc)
    _ = ‖f‖^2 := by rw [hmass,mul_one,← norm_sq]

/-- The normalized convolution as a genuine L2 class. -/
def smoothing (k : Plane → ℝ) (hk : Continuous k) (hc : HasCompactSupport k)
    (hpos : ∀ x, 0 ≤ k x) (hmass : (∫ x, k x) = 1) (f : L2) : L2 :=
  (convolution_memLp_norm f k hk hc hpos hmass).1.toLp _

theorem smoothing_ae (k : Plane → ℝ) (hk : Continuous k) (hc : HasCompactSupport k)
    (hpos : ∀ x, 0 ≤ k x) (hmass : (∫ x, k x) = 1) (f : L2) :
    ∀ᵐ x, smoothing k hk hc hpos hmass f x = (f ⋆[M,volume] k) x :=
  (convolution_memLp_norm f k hk hc hpos hmass).1.coeFn_toLp

/-- The contraction estimate is on actual L2 classes. -/
theorem smoothing_norm (k : Plane → ℝ) (hk : Continuous k) (hc : HasCompactSupport k)
    (hpos : ∀ x, 0 ≤ k x) (hmass : (∫ x, k x) = 1) (f : L2) :
    ‖smoothing k hk hc hpos hmass f‖ ≤ ‖f‖ := by
  have hn : ‖smoothing k hk hc hpos hmass f‖^2 = ∫ x, ((f ⋆[M,volume] k) x)^2 := by
    rw [norm_sq]
    apply integral_congr_ae
    filter_upwards [smoothing_ae k hk hc hpos hmass f] with x hx
    rw [hx]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [hn]
  exact (convolution_memLp_norm f k hk hc hpos hmass).2

/-- Normalized smoothing is a literal real linear map on the actual Euclidean L2 carrier. -/
def smoothingLinear (k : Plane → ℝ) (hk : Continuous k) (hc : HasCompactSupport k)
    (hpos : ∀ x, 0 ≤ k x) (hmass : (∫ x, k x) = 1) : L2 →ₗ[ℝ] L2 where
  toFun := smoothing k hk hc hpos hmass
  map_add' f g := by
    apply Lp.ext
    have he := convolution_congr M (Lp.coeFn_add f g) (Filter.EventuallyEq.rfl (f := k))
    have hadd := (ConvolutionExists.of_memLp_memLp M (Lp.memLp f)
      (ThinPartEuclideanH1.compact_euclidean k hk hc).1).add_distrib
      (ConvolutionExists.of_memLp_memLp M (Lp.memLp g) (ThinPartEuclideanH1.compact_euclidean k hk hc).1)
    filter_upwards [smoothing_ae k hk hc hpos hmass (f+g),smoothing_ae k hk hc hpos hmass f,
      smoothing_ae k hk hc hpos hmass g,Lp.coeFn_add (smoothing k hk hc hpos hmass f)
        (smoothing k hk hc hpos hmass g)] with x hx hf hg hsum
    rw [hx,hsum,Pi.add_apply,hf,hg,he,hadd,Pi.add_apply]
  map_smul' t f := by
    apply Lp.ext
    have he := convolution_congr M (Lp.coeFn_smul t f) (Filter.EventuallyEq.rfl (f := k))
    have hs : (t • (f : Plane → ℝ)) ⋆[M,volume] k = t • ((f : Plane → ℝ) ⋆[M,volume] k) := smul_convolution
    filter_upwards [smoothing_ae k hk hc hpos hmass (t • f),smoothing_ae k hk hc hpos hmass f,
      Lp.coeFn_smul t (smoothing k hk hc hpos hmass f)] with x hx hf hsum
    change smoothing k hk hc hpos hmass (t • f) x = (t • smoothing k hk hc hpos hmass f) x
    rw [hx,hsum,Pi.smul_apply,hf,he,hs,Pi.smul_apply]

/-- The constructed smoothing operator is a contraction continuous linear map. -/
def smoothingCLM (k : Plane → ℝ) (hk : Continuous k) (hc : HasCompactSupport k)
    (hpos : ∀ x, 0 ≤ k x) (hmass : (∫ x, k x) = 1) : L2 →L[ℝ] L2 :=
  (smoothingLinear k hk hc hpos hmass).mkContinuous 1 (by
    intro f
    change ‖smoothing k hk hc hpos hmass f‖ ≤ 1*‖f‖
    simpa only [one_mul] using smoothing_norm k hk hc hpos hmass f)

theorem smoothingCLM_apply (k : Plane → ℝ) (hk : Continuous k) (hc : HasCompactSupport k)
    (hpos : ∀ x, 0 ≤ k x) (hmass : (∫ x, k x) = 1) (f : L2) :
    smoothingCLM k hk hc hpos hmass f = smoothing k hk hc hpos hmass f := rfl

/-- The earlier literal normed smooth bumps instantiate the actual L2 contraction. -/
def mollify (n : ℕ) (f : L2) : L2 :=
  smoothing ((ThinPartLocalRigidity.bump n).normed volume)
    ((ThinPartLocalRigidity.bump n).contDiff_normed (n := ⊤)).continuous
    (ThinPartLocalRigidity.bump n).hasCompactSupport_normed
    (ThinPartLocalRigidity.bump n).nonneg_normed
    (ThinPartLocalRigidity.bump n).integral_normed f

theorem mollify_ae (n : ℕ) (f : L2) :
    ∀ᵐ x, mollify n f x = (f ⋆[M,volume] (ThinPartLocalRigidity.bump n).normed volume) x := by
  unfold mollify
  exact smoothing_ae _ _ _ _ _ f

theorem mollify_norm (n : ℕ) (f : L2) : ‖mollify n f‖ ≤ ‖f‖ := by
  unfold mollify
  exact smoothing_norm _ _ _ _ _ f

/-- Every actual normalized mollification has a smooth classical representative. -/
theorem mollify_contDiff (n : ℕ) (f : L2) :
    ContDiff ℝ ∞ (f ⋆[M,volume] (ThinPartLocalRigidity.bump n).normed volume) :=
  (ThinPartLocalRigidity.bump n).hasCompactSupport_normed.contDiff_convolution_right M
    ((Lp.memLp f).locallyIntegrable (by norm_num)) (ThinPartLocalRigidity.bump n).contDiff_normed

/-- Actual normalized mollifications converge a.e. to each original L2 value. -/
theorem mollify_tendsto_ae (f : L2) :
    ∀ᵐ x, Tendsto (fun n => mollify n f x) atTop (𝓝 (f x)) := by
  have hc := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (μ := (volume : Measure Plane)) ThinPartLocalRigidity.bump_radius
    (Eventually.of_forall (fun n => (show (ThinPartLocalRigidity.bump n).rOut ≤ 2*(ThinPartLocalRigidity.bump n).rIn by
      dsimp [ThinPartLocalRigidity.bump]; linarith))) ((Lp.memLp f).locallyIntegrable (by norm_num))
  have he : ∀ᵐ x, ∀ n, mollify n f x = (f ⋆[M,volume] (ThinPartLocalRigidity.bump n).normed volume) x :=
    (ae_all_iff).mpr (fun n => mollify_ae n f)
  filter_upwards [hc,he] with x hx heq
  apply hx.congr'
  filter_upwards with n
  rw [heq n]
  exact congrFun (convolution_symm (f := (ThinPartLocalRigidity.bump n).normed volume) (f' := (f : Plane → ℝ)) M
    (ContinuousLinearMap.ext (fun u => ContinuousLinearMap.ext (fun v => by
      change v*u = u*v
      exact mul_comm v u)))) x

/-- The normalized smoothing sequence cannot annihilate any nonzero actual L2 value. -/
theorem exists_mollify_ne_zero (f : L2) (hf : f ≠ 0) : ∃ n, mollify n f ≠ 0 := by
  by_contra hn
  have hz : ∀ n, mollify n f = 0 := by simpa only [not_exists,not_not] using hn
  apply hf
  apply Lp.ext
  filter_upwards [mollify_tendsto_ae f] with x hx
  have he : (fun n => mollify n f x) = fun _ : ℕ => (0 : L2) x := by funext n; rw [hz n]
  rw [he] at hx
  exact tendsto_nhds_unique hx tendsto_const_nhds

open scoped UpperHalfPlane Manifold
open ThinPartEmbeddedCollar ThinPartAmbientCharts ThinPartAmbientScalarH1
local notation "P" => 𝓘(ℝ,Plane)
variable (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
variable (C : ThinPartAmbientL2.Cover Γ h) (z : ℍ) (a : Plane → ℝ)
variable (ha' : ContDiff ℝ 1 a) (hc : HasCompactSupport a)
variable (hs : tsupport a ⊆ (localChart Γ h z).target)

/-- Actual selected localized H1 derivatives differentiate their genuine smooth convolutions pointwise. -/
theorem localized_convolution_derivative (v : Plane) (u : ScalarH1 C ha)
    (k : Plane → ℝ) (hk : ContDiff ℝ 1 k) (hkc : HasCompactSupport k) (x : Plane) :
    fderiv ℝ (ThinPartEuclideanH1.localizedValue Γ h ha C z a ha' hc u ⋆[M,volume] k) x v =
      (ThinPartEuclideanH1.localizedDerivative Γ h ha C z a ha' hc hs v u ⋆[M,volume] k) x :=
  convolution_weak_derivative _ _ v k hk hkc (fun f hf hfc =>
    (ThinPartEuclideanH1.localized_weak Γ h ha C z a ha' hc hs v u f hf hfc).2.2) x

/-- Actual mollified weak derivatives are classical derivatives and their Euclidean L2 norms contract. -/
theorem localized_mollify_derivative (n : ℕ) (v : Plane) (u : ScalarH1 C ha) :
    (∀ᵐ x, mollify n (ThinPartEuclideanH1.localizedDerivative Γ h ha C z a ha' hc hs v u) x =
      fderiv ℝ (ThinPartEuclideanH1.localizedValue Γ h ha C z a ha' hc u ⋆[M,volume]
        (ThinPartLocalRigidity.bump n).normed volume) x v) ∧
    ‖mollify n (ThinPartEuclideanH1.localizedDerivative Γ h ha C z a ha' hc hs v u)‖ ≤
      ‖ThinPartEuclideanH1.localizedDerivative Γ h ha C z a ha' hc hs v u‖ := by
  refine ⟨?_,mollify_norm n _⟩
  filter_upwards [mollify_ae n (ThinPartEuclideanH1.localizedDerivative Γ h ha C z a ha' hc hs v u)] with x hx
  exact hx.trans (localized_convolution_derivative Γ h ha C z a ha' hc hs v u
    ((ThinPartLocalRigidity.bump n).normed volume) (ThinPartLocalRigidity.bump n).contDiff_normed
    (ThinPartLocalRigidity.bump n).hasCompactSupport_normed x).symm

include hs in
/-- Fixed-kernel smoothing values and classical directional derivatives have a uniform actual H1 bound. -/
theorem localized_convolution_bounded (v : Plane) (k : Plane → ℝ) (hk : ContDiff ℝ 1 k)
    (hkc : HasCompactSupport k) :
    letI := scalarNormedGroup C ha
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (u : ScalarH1 C ha) (x : Plane),
      ‖(ThinPartEuclideanH1.localizedValue Γ h ha C z a ha' hc u ⋆[M,volume] k) x‖+
      ‖fderiv ℝ (ThinPartEuclideanH1.localizedValue Γ h ha C z a ha' hc u ⋆[M,volume] k) x v‖ ≤ B*‖u‖ := by
  letI := scalarNormedGroup C ha
  obtain ⟨B,hB,hbound⟩ := ThinPartEuclideanH1.localized_bounded Γ h ha C z a ha' hc hs v
  let K := kernel k hk.continuous hkc
  refine ⟨B*‖K‖,mul_nonneg hB (norm_nonneg _),?_⟩
  intro u x
  rw [localized_convolution_derivative Γ h ha C z a ha' hc hs v u k hk hkc x]
  have h1 := convolution_bound (ThinPartEuclideanH1.localizedValue Γ h ha C z a ha' hc u) K x
  have h2 := convolution_bound (ThinPartEuclideanH1.localizedDerivative Γ h ha C z a ha' hc hs v u) K x
  have hkernel := convolution_kernel (ThinPartEuclideanH1.localizedValue Γ h ha C z a ha' hc u) k hk.continuous hkc
  have hkernel' := convolution_kernel (ThinPartEuclideanH1.localizedDerivative Γ h ha C z a ha' hc hs v u) k hk.continuous hkc
  change ‖(_ ⋆[M,volume] kernel k hk.continuous hkc) x‖ ≤ _ at h1
  change ‖(_ ⋆[M,volume] kernel k hk.continuous hkc) x‖ ≤ _ at h2
  rw [hkernel] at h1
  rw [hkernel'] at h2
  nlinarith [mul_le_mul_of_nonneg_right (hbound u) (norm_nonneg K)]

/-- Choose a literally compact representative of each already proved localized L2 value. -/
def localizedFunction (u : ScalarH1 C ha) : Plane → ℝ :=
  (tsupport a).indicator (ThinPartEuclideanH1.localizedValue Γ h ha C z a ha' hc u)

theorem localizedFunction_ae (u : ScalarH1 C ha) :
    localizedFunction Γ h ha C z a ha' hc u =ᵐ[volume] ThinPartEuclideanH1.localizedValue Γ h ha C z a ha' hc u := by
  filter_upwards [ThinPartEuclideanH1.localizedValue_ae Γ h ha C z a ha' hc u] with x hx
  by_cases ha0 : x ∈ tsupport a
  · exact indicator_of_mem ha0 _
  · rw [localizedFunction,indicator_of_notMem ha0,hx,image_eq_zero_of_notMem_tsupport ha0,zero_mul]

theorem localizedFunction_support (u : ScalarH1 C ha) :
    tsupport (localizedFunction Γ h ha C z a ha' hc u) ⊆ tsupport a := by
  apply closure_minimal ?_ (isClosed_tsupport a)
  intro x hx
  by_contra hn
  exact hx (indicator_of_notMem hn _)

/-- One fixed compact set contains every smoothed localized support, independently of the H1 value. -/
theorem localized_convolution_support (u : ScalarH1 C ha) (k : Plane → ℝ) (hkc : HasCompactSupport k) :
    tsupport (ThinPartEuclideanH1.localizedValue Γ h ha C z a ha' hc u ⋆[M,volume] k) ⊆
      tsupport k+tsupport a := by
  have he := convolution_congr M (localizedFunction_ae Γ h ha C z a ha' hc u) (Filter.EventuallyEq.rfl (f := k))
  rw [← he]
  apply closure_minimal
  · apply (support_convolution_subset_swap M).trans
    exact add_subset_add (subset_tsupport k)
      ((subset_tsupport _).trans (localizedFunction_support Γ h ha C z a ha' hc u))
  · exact (hkc.isCompact.add hc).isClosed

/-- Classical smoothed localized values have genuine compact support, despite selected L2 representatives. -/
theorem localized_convolution_compact (u : ScalarH1 C ha) (k : Plane → ℝ) (hkc : HasCompactSupport k) :
    HasCompactSupport (ThinPartEuclideanH1.localizedValue Γ h ha C z a ha' hc u ⋆[M,volume] k) := by
  have hf : HasCompactSupport (localizedFunction Γ h ha C z a ha' hc u) :=
    hc.of_isClosed_subset (isClosed_tsupport _) (localizedFunction_support Γ h ha C z a ha' hc u)
  have he := convolution_congr M (localizedFunction_ae Γ h ha C z a ha' hc u) (Filter.EventuallyEq.rfl (f := k))
  rw [← he]
  exact hf.convolution M hkc

/-- Genuine cyclic nonzero localized data survive at least one actual normalized L2 smoothing. -/
theorem genuine_cyclic_mollification :
    let Γ := periodGroup 1
    let h := ThinPartAmbientCharts.cyclic_localDisjoint 1
    let ha := ThinPartAmbientCharts.cyclic_analytic 1
    let C := ThinPartAmbientL2.canonicalCover Γ h
    ∃ (z : ℍ) (a : Plane → ℝ) (ha' : ContDiff ℝ 1 a) (hc : HasCompactSupport a)
      (hs : tsupport a ⊆ (localChart Γ h z).target) (u : ScalarH1 C ha) (n : ℕ),
      mollify n (ThinPartEuclideanH1.localizedValue Γ h ha C z a ha' hc u) ≠ 0 := by
  obtain ⟨z,a,ha',hc,hs,u,hu⟩ := ThinPartEuclideanH1.genuine_cyclic_localization
  obtain ⟨n,hn⟩ := exists_mollify_ne_zero _ hu
  exact ⟨z,a,ha',hc,hs,u,n,hn⟩

end Bolza.ThinPartEuclideanSmoothing
