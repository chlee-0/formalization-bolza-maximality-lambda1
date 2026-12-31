/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartEuclideanSmoothing

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartEuclideanApproximation
open Topology MeasureTheory Set Filter Metric ContinuousLinearMap
open scoped ENNReal ContDiff Convolution Pointwise
open ThinPartFermi ThinPartEuclideanSmoothing
local notation "M" => (lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)

/-- Fatou lower semicontinuity on actual Euclidean L2 classes, with a literal real bound. -/
theorem ae_limit_norm_le (F : ℕ → L2) (f : L2) (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ n, ‖F n‖ ≤ B)
    (ht : ∀ᵐ x, Tendsto (fun n => F n x) atTop (𝓝 (f x))) : ‖f‖ ≤ B := by
  have he : eLpNorm (f : Plane → ℝ) 2 volume ≤ ENNReal.ofReal B :=
    Lp.eLpNorm_le_of_ae_tendsto
      (Eventually.of_forall (fun n => by
        simpa only [← Lp.enorm_def, ← ofReal_norm] using ENNReal.ofReal_le_ofReal (hb n)))
      (fun n => Lp.aestronglyMeasurable (F n)) (Lp.aestronglyMeasurable f) ht
  have he' : ENNReal.ofReal ‖f‖ ≤ ENNReal.ofReal B := by
    simpa only [← Lp.enorm_def, ← ofReal_norm] using he
  exact (ENNReal.ofReal_le_ofReal_iff hB).mp he'

/-- For actual L2 classes, a.e. convergence and the limit's norm bound imply strong convergence.
The proof uses Fatou on sums and the Hilbert parallelogram identity; no dominating function
or finite-volume hypothesis is imposed. -/
theorem strong_of_ae_contraction (F : ℕ → L2) (f : L2)
    (hb : ∀ n, ‖F n‖ ≤ ‖f‖)
    (ht : ∀ᵐ x, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    Tendsto F atTop (𝓝 f) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_contra! hbad
  choose j hj hjbad using hbad
  have hjt : Tendsto j atTop atTop := tendsto_atTop_mono hj tendsto_id
  have herr (n : ℕ) : ε ≤ ‖F (j n)-f‖ := by
    simpa only [dist_eq_norm] using hjbad n
  let D : ℝ := 4*‖f‖^2-ε^2
  have hsquare (n : ℕ) : ‖F (j n)+f‖^2 ≤ D := by
    have hp := parallelogram_law_with_norm ℝ (F (j n)) f
    have h1 := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hb (j n))
    have h2 := (sq_le_sq₀ hε.le (norm_nonneg _)).mpr (herr n)
    dsimp [D]
    nlinarith
  have hD : 0 ≤ D := (sq_nonneg _).trans (hsquare 0)
  have hbound (n : ℕ) : ‖F (j n)+f‖ ≤ Real.sqrt D := by
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hD]
    exact hsquare n
  have hsum : ∀ᵐ x, Tendsto (fun n => (F (j n)+f) x) atTop (𝓝 ((f+f) x)) := by
    have hae : ∀ᵐ x, ∀ n, (F (j n)+f) x = F (j n) x+f x :=
      ae_all_iff.mpr (fun n => Lp.coeFn_add _ _)
    filter_upwards [ht,hae,Lp.coeFn_add f f] with x hx he he'
    rw [he']
    exact ((hx.comp hjt).add tendsto_const_nhds).congr (fun n => (he n).symm)
  have hlim := ae_limit_norm_le (fun n => F (j n)+f) (f+f) (Real.sqrt D)
    (Real.sqrt_nonneg _) hbound hsum
  have hnorm : ‖f+f‖ = 2*‖f‖ := by rw [← two_smul ℝ f,norm_smul]; norm_num
  rw [hnorm] at hlim
  have hh := (sq_le_sq₀ (by positivity : 0 ≤ 2*‖f‖) (Real.sqrt_nonneg D)).mpr hlim
  rw [Real.sq_sqrt hD] at hh
  dsimp [D] at hh
  nlinarith [sq_pos_of_pos hε]

/-- The actual normalized mollifiers converge strongly on every Euclidean L2 value. -/
theorem mollify_tendsto (f : L2) : Tendsto (fun n => mollify n f) atTop (𝓝 f) :=
  strong_of_ae_contraction _ f (fun n => mollify_norm n f) (mollify_tendsto_ae f)

/-- Literal L2 approximation error tends to zero for each original value. -/
theorem mollify_error_tendsto (f : L2) :
    Tendsto (fun n => ‖mollify n f-f‖) atTop (𝓝 0) := by
  simpa only [sub_self,norm_zero] using ((mollify_tendsto f).sub (tendsto_const_nhds (x := f))).norm

/-- Every nonzero value has eventually nonzero mollifications, with a positive mass bound. -/
theorem mollify_eventually_nonzero (f : L2) (hf : f ≠ 0) :
    ∀ᶠ n in atTop, ‖f‖/2 < ‖mollify n f‖ ∧ mollify n f ≠ 0 := by
  have hp : 0 < ‖f‖ := norm_pos_iff.mpr hf
  have he := ((mollify_tendsto f).norm).eventually (lt_mem_nhds (by linarith : ‖f‖/2 < ‖f‖))
  filter_upwards [he] with n hn
  refine ⟨hn,?_⟩
  intro hz
  rw [hz,norm_zero] at hn
  linarith

open scoped UpperHalfPlane Manifold
open ThinPartEmbeddedCollar ThinPartAmbientCharts ThinPartAmbientScalarH1
variable (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
variable (C : ThinPartAmbientL2.Cover Γ h) (z : ℍ) (a : Plane → ℝ)
variable (ha' : ContDiff ℝ 1 a) (hc : HasCompactSupport a)
variable (hs : tsupport a ⊆ (localChart Γ h z).target)

/-- Actual localized weak values converge in L2, with no classical derivative premise. -/
theorem localized_value_tendsto (u : ScalarH1 C ha) :
    Tendsto (fun n => mollify n (ThinPartEuclideanH1.localizedValue Γ h ha C z a ha' hc u))
      atTop (𝓝 (ThinPartEuclideanH1.localizedValue Γ h ha C z a ha' hc u)) :=
  mollify_tendsto _

/-- The selected full-plane weak derivative loads also converge strongly in L2. -/
theorem localized_derivative_tendsto (v : Plane) (u : ScalarH1 C ha) :
    Tendsto (fun n => mollify n (ThinPartEuclideanH1.localizedDerivative Γ h ha C z a ha' hc hs v u))
      atTop (𝓝 (ThinPartEuclideanH1.localizedDerivative Γ h ha C z a ha' hc hs v u)) :=
  mollify_tendsto _

/-- Smooth localized values approximate the value and any finite family of weak directions
simultaneously, in the literal sum of their L2 errors. This is pointwise in the H1 input. -/
theorem localized_finite_error_tendsto {ι : Type*} (s : Finset ι) (v : ι → Plane) (u : ScalarH1 C ha) :
    Tendsto (fun n =>
      ‖mollify n (ThinPartEuclideanH1.localizedValue Γ h ha C z a ha' hc u)-
        ThinPartEuclideanH1.localizedValue Γ h ha C z a ha' hc u‖+
      ∑ i ∈ s, ‖mollify n (ThinPartEuclideanH1.localizedDerivative Γ h ha C z a ha' hc hs (v i) u)-
        ThinPartEuclideanH1.localizedDerivative Γ h ha C z a ha' hc hs (v i) u‖)
      atTop (𝓝 0) := by
  have hsum := tendsto_finsetSum s (fun i hi =>
    mollify_error_tendsto (ThinPartEuclideanH1.localizedDerivative Γ h ha C z a ha' hc hs (v i) u))
  simpa using (mollify_error_tendsto (ThinPartEuclideanH1.localizedValue Γ h ha C z a ha' hc u)).add hsum

/-- The approximating functions are literal smooth convolutions, rather than selected L2 representatives. -/
def localizedSmooth (n : ℕ) (u : ScalarH1 C ha) : Plane → ℝ :=
  ThinPartEuclideanH1.localizedValue Γ h ha C z a ha' hc u ⋆[M,volume]
    (ThinPartLocalRigidity.bump n).normed volume

/-- Every approximant is actually smooth and compactly supported and represents its L2 mollification. -/
theorem localizedSmooth_properties (n : ℕ) (u : ScalarH1 C ha) :
    ContDiff ℝ ∞ (localizedSmooth Γ h ha C z a ha' hc n u) ∧
    HasCompactSupport (localizedSmooth Γ h ha C z a ha' hc n u) ∧
    (∀ᵐ x, mollify n (ThinPartEuclideanH1.localizedValue Γ h ha C z a ha' hc u) x =
      localizedSmooth Γ h ha C z a ha' hc n u x) :=
  ⟨mollify_contDiff n _,
    localized_convolution_compact Γ h ha C z a ha' hc u _
      (ThinPartLocalRigidity.bump n).hasCompactSupport_normed,
    mollify_ae n _⟩

/-- The actual classical derivatives represent the strongly convergent mollified weak derivative loads. -/
theorem localizedSmooth_derivative (n : ℕ) (v : Plane) (u : ScalarH1 C ha) :
    ∀ᵐ x, mollify n (ThinPartEuclideanH1.localizedDerivative Γ h ha C z a ha' hc hs v u) x =
      fderiv ℝ (localizedSmooth Γ h ha C z a ha' hc n u) x v :=
  (localized_mollify_derivative Γ h ha C z a ha' hc hs n v u).1

/-- One actual compact set contains all smooth supports, uniformly in the mollifier index
and in the original complete H1 value. -/
theorem localizedSmooth_common_support :
    ∃ K : Set Plane, IsCompact K ∧ ∀ (n : ℕ) (u : ScalarH1 C ha),
      tsupport (localizedSmooth Γ h ha C z a ha' hc n u) ⊆ K := by
  refine ⟨closedBall 0 1+tsupport a,(isCompact_closedBall (0 : Plane) 1).add hc,?_⟩
  intro n u
  apply (localized_convolution_support Γ h ha C z a ha' hc u _
    (ThinPartLocalRigidity.bump n).hasCompactSupport_normed).trans
  apply add_subset_add_right
  rw [(ThinPartLocalRigidity.bump n).tsupport_normed_eq]
  apply closedBall_subset_closedBall
  dsimp [ThinPartLocalRigidity.bump]
  exact (div_le_one (by positivity : 0 < (n : ℝ)+1)).mpr (by
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith)

/-- For every actual localized H1 value, genuine compact smooth functions approximate its
value and finitely many selected weak derivatives simultaneously in Euclidean L2. -/
theorem localized_smooth_approximation {ι : Type*} (s : Finset ι) (v : ι → Plane)
    (u : ScalarH1 C ha) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N,
      ContDiff ℝ ∞ (localizedSmooth Γ h ha C z a ha' hc n u) ∧
      HasCompactSupport (localizedSmooth Γ h ha C z a ha' hc n u) ∧
      (∀ᵐ x, mollify n (ThinPartEuclideanH1.localizedValue Γ h ha C z a ha' hc u) x =
        localizedSmooth Γ h ha C z a ha' hc n u x) ∧
      (∀ i ∈ s, ∀ᵐ x,
        mollify n (ThinPartEuclideanH1.localizedDerivative Γ h ha C z a ha' hc hs (v i) u) x =
          fderiv ℝ (localizedSmooth Γ h ha C z a ha' hc n u) x (v i)) ∧
      ‖mollify n (ThinPartEuclideanH1.localizedValue Γ h ha C z a ha' hc u)-
        ThinPartEuclideanH1.localizedValue Γ h ha C z a ha' hc u‖+
      ∑ i ∈ s, ‖mollify n (ThinPartEuclideanH1.localizedDerivative Γ h ha C z a ha' hc hs (v i) u)-
        ThinPartEuclideanH1.localizedDerivative Γ h ha C z a ha' hc hs (v i) u‖ < ε := by
  have he := (localized_finite_error_tendsto Γ h ha C z a ha' hc hs s v u).eventually
    (gt_mem_nhds hε)
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨hsm,hcp,hae⟩ := localizedSmooth_properties Γ h ha C z a ha' hc n u
  exact ⟨hsm,hcp,hae,fun i hi => localizedSmooth_derivative Γ h ha C z a ha' hc hs n (v i) u,hN n hn⟩

/-- Genuine cyclic localized values have strong smooth approximation and eventually positive mass. -/
theorem genuine_cyclic_strong_approximation :
    let Γ := periodGroup 1
    let h := ThinPartAmbientCharts.cyclic_localDisjoint 1
    let ha := ThinPartAmbientCharts.cyclic_analytic 1
    let C := ThinPartAmbientL2.canonicalCover Γ h
    ∃ (z : ℍ) (a : Plane → ℝ) (ha' : ContDiff ℝ 1 a) (hc : HasCompactSupport a)
      (hs : tsupport a ⊆ (localChart Γ h z).target) (u : ScalarH1 C ha),
      let f := ThinPartEuclideanH1.localizedValue Γ h ha C z a ha' hc u
      f ≠ 0 ∧ Tendsto (fun n => mollify n f) atTop (𝓝 f) ∧
        ∀ᶠ n in atTop, ‖f‖/2 < ‖mollify n f‖ ∧ mollify n f ≠ 0 := by
  obtain ⟨z,a,ha',hc,hs,u,hu⟩ := ThinPartEuclideanH1.genuine_cyclic_localization
  exact ⟨z,a,ha',hc,hs,u,hu,mollify_tendsto _,mollify_eventually_nonzero _ hu⟩

end Bolza.ThinPartEuclideanApproximation
