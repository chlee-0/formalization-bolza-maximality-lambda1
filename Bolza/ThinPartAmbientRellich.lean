/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartLocalizedCompactness
public import Mathlib.Topology.UniformSpace.UniformEmbedding
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartAmbientRellich
open Topology MeasureTheory Set Filter Metric
open scoped UpperHalfPlane ENNReal NNReal ContDiff Manifold
open ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts ThinPartAmbientScalarH1
open ThinPartAmbientDivergence
local notation "P" => 𝓘(ℝ,Plane)
local notation "IR" => 𝓘(ℝ,ℝ)
variable (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)

include ha in
/-- Exact Gram mass for an actual scalar supported in one chart source. -/
theorem chart_square (z : ℍ) (f : ThinPartAmbientWeakGraph.Scalar Γ h)
    (hf : ∀ᵐ q ∂ThinPartAmbientVolume.metricVolume Γ h,
      q ∉ (localChart Γ h z).source → f q = 0) :
    ‖f‖^2 = ∫ p, Real.cosh p.1*(ThinPartEuclideanH1.scalarFunction Γ h z f p)^2 := by
  have hi := (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  have hh := ThinPartAmbientVolume.chart_integral Γ h ha z (fun q => (f q)^2)
    hi.aestronglyMeasurable.restrict
  have he : ((localChart Γ h z).symm : Plane → Ambient Γ) = projection Γ :=
    funext (localChart_symm Γ h z)
  rw [he] at hh
  have hp : (fun p => (ThinPartEuclideanH1.scalarFunction Γ h z f p)^2) =
      (localChart Γ h z).target.indicator (fun p => (f (projection Γ p))^2) := by
    funext p
    by_cases ht : p ∈ (localChart Γ h z).target
    · simp only [ThinPartEuclideanH1.scalarFunction,indicator_of_mem ht]
    · simp only [ThinPartEuclideanH1.scalarFunction,indicator_of_notMem ht,zero_pow (by norm_num : 2 ≠ 0)]
  calc
    _ = ∫ q, (f q)^2 ∂ThinPartAmbientVolume.metricVolume Γ h := ThinPartAmbientL2.scalar_norm_sq Γ h f
    _ = ∫ q in (localChart Γ h z).source, (f q)^2 ∂ThinPartAmbientVolume.metricVolume Γ h := by
      symm
      apply setIntegral_eq_integral_of_ae_compl_eq_zero
      filter_upwards [hf] with q hq hn
      rw [hq hn,zero_pow (by norm_num : 2 ≠ 0)]
    _ = ∫ p in (localChart Γ h z).target, (f (projection Γ p))^2
        ∂ThinPartAmbientVolume.coordinateVolume := hh.symm
    _ = ∫ p, (ThinPartEuclideanH1.scalarFunction Γ h z f p)^2
        ∂ThinPartAmbientVolume.coordinateVolume := by
      rw [hp,integral_indicator (localChart Γ h z).open_target.measurableSet]
    _ = _ := by
      rw [ThinPartAmbientChartTests.coordinateVolume_weighted,
        ThinPartWeightedDivergence.weighted_integral _ (by fun_prop) (fun p => (Real.cosh_pos p.1).le)]

/-- A compact interior chart support derives one reverse L2 norm constant for all actual scalars. -/
theorem supported_norm_bound (z : ℍ) (K : Set (Ambient Γ)) (hK : IsCompact K)
    (hs : K ⊆ (localChart Γ h z).source) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ f : ThinPartAmbientWeakGraph.Scalar Γ h,
      (∀ᵐ q ∂ThinPartAmbientVolume.metricVolume Γ h, q ∉ K → f q = 0) →
      ‖f‖ ≤ B*‖ThinPartEuclideanH1.scalar Γ h ha z f‖ := by
  obtain ⟨hJ,hJe⟩ := ThinPartEuclideanH1.support_image_compact Γ h z K hK hs
  obtain ⟨D,hD⟩ := hJ.exists_bound_of_continuousOn
    (Real.continuous_cosh.comp continuous_fst).continuousOn
  let B := |D|+1
  have hB : 1 ≤ B := by dsimp [B]; linarith [abs_nonneg D]
  refine ⟨B,hB,?_⟩
  intro f hf
  let F := ThinPartEuclideanH1.scalar Γ h ha z f
  have hi := (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable F)).mp (Lp.memLp F)
  have hb : ∀ᵐ p ∂(volume : Measure Plane),
      ‖Real.cosh p.1*(ThinPartEuclideanH1.scalarFunction Γ h z f p)^2‖ ≤ |D| *(F p)^2 := by
    filter_upwards [ThinPartEuclideanH1.scalar_ae Γ h ha z f,
      ThinPartEuclideanH1.scalar_support Γ h ha z f K hf] with p hp hz
    change F p = _ at hp
    rw [← hp,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (Real.cosh_pos p.1).le (sq_nonneg _))]
    by_cases hj : p ∈ (localChart Γ h z) '' K
    · have hd : Real.cosh p.1 ≤ |D| := by
        have hh := (hD p hj).trans (le_abs_self D)
        change ‖Real.cosh p.1‖ ≤ |D| at hh
        simpa only [Real.norm_eq_abs,abs_of_pos (Real.cosh_pos p.1)] using hh
      exact mul_le_mul_of_nonneg_right hd (sq_nonneg _)
    · have hz' : F p = 0 := hz (by rw [hJe]; exact hj)
      rw [hz',zero_pow (by norm_num : 2 ≠ 0),mul_zero,mul_zero]
  have hw : Integrable (fun p => Real.cosh p.1*(ThinPartEuclideanH1.scalarFunction Γ h z f p)^2) volume :=
    (hi.const_mul |D|).mono' (by
      exact ((Real.continuous_cosh.comp continuous_fst).aestronglyMeasurable.mul
        ((ThinPartEuclideanH1.scalarFunction_memLp Γ h ha z f).aestronglyMeasurable.pow 2))) hb
  have hm : ‖f‖^2 ≤ |D| *‖F‖^2 := by
    rw [chart_square Γ h ha z f (by
      filter_upwards [hf] with q hq hn
      exact hq (fun hk => hn (hs hk)))]
    have hh := integral_mono_ae hw (hi.const_mul |D|) (hb.mono (fun p hp => (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hp)))
    rw [integral_const_mul,← ThinPartEuclideanSmoothing.norm_sq F] at hh
    exact hh
  have hBB : |D| ≤ B^2 := by dsimp [B]; nlinarith [abs_nonneg D,sq_nonneg |D|]
  have hsquare : ‖f‖^2 ≤ (B*‖F‖)^2 := by
    nlinarith [mul_le_mul_of_nonneg_right hBB (sq_nonneg ‖F‖)]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (zero_le_one.trans hB) (norm_nonneg _))).mp hsquare

/-- The reverse constant controls distances of every pair with the same genuine compact support. -/
theorem supported_dist_bound (z : ℍ) (K : Set (Ambient Γ)) (hK : IsCompact K)
    (hs : K ⊆ (localChart Γ h z).source) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ f g : ThinPartAmbientWeakGraph.Scalar Γ h,
      (∀ᵐ q ∂ThinPartAmbientVolume.metricVolume Γ h, q ∉ K → f q = 0) →
      (∀ᵐ q ∂ThinPartAmbientVolume.metricVolume Γ h, q ∉ K → g q = 0) →
      dist f g ≤ B*dist (ThinPartEuclideanH1.scalar Γ h ha z f) (ThinPartEuclideanH1.scalar Γ h ha z g) := by
  obtain ⟨B,hB,hb⟩ := supported_norm_bound Γ h ha z K hK hs
  refine ⟨B,hB,?_⟩
  intro f g hf hg
  have hfg : ∀ᵐ q ∂ThinPartAmbientVolume.metricVolume Γ h, q ∉ K → (f-g) q = 0 := by
    filter_upwards [hf,hg,Lp.coeFn_sub f g] with q hq hq' he hn
    rw [he,Pi.sub_apply,hq hn,hq' hn,sub_self]
  have hh := hb (f-g) hfg
  have he : ThinPartEuclideanH1.scalar Γ h ha z (f-g) =
      ThinPartEuclideanH1.scalar Γ h ha z f-ThinPartEuclideanH1.scalar Γ h ha z g :=
    (ThinPartEuclideanH1.scalarLinear Γ h ha z).map_sub f g
  rw [he] at hh
  simpa only [dist_eq_norm] using hh

/-- A derived inverse distance bound transports actual total boundedness of a family. -/
theorem totallyBounded_of_dist_control {E G : Type*} [MetricSpace E] [PseudoMetricSpace G]
    {ι : Type*} (F : ι → E) (H : ι → G) (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ i j, dist (F i) (F j) ≤ B*dist (H i) (H j))
    (ht : TotallyBounded (Set.range H)) : TotallyBounded (Set.range F) := by
  classical
  let T := Set.range H
  let sel : T → ι := fun x => Classical.choose x.property
  have hsel (x : T) : H (sel x) = x.val := Classical.choose_spec x.property
  let J : T → E := fun x => F (sel x)
  have hLip : LipschitzWith ⟨B,hB⟩ J := LipschitzWith.of_dist_le_mul (fun x y => by
    have hh := hb (sel x) (sel y)
    rw [hsel x,hsel y] at hh
    exact hh)
  have hpre := totallyBounded_preimage
    (isUniformEmbedding_subtypeVal (p := fun x => x ∈ T)).isUniformInducing ht
  have he : (Subtype.val : T → G) ⁻¹' T = univ := by ext x; simp only [mem_preimage,mem_univ,iff_true]; exact x.property
  rw [he] at hpre
  apply (hpre.image hLip.uniformContinuous).subset
  rintro y ⟨i,rfl⟩
  let x : T := ⟨H i,⟨i,rfl⟩⟩
  refine ⟨x,mem_univ _,?_⟩
  have hh := hb (sel x) i
  rw [hsel x] at hh
  have hd : dist (J x) (F i) ≤ 0 := by simpa only [x,dist_self,mul_zero] using hh
  exact dist_le_zero.mp hd

variable (C : ThinPartAmbientL2.Cover Γ h)

/-- One compact smooth native-chart multiplier has relatively compact actual ambient L2 images. -/
theorem cutoff_compact_closure (z : ℍ) (g : Ambient Γ → ℝ)
    (hg : letI := chartedSpace Γ h; letI := analytic_manifold Γ h ha; ContMDiff P IR ∞ g)
    (hc : HasCompactSupport g) (hs : tsupport g ⊆ (localChart Γ h z).source)
    (R : ℝ) (hR : 0 ≤ R) :
    letI := scalarNormedGroup C ha
    IsCompact (closure (Set.range (fun u : {u : ScalarH1 C ha // ‖u‖ ≤ R} =>
      value C ha (ThinPartH1Cutoff.cutoff Γ h ha C g hg hc u.val)))) := by
  letI := scalarNormedGroup C ha
  obtain ⟨b,hb,hbc,hbs,hrecover⟩ := ThinPartEuclideanH1.cutoff_localization Γ h ha C z g hg hc hs
  obtain ⟨D,hD,hd⟩ := ThinPartH1Cutoff.cutoff_bounded Γ h ha C g hg hc
  let U := {u : ScalarH1 C ha // ‖u‖ ≤ R}
  let F : U → ThinPartAmbientWeakGraph.Scalar Γ h :=
    fun u => value C ha (ThinPartH1Cutoff.cutoff Γ h ha C g hg hc u.val)
  let H : U → ThinPartEuclideanSmoothing.L2 := fun u => ThinPartEuclideanH1.scalar Γ h ha z (F u)
  have hcompact := ThinPartLocalizedCompactness.localized_ball_compact_closure Γ h ha C z b hb hbc hbs
    (D*R) (mul_nonneg hD hR)
  have ht : TotallyBounded (Set.range H) := by
    apply hcompact.totallyBounded.subset
    rintro f ⟨u,rfl⟩
    apply subset_closure
    refine ⟨⟨ThinPartH1Cutoff.cutoff Γ h ha C g hg hc u.val,
      (hd u.val).trans (mul_le_mul_of_nonneg_left u.property hD)⟩,?_⟩
    exact hrecover u.val
  obtain ⟨B,hB,hbound⟩ := supported_dist_bound Γ h ha z (tsupport g) hc hs
  have htb : TotallyBounded (Set.range F) := totallyBounded_of_dist_control F H B (zero_le_one.trans hB)
    (fun u v => hbound _ _ (ThinPartH1Cutoff.cutoff_zero_off_support Γ h ha C g hg hc u.val)
      (ThinPartH1Cutoff.cutoff_zero_off_support Γ h ha C g hg hc v.val)) ht
  exact htb.closure.isCompact_of_isClosed isClosed_closure

/-- Finite actual reconstruction transports compactness without choosing ambient inverse charts. -/
theorem finite_sum_compact_closure {ι J : Type*} [Fintype ι]
    (F : ι → J → ThinPartAmbientWeakGraph.Scalar Γ h)
    (hF : ∀ i, IsCompact (closure (Set.range (F i)))) :
    IsCompact (closure (Set.range (fun j => ∑ i, F i j))) := by
  classical
  have hp := isCompact_pi_infinite hF
  have hc := hp.image (continuous_finsetSum Finset.univ (fun i _ => continuous_apply i))
  apply hc.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hc.isClosed
  rintro f ⟨j,rfl⟩
  exact ⟨(fun i => F i j),(fun i => subset_closure ⟨j,rfl⟩),rfl⟩

/-- Actual global Rellich on the compact quotient, for every original complete-H1 bounded ball. -/
theorem inclusion_ball_compact_closure [CompactSpace (Ambient Γ)] (R : ℝ) (hR : 0 ≤ R) :
    letI := scalarNormedGroup C ha
    IsCompact (closure (Set.range (fun u : {u : ScalarH1 C ha // ‖u‖ ≤ R} => value C ha u.val))) := by
  classical
  letI := scalarNormedGroup C ha
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  obtain ⟨t,rho,hr,hc,hs,_,hsum⟩ := ThinPartH1Cutoff.finite_chart_localization Γ h ha C
  let F : t → {u : ScalarH1 C ha // ‖u‖ ≤ R} → ThinPartAmbientWeakGraph.Scalar Γ h :=
    fun i u => value C ha (ThinPartH1Cutoff.cutoff Γ h ha C (rho i) (hr i) (hc i) u.val)
  have hF (i : t) : IsCompact (closure (Set.range (F i))) :=
    cutoff_compact_closure Γ h ha C i.val.out (rho i) (hr i) (hc i) (hs i) R hR
  have hcompact := finite_sum_compact_closure Γ h F hF
  have he : (fun u : {u : ScalarH1 C ha // ‖u‖ ≤ R} => ∑ i, F i u) =
      fun u => value C ha u.val := by
    funext u
    have hv := congrArg (ThinPartAmbientResolvent.inclusion C ha) (hsum u.val)
    rw [map_sum] at hv
    simpa only [ThinPartAmbientResolvent.inclusion_apply,F] using hv
  rw [he] at hcompact
  exact hcompact

/-- The actual inclusion is a compact operator on the installed complete H1 domain. -/
theorem inclusion_compact [CompactSpace (Ambient Γ)] :
    letI := scalarNormedGroup C ha
    letI := scalarNormedSpace C ha
    IsCompactOperator (ThinPartAmbientResolvent.inclusion C ha) := by
  letI := scalarNormedGroup C ha
  letI := scalarNormedSpace C ha
  apply (isCompactOperator_iff_isCompact_closure_image_closedBall
    (ThinPartAmbientResolvent.inclusion C ha).toLinearMap zero_lt_one).mpr
  have he : ThinPartAmbientResolvent.inclusion C ha '' closedBall 0 1 =
      Set.range (fun u : {u : ScalarH1 C ha // ‖u‖ ≤ 1} => value C ha u.val) := by
    ext f
    simp only [mem_image,mem_closedBall_zero_iff,mem_range,ThinPartAmbientResolvent.inclusion_apply]
    constructor
    · rintro ⟨u,hu,huf⟩; exact ⟨⟨u,hu⟩,huf⟩
    · rintro ⟨u,huf⟩; exact ⟨u.val,u.property,huf⟩
  change IsCompact (closure ((fun u => ThinPartAmbientResolvent.inclusion C ha u) '' closedBall (0 : ScalarH1 C ha) 1))
  rw [he]
  exact inclusion_ball_compact_closure Γ h ha C 1 zero_le_one

/-- The already constructed shifted weak L2 resolvent is genuinely compact. -/
theorem resolvent_compact [CompactSpace (Ambient Γ)] :
    IsCompactOperator (ThinPartAmbientResolvent.resolvent C ha) := by
  letI := scalarNormedGroup C ha
  letI := scalarNormedSpace C ha
  exact (inclusion_compact Γ h ha C).comp_clm (ThinPartAmbientResolvent.solve C ha)

/-- Compact quotients derive finite volume and a genuine nonzero value in the compact inclusion image. -/
theorem compact_nonzero_constant [CompactSpace (Ambient Γ)] :
    ∃ (u : ScalarH1 C ha) (S : Set (ThinPartAmbientWeakGraph.Scalar Γ h)),
      IsCompact S ∧ value C ha u ∈ S ∧ value C ha u ≠ 0 ∧
      ThinPartAmbientResolvent.resolvent C ha (value C ha u) = value C ha u := by
  letI := scalarNormedGroup C ha
  letI := ThinPartAmbientVolume.metricVolume_locallyFinite Γ h ha
  letI : IsFiniteMeasure (ThinPartAmbientVolume.metricVolume Γ h) := inferInstance
  let u := ThinPartAmbientCentering.constant C ha 1
  let S := closure (Set.range (fun v : {v : ScalarH1 C ha // ‖v‖ ≤ ‖u‖} => value C ha v.val))
  have hS : IsCompact S := inclusion_ball_compact_closure Γ h ha C ‖u‖ (norm_nonneg _)
  have hu : value C ha u ≠ 0 := by
    intro hz
    have hh := ThinPartAmbientCentering.constantValue_norm_sq (h := h) 1
    have hv : value C ha u = ThinPartAmbientCentering.constantValue (h := h) 1 := rfl
    rw [← hv,hz,norm_zero,zero_pow (by norm_num : 2 ≠ 0),one_pow,mul_one] at hh
    exact (ne_of_gt (ThinPartAmbientCentering.area_pos ha)) hh.symm
  exact ⟨u,S,hS,subset_closure ⟨⟨u,le_rfl⟩,rfl⟩,hu,
    ThinPartAmbientResolvent.resolvent_constant C ha 1⟩

end Bolza.ThinPartAmbientRellich
