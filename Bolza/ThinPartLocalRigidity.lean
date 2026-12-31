/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartAmbientChartTests
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartLocalRigidity
open Topology MeasureTheory Set Filter Metric ContinuousLinearMap
open scoped ENNReal ContDiff Convolution
open ThinPartFermi
local notation "M" => (lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)
local instance planeHaar : Measure.IsAddHaarMeasure (volume : Measure Plane) := by
  change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod volume)
  infer_instance

/-- A fixed-ratio family of actual smooth approximate identities on the coordinate plane. -/
def bump (n : ℕ) : ContDiffBump (0 : Plane) where
  rIn := (1 / ((n : ℝ) + 1)) / 2
  rOut := 1 / ((n : ℝ) + 1)
  rIn_pos := half_pos (by positivity)
  rIn_lt_rOut := half_lt_self (by positivity)

theorem bump_radius : Tendsto (fun n => (bump n).rOut) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/-- Reflection and translation of a genuine compact kernel are legitimate weak tests. -/
theorem reflected_support (k : Plane → ℝ) (x : Plane) (r : ℝ)
    (hk : tsupport k ⊆ closedBall 0 r) :
    tsupport (fun y => k (x-y)) ⊆ closedBall x r := by
  apply closure_minimal
  · intro y hy
    have hxy := hk (subset_tsupport k hy)
    simpa only [mem_closedBall, dist_zero_right, dist_eq_norm_sub, sub_zero, norm_sub_rev] using hxy
  · exact isClosed_closedBall

/-- All compact directional weak equations give an actual zero derivative of convolution. -/
theorem convolution_derivative_zero (f k : Plane → ℝ) (s : Set Plane)
    (hf : LocallyIntegrable f volume) (hk : ContDiff ℝ 1 k) (hc : HasCompactSupport k)
    (hw : ∀ φ : Plane → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ s →
      ∀ v : Plane, (∫ y, f y * fderiv ℝ φ y v) = 0)
    (x : Plane) (hs : tsupport (fun y => k (x-y)) ⊆ s) :
    HasFDerivAt (f ⋆[M, volume] k) (0 : Plane →L[ℝ] ℝ) x := by
  have hd := hc.hasFDerivAt_convolution_right M hf hk x
  have hz : (f ⋆[(M).precompR Plane, volume] fderiv ℝ k) x = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    rw [convolution_precompR_apply M hf (hc.fderiv ℝ)
      (hk.continuous_fderiv one_ne_zero)]
    change (∫ y, f y * fderiv ℝ k (x-y) v) = 0
    have ht : ContDiff ℝ 1 (fun y : Plane => k (x-y)) :=
      hk.comp (contDiff_const.sub contDiff_id)
    have htc : HasCompactSupport (fun y : Plane => k (x-y)) :=
      hc.comp_homeomorph (Homeomorph.subLeft x)
    have he (y : Plane) : fderiv ℝ (fun y => k (x-y)) y v = - fderiv ℝ k (x-y) v := by
      have hh := (hk.differentiable one_ne_zero (x-y)).hasFDerivAt.comp y
        ((hasFDerivAt_const x y).sub (hasFDerivAt_id y))
      have hh' : HasFDerivAt (fun t : Plane => k (x-t))
          ((fderiv ℝ k (x-y)).comp (0 - ContinuousLinearMap.id ℝ Plane)) y := by
        apply hh.congr_of_eventuallyEq
        filter_upwards with t
        rfl
      have he := congrArg (fun A : Plane →L[ℝ] ℝ => A v) hh'.fderiv
      simpa using he
    have hz := hw _ ht htc hs v
    simp_rw [he,mul_neg,integral_neg] at hz
    exact neg_eq_zero.mp hz
  rw [hz] at hd
  exact hd

/-- Each sufficiently small genuine mollification is constant on the smaller ball. -/
theorem mollification_constant (f : Plane → ℝ) (a : Plane) (r : ℝ)
    (hf : LocallyIntegrable f volume)
    (hw : ∀ φ : Plane → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      tsupport φ ⊆ ball a (2*r) → ∀ v : Plane, (∫ y, f y * fderiv ℝ φ y v) = 0)
    (n : ℕ) (hn : (bump n).rOut < r) {x y : Plane}
    (hx : x ∈ ball a r) (hy : y ∈ ball a r) :
    (f ⋆[M,volume] (bump n).normed volume) x =
      (f ⋆[M,volume] (bump n).normed volume) y := by
  have hd (z : Plane) (hz : z ∈ ball a r) :
      HasFDerivAt (f ⋆[M,volume] (bump n).normed volume) (0 : Plane →L[ℝ] ℝ) z := by
    apply convolution_derivative_zero f _ (ball a (2*r)) hf
      (bump n).contDiff_normed (bump n).hasCompactSupport_normed hw z
    have hs := reflected_support ((bump n).normed volume) z (bump n).rOut
      (by rw [(bump n).tsupport_normed_eq])
    intro w hw
    have hh := hs hw
    rw [mem_closedBall] at hh
    rw [mem_ball] at hz ⊢
    calc
      dist w a ≤ dist w z + dist z a := dist_triangle _ _ _
      _ < 2*r := by linarith
  exact isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball a r).isPreconnected
    (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hd z hz).fderiv) hx hy

/-- Locally integrable scalars with zero weak derivative are a.e. constant on an interior ball. -/
theorem ae_constant_ball_global (f : Plane → ℝ) (a : Plane) (r : ℝ) (hr : 0 < r)
    (hf : LocallyIntegrable f volume)
    (hw : ∀ φ : Plane → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      tsupport φ ⊆ ball a (2*r) → ∀ v : Plane, (∫ y, f y * fderiv ℝ φ y v) = 0) :
    ∃ c : ℝ, ∀ᵐ x ∂volume.restrict (ball a r), f x = c := by
  have hc := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (μ := (volume : Measure Plane)) bump_radius
    (Eventually.of_forall (fun n => (show (bump n).rOut ≤ 2*(bump n).rIn by
      dsimp [bump]; linarith))) hf
  have hc' : ∀ᵐ x ∂(volume : Measure Plane),
      Tendsto (fun n => (f ⋆[M,volume] (bump n).normed volume) x) atTop (𝓝 (f x)) := by
    filter_upwards [hc] with x hx
    apply hx.congr'
    filter_upwards with n
    exact congrFun (convolution_symm (f := (bump n).normed volume) (f' := f) M
      (ContinuousLinearMap.ext (fun u => ContinuousLinearMap.ext (fun v => by
        change v*u = u*v
        exact mul_comm v u)))) x
  obtain ⟨y,hy,hyc⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (ne_of_gt (measure_ball_pos volume a hr)) (ae_restrict_of_ae hc')
  refine ⟨f y, ?_⟩
  filter_upwards [ae_restrict_of_ae hc', self_mem_ae_restrict measurableSet_ball] with x hxc hx
  have he : (fun n => (f ⋆[M,volume] (bump n).normed volume) x) =ᶠ[atTop]
      (fun n => (f ⋆[M,volume] (bump n).normed volume) y) := by
    filter_upwards [bump_radius.eventually (gt_mem_nhds hr)] with n hn
    exact mollification_constant f a r hf hw n hn hx hy
  exact tendsto_nhds_unique hxc (hyc.congr' he.symm)

/-- Local L1 is sufficient: compact localization supplies the global integrable convolution load. -/
theorem ae_constant_ball (f : Plane → ℝ) (s : Set Plane) (a : Plane) (r : ℝ)
    (hr : 0 < r) (hs : closedBall a (2*r) ⊆ s)
    (hf : LocallyIntegrableOn f s volume)
    (hw : ∀ φ : Plane → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ s →
      ∀ v : Plane, (∫ y, f y * fderiv ℝ φ y v) = 0) :
    ∃ c : ℝ, ∀ᵐ x ∂volume.restrict (ball a r), f x = c := by
  let g := (closedBall a (2*r)).indicator f
  have hg : Integrable g volume := (integrable_indicator_iff measurableSet_closedBall).2
    (hf.integrableOn_compact_subset hs (isCompact_closedBall a (2*r)))
  have hgw : ∀ φ : Plane → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      tsupport φ ⊆ ball a (2*r) → ∀ v : Plane, (∫ y, g y * fderiv ℝ φ y v) = 0 := by
    intro φ hφ hc hφs v
    rw [← hw φ hφ hc (hφs.trans (ball_subset_closedBall.trans hs)) v]
    apply integral_congr_ae
    filter_upwards with y
    by_cases hy : y ∈ closedBall a (2*r)
    · simp [g,indicator_of_mem hy]
    · have hyt : y ∉ tsupport φ := fun ht => hy (ball_subset_closedBall (hφs ht))
      have hd : fderiv ℝ φ y = 0 := fderiv_of_notMem_tsupport ℝ hyt
      simp [hd]
  obtain ⟨c,hc⟩ := ae_constant_ball_global g a r hr hg.locallyIntegrable hgw
  refine ⟨c, ?_⟩
  filter_upwards [hc,self_mem_ae_restrict measurableSet_ball] with x hxc hx
  have hx' : x ∈ closedBall a (2*r) :=
    ball_subset_closedBall (ball_subset_ball (by linarith) hx)
  simpa [g,indicator_of_mem hx'] using hxc

/-- At each point of an open weakly constant domain there is an actual a.e. constant ball. -/
theorem ae_constant_near (f : Plane → ℝ) (s : Set Plane) (hs : IsOpen s)
    (hf : LocallyIntegrableOn f s volume)
    (hw : ∀ φ : Plane → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ s →
      ∀ v : Plane, (∫ y, f y * fderiv ℝ φ y v) = 0)
    (a : Plane) (ha : a ∈ s) :
    ∃ r : ℝ, 0 < r ∧ closedBall a (2*r) ⊆ s ∧
      ∃ c : ℝ, ∀ᵐ x ∂volume.restrict (ball a r), f x = c := by
  obtain ⟨d,hd,hds⟩ := Metric.isOpen_iff.mp hs a ha
  have hr : 0 < d/4 := by positivity
  have hb : closedBall a (2*(d/4)) ⊆ s := by
    intro y hy
    apply hds
    rw [mem_closedBall] at hy
    rw [mem_ball]
    linarith
  exact ⟨d/4,hr,hb,ae_constant_ball f s a (d/4) hr hb hf hw⟩

/-- Local constants have an actual unique value on every positive-radius coordinate ball. -/
theorem ball_constant_unique (f : Plane → ℝ) (a : Plane) (r : ℝ) (hr : 0 < r)
    (c d : ℝ) (hc : ∀ᵐ x ∂volume.restrict (ball a r), f x = c)
    (hd : ∀ᵐ x ∂volume.restrict (ball a r), f x = d) : c = d := by
  have he : ∀ᵐ x ∂volume.restrict (ball a r), c = d := by
    filter_upwards [hc,hd] with x hxc hxd using hxc.symm.trans hxd
  have hn : (volume : Measure Plane) (ball a r) ≠ 0 := ne_of_gt (measure_ball_pos volume a hr)
  have hwhole : ∀ᵐ x ∂(volume : Measure Plane), x ∈ ball a r → c = d :=
    (ae_restrict_iff' measurableSet_ball).mp he
  obtain ⟨x,hx,hxc⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hn he
  exact hxc

open scoped UpperHalfPlane
open ThinPartEmbeddedCollar ThinPartAmbientCharts ThinPartAmbientDivergence ThinPartAmbientScalarH1
variable (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
variable (C : ThinPartAmbientL2.Cover Γ h)

/-- Derived local rigidity for the actual complete H1 domain and selected geometric gradients. -/
theorem zero_gradient_chart_ball (u : ScalarH1 C ha)
    (hu : ∀ᵐ q ∂ThinPartAmbientVolume.metricVolume Γ h, gradient C ha u q = 0)
    (z : ℍ) (a : Plane) (r : ℝ) (hr : 0 < r)
    (hs : closedBall a (2*r) ⊆ (localChart Γ h z).target) :
    ∃ c : ℝ, ∀ᵐ p ∂volume.restrict (ball a r), value C ha u (projection Γ p) = c := by
  exact ae_constant_ball _ _ a r hr hs
    (ThinPartAmbientChartTests.chart_locallyIntegrable Γ h ha z (value C ha u))
    (ThinPartAmbientChartTests.zero_gradient_directional Γ h ha C u hu z)

/-- Every actual chart target point has a locally unique a.e. constant representative of a zero-gradient H1 value. -/
theorem zero_gradient_chart_near (u : ScalarH1 C ha)
    (hu : ∀ᵐ q ∂ThinPartAmbientVolume.metricVolume Γ h, gradient C ha u q = 0)
    (z : ℍ) (a : Plane) (ha' : a ∈ (localChart Γ h z).target) :
    ∃ r : ℝ, 0 < r ∧ closedBall a (2*r) ⊆ (localChart Γ h z).target ∧
      ∃ c : ℝ, ∀ᵐ p ∂volume.restrict (ball a r), value C ha u (projection Γ p) = c := by
  exact ae_constant_near _ _ (localChart Γ h z).open_target
    (ThinPartAmbientChartTests.chart_locallyIntegrable Γ h ha z (value C ha u))
    (ThinPartAmbientChartTests.zero_gradient_directional Γ h ha C u hu z) a ha'

/-- The actual stronger operator kernel, rather than an assumed smooth scalar, is locally a.e. constant. -/
theorem laplace_zero_chart_near (u : ThinPartAmbientOperator.operatorDomain C ha)
    (hu : ThinPartAmbientOperator.laplace C ha u = 0)
    (z : ℍ) (a : Plane) (ha' : a ∈ (localChart Γ h z).target) :
    ∃ r : ℝ, 0 < r ∧ closedBall a (2*r) ⊆ (localChart Γ h z).target ∧
      ∃ c : ℝ, ∀ᵐ p ∂volume.restrict (ball a r), u.val (projection Γ p) = c := by
  exact ae_constant_near _ _ (localChart Γ h z).open_target
    (ThinPartAmbientChartTests.chart_locallyIntegrable Γ h ha z u.val)
    (ThinPartAmbientChartTests.laplace_zero_directional Γ h ha C u hu z) a ha'

/-- A nonzero literal scalar realizes the hypotheses and the unique local constant value one. -/
theorem constant_one_model (a : Plane) (r : ℝ) (hr : 0 < r) :
    (∀ φ : Plane → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → ∀ v : Plane,
      (∫ y, (1 : ℝ)*fderiv ℝ φ y v) = 0) ∧
    ∃ c : ℝ, c = 1 ∧ ∀ᵐ _x ∂volume.restrict (ball a r), (1 : ℝ) = c := by
  have hw (φ : Plane → ℝ) (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (v : Plane) :
      (∫ y, (1 : ℝ)*fderiv ℝ φ y v) = 0 := by
    have hh := ThinPartWeightedDivergence.compact_divergence_integral
      (fun p => φ p • v) (hφ.smul contDiff_const)
      (hc.smul_right.comp_left rfl) (hc.smul_right.comp_left rfl)
    simpa only [ThinPartAmbientChartTests.directional_divergence φ hφ v,one_mul] using hh
  refine ⟨hw, ?_⟩
  obtain ⟨c,hc⟩ := ae_constant_ball_global (fun _ => 1) a r hr
    (locallyIntegrable_const 1) (fun φ hφ hc _ v => hw φ hφ hc v)
  refine ⟨c, ?_,hc⟩
  exact ball_constant_unique (fun _ => 1) a r hr c 1 hc (Eventually.of_forall (fun _ => rfl))

end Bolza.ThinPartLocalRigidity
