/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartSourceSmooth

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartSourceSymmetry
open Topology Set Filter MeasureTheory Bundle
open scoped ContDiff Manifold Bundle UpperHalfPlane ENNReal InnerProductSpace
open ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts
local notation "P" => 𝓘(ℝ,Plane)
local notation "IR" => 𝓘(ℝ,ℝ)
variable {M : Type*} [PseudoEMetricSpace M] [ChartedSpace Plane M] [IsManifold P ω M]
    [MeasurableSpace M] [BorelSpace M] [RiemannianBundle (fun y : M => TangentSpace P y)]
variable (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (pr : ℍ → M) (e : Ambient Γ ≃ₜ M)
    (ep : ∀ z,e (ambientProjection Γ z)=pr z) (sm : IsLocalDiffeomorph 𝓘(ℝ,ℂ) P ω pr)
    (hg : ∀ (z : ℍ) (u v : TangentSpace 𝓘(ℝ,ℂ) z),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) P pr z u) (mfderiv 𝓘(ℝ,ℂ) P pr z v) =
        upperMetric z (ThinPartFermiCovering.realTangent z u) (ThinPartFermiCovering.realTangent z v))
local notation "μ" => ThinPartSourceVolume.metricVolume Γ h e
variable (F : Diffeomorph P P M M ω)
    (hF : ∀ (y : M) (u v : TangentSpace P y),
      inner ℝ (mfderiv P P F y u) (mfderiv P P F y v)=inner ℝ u v)

include h ep in
/-- Composing the actual original projection with a diffeomorphism preserves the quotient reconstruction. -/
theorem moved_projection (z : ℍ) :
    (e.trans F.toHomeomorph) (ambientProjection Γ z)=(F ∘ pr) z := congrArg F (ep z)

include sm in
/-- The composed original covering has genuine analytic local inverses. -/
theorem moved_local : IsLocalDiffeomorph 𝓘(ℝ,ℂ) P ω (F ∘ pr) := by
  intro z
  exact (sm z).comp P M (F.isLocalDiffeomorph (pr z))

include sm hg hF in
/-- The actual original tangent metric law survives the composed isometric covering. -/
theorem moved_metric (z : ℍ) (u v : TangentSpace 𝓘(ℝ,ℂ) z) :
    inner ℝ (mfderiv 𝓘(ℝ,ℂ) P (F ∘ pr) z u) (mfderiv 𝓘(ℝ,ℂ) P (F ∘ pr) z v) =
      upperMetric z (ThinPartFermiCovering.realTangent z u) (ThinPartFermiCovering.realTangent z v) := by
  rw [mfderiv_comp z (F.contMDiff.mdifferentiable (by simp) _) (sm.mdifferentiable (by simp) z)]
  exact (hF (pr z) (mfderiv 𝓘(ℝ,ℂ) P pr z u) (mfderiv 𝓘(ℝ,ℂ) P pr z v)).trans (hg z u v)

include h ep sm hg hF in
/-- An actual original analytic metric isometry preserves original Gram volume.
Both volume laws are derived from genuine composed covers and the independent maximal atlas. -/
theorem measurePreserving : MeasurePreserving F μ μ := by
  have he := ThinPartSourceVolume.map_metricVolume Γ h pr e ep sm hg
  have hf := ThinPartSourceVolume.map_metricVolume Γ h (F ∘ pr) (e.trans F.toHomeomorph)
    (moved_projection Γ h pr e ep F) (moved_local pr sm F) (moved_metric pr sm hg F hF)
  have hb := ThinPartSourceAtlasVolume.atlasVolume_eq Γ h pr e ep sm hg
  have hm := ThinPartSourceAtlasVolume.atlasVolume_eq Γ h (F ∘ pr) (e.trans F.toHomeomorph)
    (moved_projection Γ h pr e ep F) (moved_local pr sm F) (moved_metric pr sm hg F hF)
  refine ⟨F.continuous.measurable,?_⟩
  calc
    Measure.map F μ = Measure.map (e.trans F.toHomeomorph) (ThinPartAmbientVolume.metricVolume Γ h) := by
      rw [← he,Measure.map_map F.continuous.measurable e.continuous.measurable]
      rfl
    _ = μ := hf.trans (hm.symm.trans hb)

include h ep sm hg hF in
/-- The volume preserved above is also the independently defined installed metric/atlas volume. -/
theorem atlas_measurePreserving : MeasurePreserving F
    (ThinPartSourceAtlasVolume.atlasVolume (M := M)) (ThinPartSourceAtlasVolume.atlasVolume (M := M)) := by
  rw [ThinPartSourceAtlasVolume.atlasVolume_eq Γ h pr e ep sm hg]
  exact measurePreserving Γ h pr e ep sm hg F hF

include h ep sm hg hF in
/-- Actual original metric symmetry gives change of variables for every scalar integral. -/
theorem integral_comp (g : M → ℝ) : (∫ y,g (F y) ∂μ)=∫ y,g y ∂μ := by
  have hf : MeasurePreserving F.toHomeomorph.toMeasurableEquiv μ μ :=
    measurePreserving Γ h pr e ep sm hg F hF
  exact hf.integral_comp' g

include h ep sm hg hF in
/-- Actual odd scalar data have zero mean, with measure preservation derived from the metric.
No involution or supplied volume-compatibility premise is needed. -/
theorem odd_integral_zero (g : M → ℝ) (hodd : ∀ y,g (F y) = -g y) : (∫ y,g y ∂μ)=0 := by
  have he : (fun y => g (F y)) = fun y => -g y := funext hodd
  have hi := integral_comp Γ h pr e ep sm hg F hF g
  rw [he,integral_neg] at hi
  linarith

include sm hg hF in
/-- A supplied actual H-cover gives metric/atlas-volume symmetry without native quotient choices in the output. -/
theorem supplied_atlas_measurePreserving (cov : IsCoveringMap pr) (surj : Function.Surjective pr) :
    MeasurePreserving F (ThinPartSourceAtlasVolume.atlasVolume (M := M))
      (ThinPartSourceAtlasVolume.atlasVolume (M := M)) :=
  atlas_measurePreserving (ThinPartAnalyticDeck.nativeGroup pr sm hg)
    (ThinPartAnalyticDeck.native_localDisjoint pr sm hg cov surj) pr
    (ThinPartAnalyticDeck.sourceHomeomorph pr sm hg cov surj)
    (ThinPartAnalyticDeck.sourceHomeomorph_projection pr sm hg cov surj) sm hg F hF

/-- Actual scalar pullback from the derived metric-volume symmetry. -/
def scalarPull : Lp ℝ 2 μ →ₗᵢ[ℝ] Lp ℝ 2 μ :=
  Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ F (measurePreserving Γ h pr e ep sm hg F hF)

include h ep sm hg hF in
theorem scalarPull_ae (u : Lp ℝ 2 μ) :
    ∀ᵐ y ∂μ,scalarPull Γ h pr e ep sm hg F hF u y=u (F y) :=
  Lp.coeFn_compMeasurePreserving u (measurePreserving Γ h pr e ep sm hg F hF)

variable [CompactSpace M]
include h ep sm hg hF in
/-- The actual smooth stronger-domain scalar has zero mean under the same original metric symmetry. -/
theorem odd_value_integral_zero (g : M → ℝ) (hs : ContMDiff P IR ∞ g)
    (hodd : ∀ y,g (F y) = -g y) :
    (∫ y,ThinPartSourceSmooth.value Γ h pr e ep sm hg g hs y ∂μ)=0 := by
  exact (integral_congr_ae (ThinPartSourceSmooth.value_ae Γ h pr e ep sm hg g hs)).trans
    (odd_integral_zero Γ h pr e ep sm hg F hF g hodd)

include h ep sm hg hF in
/-- The genuine original metric gradient obeys the actual differential pullback law. -/
theorem gradient_pullback (g : M → ℝ) (hs : ContMDiff P IR ∞ g) :
    VectorField.mpullback P P F (ThinPartSourceSmooth.gradient Γ h e g) =
      ThinPartSourceSmooth.gradient Γ h e (g ∘ F) := by
  apply ThinPartSourceSmooth.gradient_unique Γ h pr e ep sm hg (g ∘ F)
    (hs.comp (F.contMDiff.of_le (by simp)))
  intro y v
  have hi := F.isLocalDiffeomorph.isInvertible_mfderiv (by simp) y
  have hm := hF y ((mfderiv P P F y).inverse (ThinPartSourceSmooth.gradient Γ h e g (F y))) v
  rw [hi.self_apply_inverse] at hm
  calc
    _ = @inner ℝ (TangentSpace P (F y)) _ (ThinPartSourceSmooth.gradient Γ h e g (F y))
        (mfderiv P P F y v) := hm.symm
    _ = _ := by
      rw [ThinPartSourceSmooth.gradient_pair Γ h pr e ep sm hg g hs]
      have hc := mfderiv_comp_apply_of_eq y (hs.mdifferentiable (by simp) _)
        (F.contMDiff.mdifferentiable (by simp) y) rfl v
      change mfderiv P IR g (F y) (mfderiv P P F y v) = mfderiv P IR (g ∘ F) y v
      exact hc.symm

include h ep sm hg hF in
/-- The actual forward tangent sends the composite scalar gradient to the original gradient. -/
theorem gradient_forward (g : M → ℝ) (hs : ContMDiff P IR ∞ g) (y : M) :
    mfderiv P P F y (ThinPartSourceSmooth.gradient Γ h e (g ∘ F) y)=
      ThinPartSourceSmooth.gradient Γ h e g (F y) := by
  rw [← gradient_pullback Γ h pr e ep sm hg F hF g hs]
  exact (F.isLocalDiffeomorph.isInvertible_mfderiv (by simp) y).self_apply_inverse _

include h ep sm hg hF in
/-- Original gradient energy density is transported pointwise, in either orientation. -/
theorem gradient_norm_sq (g : M → ℝ) (hs : ContMDiff P IR ∞ g) (y : M) :
    @norm (TangentSpace P y) _ (ThinPartSourceSmooth.gradient Γ h e (g ∘ F) y)^2 =
      @norm (TangentSpace P (F y)) _ (ThinPartSourceSmooth.gradient Γ h e g (F y))^2 := by
  have hm := hF y (ThinPartSourceSmooth.gradient Γ h e (g ∘ F) y)
    (ThinPartSourceSmooth.gradient Γ h e (g ∘ F) y)
  rw [gradient_forward Γ h pr e ep sm hg F hF g hs,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at hm
  exact hm.symm

include h ep sm hg hF in
/-- The actual smooth original L2 values intertwine the genuine measure-preserving pullback. -/
theorem smooth_value_pull (g : M → ℝ) (hs : ContMDiff P IR ∞ g) :
    ThinPartSourceSmooth.value Γ h pr e ep sm hg (g ∘ F) (hs.comp (F.contMDiff.of_le (by simp))) =
      scalarPull Γ h pr e ep sm hg F hF (ThinPartSourceSmooth.value Γ h pr e ep sm hg g hs) := by
  apply Lp.ext
  filter_upwards [ThinPartSourceSmooth.value_ae Γ h pr e ep sm hg (g ∘ F)
    (hs.comp (F.contMDiff.of_le (by simp))),scalarPull_ae Γ h pr e ep sm hg F hF
      (ThinPartSourceSmooth.value Γ h pr e ep sm hg g hs),
    (measurePreserving Γ h pr e ep sm hg F hF).quasiMeasurePreserving.ae
      (ThinPartSourceSmooth.value_ae Γ h pr e ep sm hg g hs)] with y hc hp hg
  exact hc.trans (hp.trans hg).symm

variable [IsContMDiffRiemannianBundle P 1 Plane (fun y : M => TangentSpace P y)]
include h ep sm hg hF in
/-- Naturality of the actual library Levi-Civita trace gives the smooth original Laplacian law. -/
theorem laplacian_comp (g : M → ℝ) (hs : ContMDiff P IR ∞ g) (y : M) :
    ThinPartSourceSmooth.laplacian Γ h e (g ∘ F) y=ThinPartSourceSmooth.laplacian Γ h e g (F y) := by
  have hd := ThinPartMetricDivergence.divergence_natural F F.isLocalDiffeomorph hF
    (ThinPartSourceSmooth.gradient Γ h e g) y
    ((ThinPartSourceSmooth.gradientTest Γ h pr e ep sm g hs).regular.mdifferentiable (by simp) _)
  rw [gradient_pullback Γ h pr e ep sm hg F hF g hs] at hd
  exact congrArg Neg.neg hd.symm

variable (A : ThinPartAmbientL2.Cover Γ h)
local notation "T" => ThinPartSourceOperator.laplace Γ h pr e ep sm hg A

include h ep sm hg hF in
/-- Smooth stronger-domain Laplace outputs obey the actual L2 pullback law.
This does not assert a smooth graph core or a full-domain extension. -/
theorem smooth_laplace_pull (g : M → ℝ) (hs : ContMDiff P IR ∞ g) :
    T (ThinPartSourceSmooth.element Γ h pr e ep sm hg A (g ∘ F) (hs.comp (F.contMDiff.of_le (by simp)))) =
      scalarPull Γ h pr e ep sm hg F hF (T (ThinPartSourceSmooth.element Γ h pr e ep sm hg A g hs)) := by
  apply Lp.ext
  filter_upwards [ThinPartSourceSmooth.laplace_ae Γ h pr e ep sm hg A (g ∘ F)
      (hs.comp (F.contMDiff.of_le (by simp))),scalarPull_ae Γ h pr e ep sm hg F hF
      (T (ThinPartSourceSmooth.element Γ h pr e ep sm hg A g hs)),
    (measurePreserving Γ h pr e ep sm hg F hF).quasiMeasurePreserving.ae
      (ThinPartSourceSmooth.laplace_ae Γ h pr e ep sm hg A g hs)] with y hc hp hl
  exact hc.trans ((laplacian_comp Γ h pr e ep sm hg F hF g hs y).trans (hp.trans hl).symm)

include h ep sm hg hF in
theorem trialMass_comp {ι : Type*} (s : Finset ι) (g : ι → M → ℝ) :
    ThinPartSourceSmooth.trialMass Γ h e s (fun i => g i ∘ F)=ThinPartSourceSmooth.trialMass Γ h e s g := by
  apply Finset.sum_congr rfl
  intro i hi
  exact integral_comp Γ h pr e ep sm hg F hF (fun y => (g i y)^2)

include h ep sm hg hF in
theorem trialEnergy_comp {ι : Type*} (s : Finset ι) (g : ι → M → ℝ) (hs : ∀ i,ContMDiff P IR ∞ (g i)) :
    ThinPartSourceSmooth.trialEnergy Γ h e s (fun i => g i ∘ F)=ThinPartSourceSmooth.trialEnergy Γ h e s g := by
  apply Finset.sum_congr rfl
  intro i hi
  calc
    _ = ∫ y,@norm (TangentSpace P (F y)) _ (ThinPartSourceSmooth.gradient Γ h e (g i) (F y))^2 ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall (gradient_norm_sq Γ h pr e ep sm hg F hF (g i) (hs i)))
    _ = _ := integral_comp Γ h pr e ep sm hg F hF
      (fun y => @norm (TangentSpace P y) _ (ThinPartSourceSmooth.gradient Γ h e (g i) y)^2)

include h ep sm hg hF in
theorem trialResidual_comp {ι : Type*} (s : Finset ι) (g : ι → M → ℝ)
    (hs : ∀ i,ContMDiff P IR ∞ (g i)) (sigma : ℝ) :
    ThinPartSourceSmooth.trialResidual Γ h e s (fun i => g i ∘ F) sigma=
      ThinPartSourceSmooth.trialResidual Γ h e s g sigma := by
  apply Finset.sum_congr rfl
  intro i hi
  calc
    _ = ∫ y,(ThinPartSourceSmooth.laplacian Γ h e (g i) (F y)-sigma*g i (F y))^2 ∂μ := by
      apply integral_congr_ae
      filter_upwards with y
      rw [laplacian_comp Γ h pr e ep sm hg F hF (g i) (hs i) y]
      rfl
    _ = _ := integral_comp Γ h pr e ep sm hg F hF
      (fun y => (ThinPartSourceSmooth.laplacian Γ h e (g i) y-sigma*g i y)^2)

include h ep sm hg hF in
/-- Actual odd smooth original trial families enter intrinsic Temple without a mean-zero,
volume-preservation, operator-domain or Green-identity premise. -/
theorem odd_intrinsic_temple {ι : Type*} (s : Finset ι) (g : ι → M → ℝ)
    (hs : ∀ i,ContMDiff P IR ∞ (g i)) (ho : ∀ i ∈ s,∀ y,g i (F y) = -g i y)
    (nu sigma mu : ℝ) (hmu : mu<nu)
    (hmass : 0<ThinPartSourceSmooth.trialMass Γ h e s g)
    (henergy : ThinPartSourceSmooth.trialEnergy Γ h e s g=mu*ThinPartSourceSmooth.trialMass Γ h e s g)
    (hgap : ∀ v : (T).domain,(∫ y,(v : Lp ℝ 2 μ) y ∂μ)=0 →
      (v : Lp ℝ 2 μ) ∈ (ThinPartSourceOperator.eigenspace Γ h pr e ep sm hg A
        (ThinPartSourceThin.firstValue Γ h e A))ᗮ →
      nu*‖(v : Lp ℝ 2 μ)‖^2 ≤ inner ℝ (T v) (v : Lp ℝ 2 μ)) :
    mu-(ThinPartSourceSmooth.trialResidual Γ h e s g sigma/ThinPartSourceSmooth.trialMass Γ h e s g-
      (mu-sigma)^2)/(nu-mu) ≤ ThinPartIntrinsicSpectrum.lambda1 (M := M) := by
  exact ThinPartSourceSmooth.intrinsic_temple Γ h pr e ep sm hg A s g hs
    (fun i hi => odd_integral_zero Γ h pr e ep sm hg F hF (g i) (ho i hi))
    nu sigma mu hmu hmass henergy hgap
include h ep sm hg hF in
/-- The reference threshold follows for actual odd smooth original trials;
actual metric symmetry supplies zero means and all geometric budgets retain their literal meaning. -/
theorem odd_intrinsic_certified_lower_bound {ι : Type*} (s : Finset ι) (g : ι → M → ℝ)
    (hs : ∀ i,ContMDiff P IR ∞ (g i)) (ho : ∀ i ∈ s,∀ y,g i (F y) = -g i y) (sigma mu : ℝ)
    (hmass : 0<ThinPartSourceSmooth.trialMass Γ h e s g)
    (henergy : ThinPartSourceSmooth.trialEnergy Γ h e s g=mu*ThinPartSourceSmooth.trialMass Γ h e s g)
    (hgap : ∀ v : (T).domain,(∫ y,(v : Lp ℝ 2 μ) y ∂μ)=0 →
      (v : Lp ℝ 2 μ) ∈ (ThinPartSourceOperator.eigenspace Γ h pr e ep sm hg A
        (ThinPartSourceThin.firstValue Γ h e A))ᗮ →
      5.31887*‖(v : Lp ℝ 2 μ)‖^2 ≤ inner ℝ (T v) (v : Lp ℝ 2 μ))
    (hlo : 3.8388872722≤mu) (hhi : mu≤3.8388872818)
    (heta : ThinPartSourceSmooth.trialResidual Γ h e s g sigma/ThinPartSourceSmooth.trialMass Γ h e s g-
      (mu-sigma)^2≤0.000007246951) : 3.838882375554 ≤ ThinPartIntrinsicSpectrum.lambda1 (M := M) := by
  exact ThinPartSourceSmooth.intrinsic_certified_lower_bound Γ h pr e ep sm hg A s g hs
    (fun i hi => odd_integral_zero Γ h pr e ep sm hg F hF (g i) (ho i hi))
    sigma mu hmass henergy hgap hlo hhi heta
end Bolza.ThinPartSourceSymmetry

namespace Bolza.ThinPartSourceSymmetry
open Topology Bundle
open scoped ContDiff Manifold Bundle
open ThinPartFermi
local notation "P" => 𝓘(ℝ,Plane)

/-- A literal orientation-reversing continuous linear equivalence in actual Fermi coordinates. -/
def fermiReflectionLinear : Plane ≃L[ℝ] Plane where
  toLinearEquiv := {
    toFun := fun p => (-p.1,p.2)
    invFun := fun p => (-p.1,p.2)
    left_inv := by intro p; simp
    right_inv := by intro p; simp
    map_add' := by intro p q; ext <;> simp [add_comm]
    map_smul' := by intro r p; ext <;> simp }
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- This nonidentity actual analytic diffeomorphism reverses the radial direction. -/
def fermiReflection : Diffeomorph P P Plane Plane ω where
  toEquiv := fermiReflectionLinear.toLinearEquiv.toEquiv
  contMDiff_toFun := fermiReflectionLinear.contDiff.contMDiff
  contMDiff_invFun := fermiReflectionLinear.symm.contDiff.contMDiff

theorem fermiReflection_apply (p : Plane) : fermiReflection p=(-p.1,p.2) := rfl

theorem fermiReflection_derivative (p : Plane) :
    mfderiv P P fermiReflection p = fermiReflectionLinear.toContinuousLinearMap := by
  rw [mfderiv_eq_fderiv]
  exact fermiReflectionLinear.hasFDerivAt.fderiv

/-- Actual original Fermi metric tangent preservation, without an orientation premise. -/
theorem fermiReflection_metric (p : Plane) (u v : TangentSpace P p) :
    letI : RiemannianBundle (fun q : Plane => TangentSpace P q) := ThinPartFermiCurvature.bundle
    inner ℝ (mfderiv P P fermiReflection p u) (mfderiv P P fermiReflection p v)=inner ℝ u v := by
  letI : RiemannianBundle (fun q : Plane => TangentSpace P q) := ThinPartFermiCurvature.bundle
  rw [ThinPartFermiCurvature.installed_inner,ThinPartFermiCurvature.installed_inner,fermiReflection_derivative]
  change ThinPartFermiCurvature.metric (-p.1,p.2) (-u.1,u.2) (-v.1,v.2)=ThinPartFermiCurvature.metric p u v
  simp [ThinPartFermiCurvature.metric,ThinPartCollarCylinder.metric]

theorem fermiReflection_odd_model :
    (∀ p : Plane,(fermiReflection p).1 = -p.1) ∧
    (fermiReflection (1,0) ≠ (1,0)) ∧ ((1,0) : Plane).1 ≠ 0 := by
  refine ⟨fun _ => rfl,?_,by norm_num⟩
  rw [fermiReflection_apply]
  norm_num
end Bolza.ThinPartSourceSymmetry
