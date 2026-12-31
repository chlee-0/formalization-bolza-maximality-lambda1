/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartSourceTemple

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartSourceSmooth
open Topology Set Filter MeasureTheory Bundle
open scoped ContDiff Manifold Bundle UpperHalfPlane ENNReal InnerProductSpace
open ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts
local notation "P" => 𝓘(ℝ,Plane)
local notation "IR" => 𝓘(ℝ,ℝ)
variable {M : Type*} [PseudoEMetricSpace M] [ChartedSpace Plane M] [IsManifold P ω M]
    [MeasurableSpace M] [BorelSpace M] [RiemannianBundle (fun y : M => TangentSpace P y)]
    [CompactSpace M]
variable (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (pr : ℍ → M) (e : Ambient Γ ≃ₜ M)
    (ep : ∀ z,e (ambientProjection Γ z)=pr z) (sm : IsLocalDiffeomorph 𝓘(ℝ,ℂ) P ω pr)
    (hg : ∀ (z : ℍ) (u v : TangentSpace 𝓘(ℝ,ℂ) z),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) P pr z u) (mfderiv 𝓘(ℝ,ℂ) P pr z v) =
        upperMetric z (ThinPartFermiCovering.realTangent z u) (ThinPartFermiCovering.realTangent z v))
local notation "ha" => ThinPartIsometryAnalytic.groups_analytic Γ
local notation "μ" => ThinPartSourceVolume.metricVolume Γ h e
local notation "ν" => ThinPartAmbientVolume.metricVolume Γ h
local notation "U" => ThinPartSourceVolume.scalarL2Equiv Γ h pr e ep sm hg

include h ep sm in
/-- Actual smooth pullback along the established original source diffeomorphism. -/
theorem pull_smooth (g : M → ℝ) (hs : ContMDiff P IR ∞ g) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    ContMDiff P IR ∞ (g ∘ e) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  exact hs.comp ((ThinPartSmoothSource.forward_analytic Γ h pr e ep sm).of_le (by simp))

include h in
/-- Compactness supplies compact support for every actual scalar pullback. -/
theorem pull_compact (g : M → ℝ) : HasCompactSupport (g ∘ e) := by
  letI : CompactSpace (Ambient Γ) := e.symm.compactSpace
  exact HasCompactSupport.of_compactSpace _

/-- The actual L2 class of a smooth original scalar. Its representative equality is derived below. -/
def value (g : M → ℝ) (hs : ContMDiff P IR ∞ g) : Lp ℝ 2 μ :=
  (U).symm (ThinPartAmbientSmoothScalar.smoothValue Γ h ha (g ∘ e)
    (pull_smooth Γ h pr e ep sm g hs) (pull_compact Γ h e g))

include h ep sm hg in
/-- This actual source L2 class represents the literal original function almost everywhere. -/
theorem value_ae (g : M → ℝ) (hs : ContMDiff P IR ∞ g) :
    ∀ᵐ y ∂μ,value Γ h pr e ep sm hg g hs y=g y := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  have hn := (ThinPartAmbientWeakTests.compact_memLp Γ h ha (g ∘ e)
    (pull_smooth Γ h pr e ep sm g hs).continuous (pull_compact Γ h e g)).coeFn_toLp
  have hi := (ThinPartSourceVolume.inverse_measurePreserving Γ h pr e ep sm hg).quasiMeasurePreserving.ae hn
  filter_upwards [ThinPartSourceVolume.scalarPush_ae Γ h pr e ep sm hg
    (ThinPartAmbientSmoothScalar.smoothValue Γ h ha (g ∘ e)
      (pull_smooth Γ h pr e ep sm g hs) (pull_compact Γ h e g)),hi] with y hy hn
  change value Γ h pr e ep sm hg g hs y = _ at hy
  rw [hy,show ThinPartAmbientSmoothScalar.smoothValue Γ h ha (g ∘ e)
      (pull_smooth Γ h pr e ep sm g hs) (pull_compact Γ h e g) (e.symm y)=g (e (e.symm y)) from hn,
    e.apply_symm_apply]

variable (A : ThinPartAmbientL2.Cover Γ h)
local notation "T" => ThinPartSourceOperator.laplace Γ h pr e ep sm hg A

/-- Smooth source data are placed in the genuine stronger domain by the proved all-H1 identity. -/
def element (g : M → ℝ) (hs : ContMDiff P IR ∞ g) : (T).domain :=
  (ThinPartSourceOperator.domainIsometry Γ h pr e ep sm hg A).symm
    ⟨ThinPartAmbientSmoothScalar.smoothValue Γ h ha (g ∘ e)
      (pull_smooth Γ h pr e ep sm g hs) (pull_compact Γ h e g),
      (ThinPartAmbientOperator.smooth_operator A ha (g ∘ e)
        (pull_smooth Γ h pr e ep sm g hs) (pull_compact Γ h e g)).choose⟩

include h ep sm hg in
theorem element_value (g : M → ℝ) (hs : ContMDiff P IR ∞ g) :
    (element Γ h pr e ep sm hg A g hs : Lp ℝ 2 μ)=value Γ h pr e ep sm hg g hs := rfl

include h ep sm hg in
/-- No spectral principle is supplied: the actual source operator evaluates to the geometric load. -/
theorem element_laplace (g : M → ℝ) (hs : ContMDiff P IR ∞ g) :
    T (element Γ h pr e ep sm hg A g hs) =
      (U).symm (ThinPartAmbientOperator.smoothLaplace ha (g ∘ e)
        (pull_smooth Γ h pr e ep sm g hs) (pull_compact Γ h e g)) := by
  apply (U).injective
  rw [ThinPartSourceOperator.laplace_intertwine,LinearIsometryEquiv.apply_symm_apply]
  change ThinPartAmbientOperator.laplace A ha
    ((ThinPartSourceOperator.domainIsometry Γ h pr e ep sm hg A)
      ((ThinPartSourceOperator.domainIsometry Γ h pr e ep sm hg A).symm _)) = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact (ThinPartAmbientOperator.smooth_operator A ha (g ∘ e)
    (pull_smooth Γ h pr e ep sm g hs) (pull_compact Γ h e g)).choose_spec

/-- The original metric tangent obtained from the actual smooth pullback gradient. -/
def gradient (g : M → ℝ) : M → Plane :=
  ThinPartSourceTests.pushforward Γ h e (ThinPartAmbientSmoothScalar.smoothGradient Γ h (g ∘ e))

/-- This gradient is a genuine compact original C1 test field. -/
def gradientTest (g : M → ℝ) (hs : ContMDiff P IR ∞ g) : ThinPartSourceTests.TestField M :=
  ThinPartSourceTests.pushforwardTest Γ h pr e ep sm
    (ThinPartAmbientSmoothScalar.gradientTest Γ h ha (g ∘ e)
      (pull_smooth Γ h pr e ep sm g hs) (pull_compact Γ h e g))

include h ep sm hg in
/-- The transported tangent is exactly the gradient of the literal original differential. -/
theorem gradient_pair (g : M → ℝ) (hs : ContMDiff P IR ∞ g) (y : M) (v : Plane) :
    @inner ℝ (TangentSpace P y) _ (gradient Γ h e g y) v =
      (NormedSpace.fromTangentSpace (g y)) (mfderiv P IR g y v) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  have hp := ThinPartSourceTests.pullback_inner Γ h pr e ep sm hg (gradient Γ h e g)
    (fun _ => v) (e.symm y)
  rw [gradient,ThinPartSourceTests.pullback_pushforward Γ h pr e ep sm,
    ThinPartSourceTests.pullback_inverse_formula Γ h pr e ep sm,e.apply_symm_apply] at hp
  rw [ThinPartAmbientMetric.installed_inner,
    ThinPartAmbientSmoothScalar.smoothGradient_pair Γ h ha (g ∘ e)
      (pull_smooth Γ h pr e ep sm g hs)] at hp
  calc
    _ = ThinPartAmbientSmoothScalar.scalarDifferential Γ h (g ∘ e) (e.symm y)
        (mfderiv P P e.symm y v) := hp.symm
    _ = _ := by
      have hc := mfderiv_comp_apply_of_eq y
        ((pull_smooth Γ h pr e ep sm g hs).mdifferentiable (by simp) _)
        ((ThinPartSmoothSource.inverse_analytic Γ h pr e ep sm).mdifferentiable (by simp) y) rfl v
      have he : (g ∘ e) ∘ e.symm = g := by funext u; simp
      rw [he] at hc
      change mfderiv P IR (g ∘ e) (e.symm y) (mfderiv P P e.symm y v) = mfderiv P IR g y v
      exact hc.symm

include h ep sm hg in
/-- The original differential characterizes the gradient uniquely, independently of a chosen lift. -/
theorem gradient_unique (g : M → ℝ) (hs : ContMDiff P IR ∞ g) (V : M → Plane)
    (hV : ∀ y v,@inner ℝ (TangentSpace P y) _ (V y) v =
      (NormedSpace.fromTangentSpace (g y)) (mfderiv P IR g y v)) : V=gradient Γ h e g := by
  funext y
  exact ext_inner_right ℝ (E := TangentSpace P y)
    (fun v => (hV y v).trans (gradient_pair Γ h pr e ep sm hg g hs y v).symm)

include h ep sm hg in
/-- Literal constants have the genuine zero original gradient. -/
theorem gradient_const (c : ℝ) : gradient Γ h e (fun _ : M => c) = fun _ => 0 := by
  exact (gradient_unique Γ h pr e ep sm hg (fun _ => c) contMDiff_const (fun _ => 0)
    (fun y v => by simp)).symm

include h ep sm hg in
/-- A genuine nonzero original smooth-domain scalar, without an assumed positive area value. -/
theorem element_one_ne_zero :
    (element Γ h pr e ep sm hg A (fun _ : M => (1 : ℝ)) contMDiff_const : Lp ℝ 2 μ) ≠ 0 := by
  intro hz
  have hv := value_ae Γ h pr e ep sm hg (fun _ : M => (1 : ℝ)) contMDiff_const
  rw [← element_value Γ h pr e ep sm hg A (fun _ : M => (1 : ℝ)) contMDiff_const,hz] at hv
  have hf : ∀ᵐ y ∂μ,False := by
    filter_upwards [hv,Lp.coeFn_zero ℝ 2 μ] with y hy h0
    rw [h0] at hy
    norm_num at hy
  have hm0 : μ univ=0 := by simpa only [not_false_eq_true,setOf_true] using (ae_iff.mp hf)
  have hp := ThinPartSourceVolume.metricVolume_open_positive Γ h pr e ep sm hg univ isOpen_univ
    ⟨e (ambientProjection Γ (⟨Complex.I,by simp⟩ : ℍ)),mem_univ _⟩
  rw [hm0] at hp
  exact (lt_irrefl 0) hp

include h ep sm hg in
/-- Actual trial mass is the literal original-volume square integral. -/
theorem mass_formula (g : M → ℝ) (hs : ContMDiff P IR ∞ g) :
    ‖(element Γ h pr e ep sm hg A g hs : Lp ℝ 2 μ)‖^2 = ∫ y,(g y)^2 ∂μ := by
  rw [element_value,← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [value_ae Γ h pr e ep sm hg g hs] with y hy
  simp [hy,pow_two]

include h ep sm hg in
/-- The exact operator energy is the original installed metric gradient square integral. -/
theorem energy_formula (g : M → ℝ) (hs : ContMDiff P IR ∞ g) :
    inner ℝ (T (element Γ h pr e ep sm hg A g hs))
      (element Γ h pr e ep sm hg A g hs : Lp ℝ 2 μ) =
      ∫ y,@norm (TangentSpace P y) _ (gradient Γ h e g y)^2 ∂μ := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  let w := ThinPartAmbientSmoothScalar.smoothH1 Γ h ha A (g ∘ e)
    (pull_smooth Γ h pr e ep sm g hs) (pull_compact Γ h e g)
  have hw := ThinPartAmbientOperator.smoothLaplace_weak A ha (g ∘ e)
    (pull_smooth Γ h pr e ep sm g hs) (pull_compact Γ h e g) w
  have he : U (element Γ h pr e ep sm hg A g hs : Lp ℝ 2 μ) =
      ThinPartAmbientScalarH1.value A ha w := by
    rw [element_value]
    exact (U).apply_symm_apply _
  have hn := (U).inner_map_map (T (element Γ h pr e ep sm hg A g hs))
    (element Γ h pr e ep sm hg A g hs : Lp ℝ 2 μ)
  rw [element_laplace,LinearIsometryEquiv.apply_symm_apply,he] at hn
  have hk : ThinPartAmbientResolvent.dirichlet A ha w w =
      ∫ q,@norm (TangentSpace P q) _
        (ThinPartAmbientSmoothScalar.smoothGradient Γ h (g ∘ e) q)^2 ∂ν := by
    rw [ThinPartAmbientResolvent.dirichlet_integral]
    apply integral_congr_ae
    filter_upwards [ThinPartAmbientSmoothScalar.smoothH1_gradient Γ h ha A (g ∘ e)
      (pull_smooth Γ h pr e ep sm g hs) (pull_compact Γ h e g)] with q hq
    change ThinPartAmbientScalarH1.gradient A ha w q = _ at hq
    rw [hq,real_inner_self_eq_norm_sq]
  have hi := (ThinPartSourceTests.pushforward_energy Γ h pr e ep sm hg
    (ThinPartAmbientSmoothScalar.smoothGradient Γ h (g ∘ e))
    (ThinPartAmbientSmoothScalar.smoothGradient_energy Γ h ha (g ∘ e)
      (pull_smooth Γ h pr e ep sm g hs) (pull_compact Γ h e g))).2
  rw [element_laplace Γ h pr e ep sm hg A g hs]
  exact hn.symm.trans (hw.symm.trans (hk.trans hi.symm))

variable [IsContMDiffRiemannianBundle P 1 Plane (fun y : M => TangentSpace P y)]

/-- Negative divergence uses the actual installed library Levi-Civita connection trace. -/
def laplacian (g : M → ℝ) (y : M) : ℝ := -ThinPartMetricDivergence.divergence (gradient Γ h e g) y

include h ep sm hg in
/-- The smooth domain operator has the actual original connection-trace -div grad representative. -/
theorem laplace_ae (g : M → ℝ) (hs : ContMDiff P IR ∞ g) :
    ∀ᵐ y ∂μ,T (element Γ h pr e ep sm hg A g hs) y=laplacian Γ h e g y := by
  let G := ThinPartAmbientSmoothScalar.gradientTest Γ h ha (g ∘ e)
    (pull_smooth Γ h pr e ep sm g hs) (pull_compact Γ h e g)
  have hn : ∀ᵐ q ∂ν,ThinPartAmbientOperator.smoothLaplace ha (g ∘ e)
      (pull_smooth Γ h pr e ep sm g hs) (pull_compact Γ h e g) q =
      -ThinPartAmbientDivergence.divergence Γ h G.field q := by
    filter_upwards [Lp.coeFn_neg (ThinPartAmbientWeakTests.divergenceL2 Γ h ha G),
      (ThinPartAmbientWeakTests.divergence_memLp Γ h ha G).coeFn_toLp] with q hq hr
    change ThinPartAmbientOperator.smoothLaplace ha (g ∘ e)
      (pull_smooth Γ h pr e ep sm g hs) (pull_compact Γ h e g) q = _ at hq
    rw [hq]
    change -(ThinPartAmbientWeakTests.divergenceL2 Γ h ha G q) = _
    change ThinPartAmbientWeakTests.divergenceL2 Γ h ha G q = _ at hr
    rw [hr]
  rw [element_laplace Γ h pr e ep sm hg A g hs]
  have hi := (ThinPartSourceVolume.inverse_measurePreserving Γ h pr e ep sm hg).quasiMeasurePreserving.ae hn
  filter_upwards [ThinPartSourceVolume.scalarPush_ae Γ h pr e ep sm hg
    (ThinPartAmbientOperator.smoothLaplace ha (g ∘ e)
      (pull_smooth Γ h pr e ep sm g hs) (pull_compact Γ h e g)),hi] with y hy hn
  change (U).symm _ y = _ at hy
  rw [hy,hn]
  have hd := congrFun (ThinPartMetricDivergence.source_divergence Γ h pr e ep sm hg
    (gradient Γ h e g) (gradientTest Γ h pr e ep sm g hs).regular) y
  rw [gradient,ThinPartSourceTests.divergence_pushforward Γ h pr e ep sm] at hd
  exact congrArg Neg.neg hd
include h ep sm hg in
/-- The actual stronger-domain residual has the literal original-volume square integral. -/
theorem residual_formula (g : M → ℝ) (hs : ContMDiff P IR ∞ g) (sigma : ℝ) :
    ‖T (element Γ h pr e ep sm hg A g hs)-sigma •
        (element Γ h pr e ep sm hg A g hs : Lp ℝ 2 μ)‖^2 =
      ∫ y,(laplacian Γ h e g y-sigma*g y)^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [laplace_ae Γ h pr e ep sm hg A g hs,value_ae Γ h pr e ep sm hg g hs,
    Lp.coeFn_sub (T (element Γ h pr e ep sm hg A g hs))
      (sigma • (element Γ h pr e ep sm hg A g hs : Lp ℝ 2 μ)),
    Lp.coeFn_smul sigma (element Γ h pr e ep sm hg A g hs : Lp ℝ 2 μ)] with y hl hv hd hm
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at hd hm
  rw [hd,hm,hl,element_value Γ h pr e ep sm hg A g hs,hv]
  simp [pow_two]
variable {ι : Type*}

/-- Literal original-volume mass of a finite smooth scalar family. -/
def trialMass (s : Finset ι) (g : ι → M → ℝ) : ℝ := ∑ i ∈ s,∫ y,(g i y)^2 ∂μ

/-- Literal original metric gradient energy of that actual family. -/
def trialEnergy (s : Finset ι) (g : ι → M → ℝ) : ℝ :=
  ∑ i ∈ s,∫ y,@norm (TangentSpace P y) _ (gradient Γ h e (g i) y)^2 ∂μ

/-- Literal original connection-trace residual of the same actual family. -/
def trialResidual (s : Finset ι) (g : ι → M → ℝ) (sigma : ℝ) : ℝ :=
  ∑ i ∈ s,∫ y,(laplacian Γ h e (g i) y-sigma*g i y)^2 ∂μ

include h ep sm hg in
theorem family_mass (s : Finset ι) (g : ι → M → ℝ) (hs : ∀ i,ContMDiff P IR ∞ (g i)) :
    ThinPartTemple.mass T s (fun i => element Γ h pr e ep sm hg A (g i) (hs i)) = trialMass Γ h e s g := by
  apply Finset.sum_congr rfl
  intro i hi
  exact mass_formula Γ h pr e ep sm hg A (g i) (hs i)

include h ep sm hg in
theorem family_energy (s : Finset ι) (g : ι → M → ℝ) (hs : ∀ i,ContMDiff P IR ∞ (g i)) :
    ThinPartTemple.energy T s (fun i => element Γ h pr e ep sm hg A (g i) (hs i)) = trialEnergy Γ h e s g := by
  apply Finset.sum_congr rfl
  intro i hi
  exact energy_formula Γ h pr e ep sm hg A (g i) (hs i)

include h ep sm hg in
theorem family_residual (s : Finset ι) (g : ι → M → ℝ) (hs : ∀ i,ContMDiff P IR ∞ (g i)) (sigma : ℝ) :
    ThinPartTemple.residual T s (fun i => element Γ h pr e ep sm hg A (g i) (hs i)) sigma =
      trialResidual Γ h e s g sigma := by
  apply Finset.sum_congr rfl
  intro i hi
  exact residual_formula Γ h pr e ep sm hg A (g i) (hs i) sigma

include h ep sm hg in
/-- Smooth original functions enter Temple with derived stronger-domain membership and all
three literal geometric integral budgets. Only the genuine complementary gap remains spectral input. -/
theorem intrinsic_temple (s : Finset ι) (g : ι → M → ℝ) (hs : ∀ i,ContMDiff P IR ∞ (g i))
    (hm : ∀ i ∈ s,(∫ y,g i y ∂μ)=0) (nu sigma mu : ℝ) (hmu : mu<nu)
    (hmass : 0<trialMass Γ h e s g) (henergy : trialEnergy Γ h e s g=mu*trialMass Γ h e s g)
    (hgap : ∀ v : (T).domain,(∫ y,(v : Lp ℝ 2 μ) y ∂μ)=0 →
      (v : Lp ℝ 2 μ) ∈ (ThinPartSourceOperator.eigenspace Γ h pr e ep sm hg A
        (ThinPartSourceThin.firstValue Γ h e A))ᗮ →
      nu*‖(v : Lp ℝ 2 μ)‖^2 ≤ inner ℝ (T v) (v : Lp ℝ 2 μ)) :
    mu-(trialResidual Γ h e s g sigma/trialMass Γ h e s g-(mu-sigma)^2)/(nu-mu) ≤
      ThinPartIntrinsicSpectrum.lambda1 (M := M) := by
  have hz (i : ι) : (∫ y,(element Γ h pr e ep sm hg A (g i) (hs i) : Lp ℝ 2 μ) y ∂μ) =
      ∫ y,g i y ∂μ := by
    rw [element_value]
    exact integral_congr_ae (value_ae Γ h pr e ep sm hg (g i) (hs i))
  have hh := ThinPartSourceTemple.intrinsic_lower_bound Γ h pr e ep sm hg A nu sigma mu hmu s
    (fun i => element Γ h pr e ep sm hg A (g i) (hs i))
    (fun i hi => (hz i).trans (hm i hi))
    (by rwa [family_mass Γ h pr e ep sm hg A s g hs])
    (by rwa [family_energy Γ h pr e ep sm hg A s g hs,family_mass Γ h pr e ep sm hg A s g hs]) hgap
  rwa [family_residual Γ h pr e ep sm hg A s g hs sigma,family_mass Γ h pr e ep sm hg A s g hs] at hh
include h ep sm hg in
/-- The rational endpoint follows from literal original smooth trial integrals
and the actual complementary gap; smooth stronger-domain admission is derived here. -/
theorem intrinsic_certified_lower_bound (s : Finset ι) (g : ι → M → ℝ)
    (hs : ∀ i,ContMDiff P IR ∞ (g i)) (hm : ∀ i ∈ s,(∫ y,g i y ∂μ)=0) (sigma mu : ℝ)
    (hmass : 0<trialMass Γ h e s g) (henergy : trialEnergy Γ h e s g=mu*trialMass Γ h e s g)
    (hgap : ∀ v : (T).domain,(∫ y,(v : Lp ℝ 2 μ) y ∂μ)=0 →
      (v : Lp ℝ 2 μ) ∈ (ThinPartSourceOperator.eigenspace Γ h pr e ep sm hg A
        (ThinPartSourceThin.firstValue Γ h e A))ᗮ →
      5.31887*‖(v : Lp ℝ 2 μ)‖^2 ≤ inner ℝ (T v) (v : Lp ℝ 2 μ))
    (hlo : 3.8388872722≤mu) (hhi : mu≤3.8388872818)
    (heta : trialResidual Γ h e s g sigma/trialMass Γ h e s g-(mu-sigma)^2≤0.000007246951) :
    3.838882375554 ≤ ThinPartIntrinsicSpectrum.lambda1 (M := M) := by
  apply ThinPartTemple.certified_arithmetic mu _ _ hlo hhi heta
  exact intrinsic_temple Γ h pr e ep sm hg A s g hs hm 5.31887 sigma mu (by linarith) hmass henergy hgap
end Bolza.ThinPartSourceSmooth
