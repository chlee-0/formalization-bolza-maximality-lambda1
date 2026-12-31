/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartConformalLaplacian

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartUniformizingCoefficient
open Set Topology Filter MeasureTheory Bundle
open scoped ContDiff Manifold UpperHalfPlane Bundle ENNReal
open ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts
local notation "P" => 𝓘(ℝ,Plane)
local notation "CR" => 𝓘(ℝ,ℂ)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "E" => Complex.equivRealProdCLM

/-- The literal complex-coordinate representative of an actual H-valued branch. -/
def ambient (H : ℂ → ℍ) (z : ℂ) : ℂ := (H z : ℂ)

/-- The same point map in the real-plane model, without changing any source point. -/
def planeLift (H : ℂ → ℍ) : Plane → ℍ := H ∘ (E).symm

/-- The actual complex inverse-branch derivative determines a metric coefficient,
not a length factor. Local holomorphy and the commuting cover law enter below. -/
def coefficient (H : ℂ → ℍ) (p : Plane) : ℝ :=
  Complex.normSq (deriv (ambient H) ((E).symm p))/(planeLift H p).im^2

/-- The corresponding infinitesimal length factor. Its square, not itself, is
used as the metric and area coefficient in the actual two-dimensional chart. -/
def lengthFactor (H : ℂ → ℍ) (p : Plane) : ℝ :=
  ‖deriv (ambient H) ((E).symm p)‖/(planeLift H p).im

theorem coefficient_eq_length_sq (H : ℂ → ℍ) (p : Plane) :
    coefficient H p=(lengthFactor H p)^2 := by
  rw [coefficient,lengthFactor,div_pow,Complex.sq_norm]

/-- Actual complex differentiability supplies the real derivative by scalar
restriction, with the same literal complex multiplier. -/
theorem real_derivative (H : ℂ → ℍ) (z : ℂ)
    (hd : DifferentiableAt ℂ (ambient H) z) (v : ℂ) :
    fderiv ℝ (ambient H) z v=deriv (ambient H) z*v := by
  rw [hd.fderiv_restrictScalars ℝ]
  change fderiv ℂ (ambient H) z v=deriv (ambient H) z*v
  exact fderiv_eq_deriv_mul

/-- The upper-half-plane singleton atlas derives real manifold differentiability
from actual local complex differentiability; no extra regularity premise is supplied. -/
theorem branch_differentiable (H : ℂ → ℍ) (z : ℂ)
    (hd : DifferentiableAt ℂ (ambient H) z) : MDifferentiableAt CR CR H z := by
  refine mdifferentiableAt_iff_target.mpr ⟨?_,?_⟩
  · exact UpperHalfPlane.isOpenEmbedding_coe.isEmbedding.isInducing.continuousAt_iff.mpr hd.continuousAt
  · exact (hd.restrictScalars ℝ).mdifferentiableAt

theorem lift_differentiable (H : ℂ → ℍ) (p : Plane)
    (hd : DifferentiableAt ℂ (ambient H) ((E).symm p)) :
    MDifferentiableAt P CR (planeLift H) p :=
  (branch_differentiable H ((E).symm p) hd).comp p (E).symm.hasFDerivAt.differentiableAt.mdifferentiableAt

/-- The actual native tangent in complex coordinates has the literal holomorphic
multiplier. Both source models and the singleton H chart are retained. -/
theorem complex_velocity (H : ℂ → ℍ) (p : Plane)
    (hd : DifferentiableAt ℂ (ambient H) ((E).symm p)) (v : Plane) :
    ThinPartFermiCovering.complexTangent (planeLift H p) (mfderiv P CR (planeLift H) p v)=
      deriv (ambient H) ((E).symm p)*(E).symm v := by
  have hc := mfderiv_comp_apply_of_eq p
    (ThinPartFermiCovering.coe_analytic.mdifferentiable (by simp) (planeLift H p))
    (lift_differentiable H p hd) rfl v
  rw [mfderiv_eq_fderiv] at hc
  change fderiv ℝ (ambient H ∘ (E).symm) p v=
    ThinPartFermiCovering.complexTangent (planeLift H p) (mfderiv P CR (planeLift H) p v) at hc
  rw [fderiv_comp p (hd.restrictScalars ℝ) (E).symm.hasFDerivAt.differentiableAt,
    ContinuousLinearMap.comp_apply,(E).symm.hasFDerivAt.fderiv,real_derivative H _ hd] at hc
  exact hc.symm

theorem real_velocity (H : ℂ → ℍ) (p : Plane)
    (hd : DifferentiableAt ℂ (ambient H) ((E).symm p)) (v : Plane) :
    ThinPartFermiCovering.realTangent (planeLift H p) (mfderiv P CR (planeLift H) p v)=
      E (deriv (ambient H) ((E).symm p)*(E).symm v) := by
  change E (ThinPartFermiCovering.complexTangent (planeLift H p) (mfderiv P CR (planeLift H) p v))=_
  rw [complex_velocity H p hd v]

/-- The actual native hyperbolic pairing is the Euclidean pairing times the
literal complex-derivative/height-squared coefficient. -/
theorem native_pairing (H : ℂ → ℍ) (p : Plane)
    (hd : DifferentiableAt ℂ (ambient H) ((E).symm p)) (u v : Plane) :
    upperMetric (planeLift H p)
      (ThinPartFermiCovering.realTangent (planeLift H p) (mfderiv P CR (planeLift H) p u))
      (ThinPartFermiCovering.realTangent (planeLift H p) (mfderiv P CR (planeLift H) p v))=
        coefficient H p*(u.1*v.1+u.2*v.2) := by
  rw [real_velocity H p hd u,real_velocity H p hd v]
  simp [upperMetric,coefficient,Complex.equivRealProdCLM_apply,Complex.equivRealProdCLM_symm_apply,
    Complex.mul_re,Complex.mul_im,Complex.normSq_apply,div_eq_mul_inv]
  ring

/-- The coefficient is nonnegative even before the genuine inverse chart derives
its strict positivity. The actual H height is always nonzero. -/
theorem coefficient_nonneg (H : ℂ → ℍ) (p : Plane) : 0≤coefficient H p :=
  div_nonneg (Complex.normSq_nonneg _) (sq_nonneg _)

/-- Actual holomorphic reparametrization supplies the squared derivative factor.
This is a pointwise chain rule for the literal branch maps, not a chart-correctness
or uniformizing-density identity assumed by name. -/
theorem coefficient_comp (H : ℂ → ℍ) (a : ℂ → ℂ) (p : Plane)
    (hH : DifferentiableAt ℂ (ambient H) (a ((E).symm p)))
    (ha : DifferentiableAt ℂ a ((E).symm p)) :
    coefficient (H ∘ a) p=coefficient H (E (a ((E).symm p)))*Complex.normSq (deriv a ((E).symm p)) := by
  have he : ambient (H ∘ a)=ambient H ∘ a := rfl
  have hc := (hH.hasDerivAt.comp ((E).symm p) ha.hasDerivAt).deriv
  unfold coefficient
  rw [he,hc,Complex.normSq_mul,ContinuousLinearEquiv.symm_apply_apply]
  simp only [planeLift,Function.comp_apply,ContinuousLinearEquiv.symm_apply_apply]
  ring

section OriginalMetric
variable {M : Type*} [PseudoEMetricSpace M] [ChartedSpace Plane M] [IsManifold P ω M]
    [MeasurableSpace M] [BorelSpace M] [RiemannianBundle (fun y : M => TangentSpace P y)]
variable (pr : ℍ → M) (sm : IsLocalDiffeomorph CR P ω pr)
    (c : OpenPartialHomeomorph M Plane) (H : ℂ → ℍ)
    (hd : ∀ p∈c.target,DifferentiableAt ℂ (ambient H) ((E).symm p))
    (hl : ∀ p∈c.target,pr (planeLift H p)=c.symm p)
include sm hd hl

/-- Differentiating the actual commuting inverse-branch equation gives the
original inverse-chart differential. No tangent compatibility law is supplied. -/
theorem source_differential (p : Plane) (hp : p∈c.target) (v : Plane) :
    mfderiv CR P pr (planeLift H p) (mfderiv P CR (planeLift H) p v)=mfderiv P P c.symm p v := by
  have he : pr ∘ planeLift H =ᶠ[𝓝 p] c.symm := by
    filter_upwards [c.open_target.mem_nhds hp] with z hz
    exact hl z hz
  have hc := mfderiv_comp_apply_of_eq p (sm.mdifferentiable (by simp) (planeLift H p))
    (lift_differentiable H p (hd p hp)) rfl v
  have Hs := congrArg (fun L => L v) (he.mfderiv_eq (I := P) (I' := P))
  rw [hc] at Hs
  simpa [tangentSpaceCast] using Hs

variable (hg : ∀ (z : ℍ) (u v : TangentSpace CR z),
    inner ℝ (mfderiv CR P pr z u) (mfderiv CR P pr z v)=
      upperMetric z (ThinPartFermiCovering.realTangent z u) (ThinPartFermiCovering.realTangent z v))
include hg

/-- The same supplied hyperbolic cover and genuine holomorphic inverse branch
derive the actual original conformal metric coefficient. -/
theorem source_metric (p : Plane) (hp : p∈c.target) (u v : Plane) :
    inner ℝ (mfderiv P P c.symm p u) (mfderiv P P c.symm p v)=coefficient H p*(u.1*v.1+u.2*v.2) := by
  have hm := hg (planeLift H p) (mfderiv P CR (planeLift H) p u) (mfderiv P CR (planeLift H) p v)
  rw [source_differential pr sm c H hd hl p hp u,source_differential pr sm c H hd hl p hp v] at hm
  rw [hl p hp] at hm
  exact hm.trans (native_pairing H p (hd p hp) u v)

/-- Genuine chart nondegeneracy derives strict positivity of this actual
uniformizing coefficient. No nonzero branch derivative premise is required. -/
theorem coefficient_positive (hc : c∈IsManifold.maximalAtlas P ω M) (p : Plane) (hp : p∈c.target) :
    0<coefficient H p :=
  ThinPartConformalEnergy.conformal_positive c hc p hp (coefficient H p)
    (source_metric pr sm c H hd hl hg p hp)

theorem branch_derivative_ne_zero (hc : c∈IsManifold.maximalAtlas P ω M) (p : Plane) (hp : p∈c.target) :
    deriv (ambient H) ((E).symm p)≠0 := by
  intro hz
  have Hpos := coefficient_positive pr sm c H hd hl hg hc p hp
  simp [coefficient,hz] at Hpos

/-- The independent original inverse-chart Gram density equals the derived
complex derivative/height-squared coefficient. -/
theorem coefficient_density (hc : c∈IsManifold.maximalAtlas P ω M) (p : Plane) (hp : p∈c.target) :
    ThinPartSourceChartGram.density c.symm p=coefficient H p :=
  ThinPartSheetBudgets.conformal_density c.symm p (coefficient H p) (coefficient_nonneg H p)
    (source_metric pr sm c H hd hl hg p hp)

theorem lengthFactor_positive (hc : c∈IsManifold.maximalAtlas P ω M) (p : Plane) (hp : p∈c.target) :
    0<lengthFactor H p :=
  div_pos (norm_pos_iff.mpr (branch_derivative_ne_zero pr sm c H hd hl hg hc p hp)) (planeLift H p).im_pos

/-- Two actual holomorphic inverse branches of the same supplied cover and
original chart give exactly the same metric coefficient, without coherent lifts. -/
theorem coefficient_independent (K : ℂ → ℍ)
    (hk : ∀ p∈c.target,DifferentiableAt ℂ (ambient K) ((E).symm p))
    (hkl : ∀ p∈c.target,pr (planeLift K p)=c.symm p) (p : Plane) (hp : p∈c.target) :
    coefficient H p=coefficient K p := by
  have h1 := source_metric pr sm c H hd hl hg p hp (1,0) (1,0)
  have h2 := source_metric pr sm c K hk hkl hg p hp (1,0) (1,0)
  simpa using h1.symm.trans h2
end OriginalMetric

section ActualSource
variable {M : Type*} [PseudoEMetricSpace M] [ChartedSpace Plane M] [IsManifold P ω M]
    [MeasurableSpace M] [BorelSpace M] [RiemannianBundle (fun y : M => TangentSpace P y)] [CompactSpace M]
variable (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (pr : ℍ → M) (e : Ambient Γ ≃ₜ M)
    (ep : ∀ z,e (ambientProjection Γ z)=pr z) (sm : IsLocalDiffeomorph CR P ω pr)
    (hg : ∀ (z : ℍ) (u v : TangentSpace CR z),
      inner ℝ (mfderiv CR P pr z u) (mfderiv CR P pr z v)=
        upperMetric z (ThinPartFermiCovering.realTangent z u) (ThinPartFermiCovering.realTangent z v))
local notation "μ" => ThinPartSourceVolume.metricVolume Γ h e
include h ep sm hg

/-- An actual commuting holomorphic inverse branch determines the entire
original connection-trace Laplace representative, with no supplied q metric law. -/
theorem source_laplacian :
    letI := ThinPartSourceMetricRegularity.source_analytic_bundle pr sm hg
      (ThinPartCurvatureIntegral.source_surjective Γ pr e ep)
    letI : IsContMDiffRiemannianBundle P 1 Plane (fun y : M => TangentSpace P y) :=
      IsContMDiffRiemannianBundle.of_le (show (1 : ℕ∞ω) ≤ ω by simp)
    ∀ (c : OpenPartialHomeomorph M Plane) (hc : c∈IsManifold.maximalAtlas P ω M) (H : ℂ → ℍ),
      (∀ p∈c.target,DifferentiableAt ℂ (ambient H) ((E).symm p)) →
      (∀ p∈c.target,pr (planeLift H p)=c.symm p) →
      ∀ (g : M → ℝ),ContMDiff P IR ∞ g → ∀ p∈c.target,
        ThinPartSourceSmooth.laplacian Γ h e g (c.symm p)=
          ThinPartConformalLaplacian.flatLaplacian (g ∘ c.symm) p/coefficient H p := by
  letI := ThinPartSourceMetricRegularity.source_analytic_bundle pr sm hg
    (ThinPartCurvatureIntegral.source_surjective Γ pr e ep)
  letI : IsContMDiffRiemannianBundle P 1 Plane (fun y : M => TangentSpace P y) :=
    IsContMDiffRiemannianBundle.of_le (show (1 : ℕ∞ω) ≤ ω by simp)
  intro c hc H hd hl g hs p hp
  exact ThinPartConformalLaplacian.source_laplacian Γ h pr e ep sm hg c hc (coefficient H)
    (source_metric pr sm c H hd hl hg) g hs p hp

/-- The same literal original smooth trials have all three coordinate Temple
integrands with their actual branch coefficient. Metric coefficient, positivity,
volume, domain/Green and Laplacian/integral laws are derived. -/
theorem source_budget_integrals :
    letI := ThinPartSourceMetricRegularity.source_analytic_bundle pr sm hg
      (ThinPartCurvatureIntegral.source_surjective Γ pr e ep)
    letI : IsContMDiffRiemannianBundle P 1 Plane (fun y : M => TangentSpace P y) :=
      IsContMDiffRiemannianBundle.of_le (show (1 : ℕ∞ω) ≤ ω by simp)
    ∀ {ι : Type*} [Fintype ι] (c : OpenPartialHomeomorph M Plane)
      (hc : c∈IsManifold.maximalAtlas P ω M) (H : ℂ → ℍ),
      (∀ p∈c.target,DifferentiableAt ℂ (ambient H) ((E).symm p)) →
      (∀ p∈c.target,pr (planeLift H p)=c.symm p) →
      ∀ (g : ι → M → ℝ),(∀ i,ContMDiff P IR ∞ (g i)) → ∀ sigma : ℝ,
        (∫ y in c.source,ThinPartChamberBudgets.massDensity g y ∂μ)=
          ∑ i,∫ p in c.target,coefficient H p*(g i (c.symm p))^2 ∧
        (∫ y in c.source,ThinPartChamberBudgets.energyDensity Γ h e g y ∂μ)=
          ∑ i,∫ p in c.target,(fderiv ℝ (g i ∘ c.symm) p (1,0))^2+(fderiv ℝ (g i ∘ c.symm) p (0,1))^2 ∧
        (∫ y in c.source,ThinPartChamberBudgets.residualDensity Γ h e g sigma y ∂μ)=
          ∑ i,∫ p in c.target,coefficient H p*
            (ThinPartConformalLaplacian.flatLaplacian (g i ∘ c.symm) p/coefficient H p-sigma*g i (c.symm p))^2 := by
  letI := ThinPartSourceMetricRegularity.source_analytic_bundle pr sm hg
    (ThinPartCurvatureIntegral.source_surjective Γ pr e ep)
  letI : IsContMDiffRiemannianBundle P 1 Plane (fun y : M => TangentSpace P y) :=
    IsContMDiffRiemannianBundle.of_le (show (1 : ℕ∞ω) ≤ ω by simp)
  intro ι _ c hc H hd hl g hs sigma
  have hm := source_metric pr sm c H hd hl hg
  have hmk := ThinPartConformalEnergy.chart_family_integrals Γ h pr e ep sm hg c hc (coefficient H) hm g hs
  exact ⟨hmk.1,hmk.2,ThinPartConformalLaplacian.source_family_residual_integral Γ h pr e ep sm hg c hc
    (coefficient H) hm g hs sigma⟩
end ActualSource

/-- A genuine nonconstant upper-half-plane local branch has the inverse-height-
squared coefficient. No globally holomorphic map from all of C to H is asserted. -/
theorem ofComplex_coefficient (p : Plane) (hp : 0<p.2) :
    coefficient UpperHalfPlane.ofComplex p=1/p.2^2 := by
  have him : 0<((E).symm p).im := by simpa [Complex.equivRealProdCLM_symm_apply] using hp
  have he := UpperHalfPlane.eventuallyEq_coe_comp_ofComplex him
  have hder : deriv (ambient UpperHalfPlane.ofComplex) ((E).symm p)=1 := by
    change deriv (UpperHalfPlane.coe ∘ UpperHalfPlane.ofComplex) ((E).symm p)=1
    rw [he.deriv_eq]
    simp
  have hheight : (planeLift UpperHalfPlane.ofComplex p).im=p.2 := by
    change (UpperHalfPlane.ofComplex ((E).symm p)).im=p.2
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos him]
    simp [Complex.equivRealProdCLM_symm_apply]
  rw [coefficient,hder,hheight]
  simp

theorem two_heights_model : coefficient UpperHalfPlane.ofComplex (0,1)=1 ∧
    coefficient UpperHalfPlane.ofComplex (0,2)=1/4 := by
  constructor
  · rw [ofComplex_coefficient (0,1) (by norm_num)]
    norm_num
  · rw [ofComplex_coefficient (0,2) (by norm_num)]
    norm_num

end Bolza.ThinPartUniformizingCoefficient
