/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartSheetBudgets

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartConformalEnergy
open Set Topology MeasureTheory Bundle
open scoped UpperHalfPlane ContDiff Manifold ENNReal Bundle InnerProductSpace
open ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts
local notation "P" => 𝓘(ℝ,Plane)
local notation "IR" => 𝓘(ℝ,ℝ)
variable {M : Type*} [PseudoEMetricSpace M] [ChartedSpace Plane M] [IsManifold P ω M]
    [MeasurableSpace M] [BorelSpace M] [RiemannianBundle (fun y : M => TangentSpace P y)]

/-- The genuine chart differential and its inverse are inverse on their actual domains. -/
theorem inverse_chart_derivative (c : OpenPartialHomeomorph M Plane)
    (hc : c∈IsManifold.maximalAtlas P ω M) (p : Plane) (hp : p∈c.target)
    (v : TangentSpace P (c.symm p)) :
    mfderiv P P c.symm p (mfderiv P P c (c.symm p) v)=v := by
  have hd : c.MDifferentiable P P := ⟨fun y hy =>
    ((contMDiffAt_of_mem_maximalAtlas hc hy).mdifferentiableAt (by simp)).mdifferentiableWithinAt,
    fun y hy => ((contMDiffAt_symm_of_mem_maximalAtlas hc hy).mdifferentiableAt (by simp)).mdifferentiableWithinAt⟩
  have H := congrArg (fun L => L v) (hd.symm_comp_deriv (c.map_target hp))
  change mfderiv P P c.symm (c (c.symm p)) (mfderiv P P c (c.symm p) v)=v at H
  rwa [c.right_inv hp] at H

/-- A genuine conformal chart has strictly positive metric coefficient, derived
from the nonzero inverse-chart differential and positive definiteness. -/
theorem conformal_positive (c : OpenPartialHomeomorph M Plane)
    (hc : c∈IsManifold.maximalAtlas P ω M) (p : Plane) (hp : p∈c.target) (q : ℝ)
    (hm : ∀ u v : Plane,inner ℝ (mfderiv P P c.symm p u) (mfderiv P P c.symm p v)=q*(u.1*v.1+u.2*v.2)) :
    0<q := by
  have hd : c.MDifferentiable P P := ⟨fun y hy =>
    ((contMDiffAt_of_mem_maximalAtlas hc hy).mdifferentiableAt (by simp)).mdifferentiableWithinAt,
    fun y hy => ((contMDiffAt_symm_of_mem_maximalAtlas hc hy).mdifferentiableAt (by simp)).mdifferentiableWithinAt⟩
  have hi := congrArg (fun L => L ((1,0) : Plane)) (hd.comp_symm_deriv hp)
  have hn : mfderiv P P c.symm p ((1,0) : Plane)≠0 := by
    intro hz
    change mfderiv P P c (c.symm p) (mfderiv P P c.symm p (1,0))=(1,0) at hi
    rw [hz,map_zero] at hi
    exact zero_ne_one (congrArg Prod.fst hi)
  have H := real_inner_self_pos.mpr hn
  rw [hm] at H
  norm_num at H
  exact H

variable [CompactSpace M]
variable (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (pr : ℍ → M) (e : Ambient Γ ≃ₜ M)
    (ep : ∀ z,e (ambientProjection Γ z)=pr z) (sm : IsLocalDiffeomorph 𝓘(ℝ,ℂ) P ω pr)
    (hg : ∀ (z : ℍ) (u v : TangentSpace 𝓘(ℝ,ℂ) z),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) P pr z u) (mfderiv 𝓘(ℝ,ℂ) P pr z v)=
        upperMetric z (ThinPartFermiCovering.realTangent z u) (ThinPartFermiCovering.realTangent z v))
local notation "μ" => ThinPartSourceVolume.metricVolume Γ h e
include h ep sm hg

/-- Coordinate derivatives of a literal smooth original scalar pair with its actual
original metric gradient. No coordinate gradient correctness premise is supplied. -/
theorem chart_derivative (c : OpenPartialHomeomorph M Plane)
    (hc : c∈IsManifold.maximalAtlas P ω M) (g : M → ℝ) (hs : ContMDiff P IR ∞ g)
    (p : Plane) (hp : p∈c.target) (v : Plane) :
    fderiv ℝ (g ∘ c.symm) p v =
      @inner ℝ (TangentSpace P (c.symm p)) _ (ThinPartSourceSmooth.gradient Γ h e g (c.symm p))
        (mfderiv P P c.symm p v) := by
  rw [ThinPartSourceSmooth.gradient_pair Γ h pr e ep sm hg g hs]
  have H := mfderiv_comp_apply_of_eq p (hs.mdifferentiable (by simp) (c.symm p))
    ((contMDiffAt_symm_of_mem_maximalAtlas hc hp).mdifferentiableAt (by simp)) rfl v
  rw [mfderiv_eq_fderiv] at H
  exact H

/-- Literal conformal chart coefficients determine the differential of the same
original scalar from the chart components of its actual metric gradient. -/
theorem gradient_coordinates (c : OpenPartialHomeomorph M Plane)
    (hc : c∈IsManifold.maximalAtlas P ω M) (g : M → ℝ) (hs : ContMDiff P IR ∞ g)
    (p : Plane) (hp : p∈c.target) (q : ℝ)
    (hm : ∀ u v : Plane,inner ℝ (mfderiv P P c.symm p u) (mfderiv P P c.symm p v)=q*(u.1*v.1+u.2*v.2))
    (v : Plane) :
    let w := mfderiv P P c (c.symm p) (ThinPartSourceSmooth.gradient Γ h e g (c.symm p))
    fderiv ℝ (g ∘ c.symm) p v=q*(w.1*v.1+w.2*v.2) := by
  dsimp only
  rw [chart_derivative Γ h pr e ep sm hg c hc g hs p hp v]
  conv_lhs => rw [← inverse_chart_derivative c hc p hp (ThinPartSourceSmooth.gradient Γ h e g (c.symm p))]
  exact hm _ v

/-- Actual contravariant gradient components are the literal coordinate
partial derivatives divided by the derived positive metric coefficient. -/
theorem gradient_components (c : OpenPartialHomeomorph M Plane)
    (hc : c∈IsManifold.maximalAtlas P ω M) (g : M → ℝ) (hs : ContMDiff P IR ∞ g)
    (p : Plane) (hp : p∈c.target) (q : ℝ)
    (hm : ∀ u v : Plane,inner ℝ (mfderiv P P c.symm p u) (mfderiv P P c.symm p v)=q*(u.1*v.1+u.2*v.2)) :
    mfderiv P P c (c.symm p) (ThinPartSourceSmooth.gradient Γ h e g (c.symm p))=
      (fderiv ℝ (g ∘ c.symm) p (1,0)/q,fderiv ℝ (g ∘ c.symm) p (0,1)/q) := by
  have hq := ne_of_gt (conformal_positive c hc p hp q hm)
  have hx := gradient_coordinates Γ h pr e ep sm hg c hc g hs p hp q hm (1,0)
  have hy := gradient_coordinates Γ h pr e ep sm hg c hc g hs p hp q hm (0,1)
  dsimp only at hx hy
  simp only [mul_one,mul_zero,add_zero,zero_add] at hx hy
  apply Prod.ext
  · rw [hx,mul_div_cancel_left₀ _ hq]
  · rw [hy,mul_div_cancel_left₀ _ hq]

/-- In real dimension two the actual area coefficient cancels the inverse metric
in Dirichlet energy. No positivity or division is needed for this weighted identity. -/
theorem weighted_energy (c : OpenPartialHomeomorph M Plane)
    (hc : c∈IsManifold.maximalAtlas P ω M) (g : M → ℝ) (hs : ContMDiff P IR ∞ g)
    (p : Plane) (hp : p∈c.target) (q : ℝ)
    (hm : ∀ u v : Plane,inner ℝ (mfderiv P P c.symm p u) (mfderiv P P c.symm p v)=q*(u.1*v.1+u.2*v.2)) :
    q*(@norm (TangentSpace P (c.symm p)) _ (ThinPartSourceSmooth.gradient Γ h e g (c.symm p)))^2 =
      (fderiv ℝ (g ∘ c.symm) p (1,0))^2+(fderiv ℝ (g ∘ c.symm) p (0,1))^2 := by
  let G := ThinPartSourceSmooth.gradient Γ h e g (c.symm p)
  let w := mfderiv P P c (c.symm p) G
  have hi : mfderiv P P c.symm p w=G := inverse_chart_derivative c hc p hp G
  have hn : (@norm (TangentSpace P (c.symm p)) _ G)^2=q*(w.1*w.1+w.2*w.2) := by
    rw [← real_inner_self_eq_norm_sq,← hi]
    exact hm w w
  have hx := gradient_coordinates Γ h pr e ep sm hg c hc g hs p hp q hm (1,0)
  have hy := gradient_coordinates Γ h pr e ep sm hg c hc g hs p hp q hm (0,1)
  change _=q*(w.1*1+w.2*0) at hx
  change _=q*(w.1*0+w.2*1) at hy
  change q*(@norm (TangentSpace P (c.symm p)) _ G)^2=_
  rw [hn,hx,hy]
  ring

/-- The derived original Gram-volume integral of actual gradient energy is the
unweighted Euclidean Dirichlet integral of the literal coordinate scalar. -/
theorem chart_energy_integral (c : OpenPartialHomeomorph M Plane)
    (hc : c∈IsManifold.maximalAtlas P ω M) (q : Plane → ℝ)
    (hm : ∀ p∈c.target,∀ u v : Plane,
      inner ℝ (mfderiv P P c.symm p u) (mfderiv P P c.symm p v)=q p*(u.1*v.1+u.2*v.2))
    (g : M → ℝ) (hs : ContMDiff P IR ∞ g) :
    (∫ y in c.source,(@norm (TangentSpace P y) _ (ThinPartSourceSmooth.gradient Γ h e g y))^2 ∂μ)=
      ∫ p in c.target,(fderiv ℝ (g ∘ c.symm) p (1,0))^2+(fderiv ℝ (g ∘ c.symm) p (0,1))^2 := by
  letI := ThinPartSourceMetricRegularity.source_analytic_bundle pr sm hg
    (ThinPartCurvatureIntegral.source_surjective Γ pr e ep)
  letI : IsContMDiffRiemannianBundle P 1 Plane (fun y : M => TangentSpace P y) :=
    IsContMDiffRiemannianBundle.of_le (show (1 : ℕ∞ω) ≤ ω by simp)
  rw [ThinPartSheetBudgets.conformal_chart_integral Γ h pr e ep sm hg c hc q
    (fun p => (@norm (TangentSpace P (c.symm p)) _ (ThinPartSourceSmooth.gradient Γ h e g (c.symm p)))^2)
    (fun p hp => (conformal_positive c hc p hp (q p) (hm p hp)).le) hm _ (ThinPartChamberBudgets.energy_integrable Γ h pr e ep sm hg g hs).aestronglyMeasurable
    (fun _ _ => rfl)]
  apply setIntegral_congr_fun c.open_target.measurableSet
  intro p hp
  exact weighted_energy Γ h pr e ep sm hg c hc g hs p hp (q p) (hm p hp)

/-- The same actual chart sends mass to its q-weighted literal scalar square. -/
theorem chart_mass_integral (c : OpenPartialHomeomorph M Plane)
    (hc : c∈IsManifold.maximalAtlas P ω M) (q : Plane → ℝ)
    (hm : ∀ p∈c.target,∀ u v : Plane,
      inner ℝ (mfderiv P P c.symm p u) (mfderiv P P c.symm p v)=q p*(u.1*v.1+u.2*v.2))
    (g : M → ℝ) (hs : ContMDiff P IR ∞ g) :
    (∫ y in c.source,(g y)^2 ∂μ)=∫ p in c.target,q p*(g (c.symm p))^2 := by
  letI := ThinPartSourceMetricRegularity.source_analytic_bundle pr sm hg
    (ThinPartCurvatureIntegral.source_surjective Γ pr e ep)
  letI : IsContMDiffRiemannianBundle P 1 Plane (fun y : M => TangentSpace P y) :=
    IsContMDiffRiemannianBundle.of_le (show (1 : ℕ∞ω) ≤ ω by simp)
  exact ThinPartSheetBudgets.conformal_chart_integral Γ h pr e ep sm hg c hc q
    (fun p => (g (c.symm p))^2)
    (fun p hp => (conformal_positive c hc p hp (q p) (hm p hp)).le) hm _
    (ThinPartChamberBudgets.mass_integrable Γ h pr e ep sm hg g hs).aestronglyMeasurable (fun _ _ => rfl)

/-- Finite actual trial families have q-weighted scalar mass and unweighted
Euclidean Dirichlet energy in every genuine conformal original chart. -/
theorem chart_family_integrals {ι : Type*} [Fintype ι]
    (c : OpenPartialHomeomorph M Plane) (hc : c∈IsManifold.maximalAtlas P ω M)
    (q : Plane → ℝ)
    (hm : ∀ p∈c.target,∀ u v : Plane,
      inner ℝ (mfderiv P P c.symm p u) (mfderiv P P c.symm p v)=q p*(u.1*v.1+u.2*v.2))
    (g : ι → M → ℝ) (hs : ∀ i,ContMDiff P IR ∞ (g i)) :
    (∫ y in c.source,ThinPartChamberBudgets.massDensity g y ∂μ)=
      ∑ i,∫ p in c.target,q p*(g i (c.symm p))^2 ∧
    (∫ y in c.source,ThinPartChamberBudgets.energyDensity Γ h e g y ∂μ)=
      ∑ i,∫ p in c.target,(fderiv ℝ (g i ∘ c.symm) p (1,0))^2+(fderiv ℝ (g i ∘ c.symm) p (0,1))^2 := by
  classical
  letI := ThinPartSourceMetricRegularity.source_analytic_bundle pr sm hg
    (ThinPartCurvatureIntegral.source_surjective Γ pr e ep)
  letI : IsContMDiffRiemannianBundle P 1 Plane (fun y : M => TangentSpace P y) :=
    IsContMDiffRiemannianBundle.of_le (show (1 : ℕ∞ω) ≤ ω by simp)
  constructor
  · unfold ThinPartChamberBudgets.massDensity
    rw [integral_finsetSum Finset.univ (fun i _ =>
      (ThinPartChamberBudgets.mass_integrable Γ h pr e ep sm hg (g i) (hs i)).integrableOn)]
    exact Finset.sum_congr rfl (fun i _ => chart_mass_integral Γ h pr e ep sm hg c hc q hm (g i) (hs i))
  · unfold ThinPartChamberBudgets.energyDensity
    rw [integral_finsetSum Finset.univ (fun i _ =>
      (ThinPartChamberBudgets.energy_integrable Γ h pr e ep sm hg (g i) (hs i)).integrableOn)]
    exact Finset.sum_congr rfl (fun i _ => chart_energy_integral Γ h pr e ep sm hg c hc q hm (g i) (hs i))

/-- Actual disjoint sheet charts give the sum of their unweighted coordinate
Dirichlet integrals, even when their metric coefficients differ. -/
theorem sheet_energy_integral {ι : Type*} [Fintype ι]
    (C : ι → OpenPartialHomeomorph M Plane) (T : Set Plane)
    (ht : ∀ i,(C i).target=T) (pi : M → Plane)
    (hp : ∀ i y,y∈(C i).source → pi y=C i y)
    (hcov : ∀ y,pi y∈T → ∃ i,y∈(C i).source)
    (hC : ∀ i,C i∈IsManifold.maximalAtlas P ω M)
    (hd : Pairwise (fun i j => Disjoint (C i).source (C j).source))
    (q : ι → Plane → ℝ)
    (hm : ∀ i p,p∈T → ∀ u v : Plane,
      inner ℝ (mfderiv P P (C i).symm p u) (mfderiv P P (C i).symm p v)=q i p*(u.1*v.1+u.2*v.2))
    (g : M → ℝ) (hs : ContMDiff P IR ∞ g) :
    (∫ y in pi ⁻¹' T,(@norm (TangentSpace P y) _ (ThinPartSourceSmooth.gradient Γ h e g y))^2 ∂μ)=
      ∑ i,∫ p in T,(fderiv ℝ (g ∘ (C i).symm) p (1,0))^2+(fderiv ℝ (g ∘ (C i).symm) p (0,1))^2 := by
  classical
  letI := ThinPartSourceMetricRegularity.source_analytic_bundle pr sm hg
    (ThinPartCurvatureIntegral.source_surjective Γ pr e ep)
  letI : IsContMDiffRiemannianBundle P 1 Plane (fun y : M => TangentSpace P y) :=
    IsContMDiffRiemannianBundle.of_le (show (1 : ℕ∞ω) ≤ ω by simp)
  rw [ThinPartSheetBudgets.sheet_sources C T ht pi hp hcov]
  have H := integral_iUnion_ae (fun i => (C i).open_source.measurableSet.nullMeasurableSet)
    (fun i j hij => (hd hij).aedisjoint)
    (ThinPartChamberBudgets.energy_integrable Γ h pr e ep sm hg g hs).integrableOn
  rw [H,tsum_fintype]
  apply Finset.sum_congr rfl
  intro i _
  have hi := chart_energy_integral Γ h pr e ep sm hg (C i) (hC i) (q i)
    (fun p hp => hm i p (by rwa [ht i] at hp)) g hs
  rwa [ht i] at hi

end Bolza.ThinPartConformalEnergy
