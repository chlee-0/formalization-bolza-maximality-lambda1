/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartHolomorphicSource

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartChamberBudgets
open Topology Set Filter MeasureTheory Bundle
open scoped ContDiff Manifold Bundle UpperHalfPlane ENNReal InnerProductSpace
open ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts
local notation "P" => 𝓘(ℝ,Plane)
local notation "IR" => 𝓘(ℝ,ℝ)

/-- A genuine finite family of measure-preserving chamber images gives the exact
integral factor. Coverage is only a.e.;all null boundary overlaps are allowed. -/
theorem integral_chambers {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    (μ : Measure X) (T : Set X) (F : ι → X ≃ᵐ X)
    (hm : ∀ i,MeasurePreserving (F i) μ μ) (hT : MeasurableSet T)
    (hd : Pairwise (fun i j => AEDisjoint μ (F i '' T) (F j '' T)))
    (hc : ∀ᵐ x ∂μ,x∈⋃ i,F i '' T) (f : X → ℝ) (hi : Integrable f μ)
    (hf : ∀ i,∀ x∈T,f (F i x)=f x) :
    (∫ x,f x ∂μ)=(Fintype.card ι : ℝ)*(∫ x in T,f x ∂μ) := by
  classical
  have hsets (i : ι) : MeasurableSet (F i '' T) := (F i).measurableEmbedding.measurableSet_image.mpr hT
  have he := integral_iUnion_ae (fun i => (hsets i).nullMeasurableSet) hd
    (hi.integrableOn : IntegrableOn f (⋃ i,F i '' T) μ)
  rw [← integral_eq_setIntegral hc f] at he
  rw [he,tsum_fintype]
  have hpiece (i : ι) : (∫ x in F i '' T,f x ∂μ)=∫ x in T,f x ∂μ := by
    rw [(hm i).setIntegral_image_emb (F i).measurableEmbedding]
    apply setIntegral_congr_fun hT
    exact hf i
  simp_rw [hpiece]
  simp

/-- In particular, the factor48 comes from48 actual a.e.-disjoint chamber images,
not from a single isometry or an assumed integral identity. -/
theorem integral_48 {X : Type*} [MeasurableSpace X] (μ : Measure X) (T : Set X)
    (F : Fin 48 → X ≃ᵐ X) (hm : ∀ i,MeasurePreserving (F i) μ μ)
    (hT : MeasurableSet T)
    (hd : Pairwise (fun i j => AEDisjoint μ (F i '' T) (F j '' T)))
    (hc : ∀ᵐ x ∂μ,x∈⋃ i,F i '' T) (f : X → ℝ) (hi : Integrable f μ)
    (hf : ∀ i,∀ x∈T,f (F i x)=f x) :
    (∫ x,f x ∂μ)=48*(∫ x in T,f x ∂μ) := by
  simpa using integral_chambers μ T F hm hT hd hc f hi hf

/-- The same nonzero factor cancels in both Rayleigh and shifted-residual ratios;
this changes no metric and does not establish a covering degree or a tiling. -/
theorem common_factor (c m k n sigma : ℝ) (hc : c≠0) :
    (c*k)/(c*m)=k/m ∧
    (c*n)/(c*m)-((c*k)/(c*m)-sigma)^2=n/m-(k/m-sigma)^2 := by
  simp [mul_div_mul_left _ _ hc]

section Original
variable {M : Type*} [PseudoEMetricSpace M] [ChartedSpace Plane M] [IsManifold P ω M]
    [MeasurableSpace M] [BorelSpace M] [RiemannianBundle (fun y : M => TangentSpace P y)] [CompactSpace M]
variable (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (pr : ℍ → M) (e : Ambient Γ ≃ₜ M)
    (ep : ∀ z,e (ambientProjection Γ z)=pr z) (sm : IsLocalDiffeomorph 𝓘(ℝ,ℂ) P ω pr)
    (hg : ∀ (z : ℍ) (u v : TangentSpace 𝓘(ℝ,ℂ) z),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) P pr z u) (mfderiv 𝓘(ℝ,ℂ) P pr z v)=
        upperMetric z (ThinPartFermiCovering.realTangent z u) (ThinPartFermiCovering.realTangent z v))
include h ep sm hg in
/-- Constant scalar multiplication of the genuine original smooth gradient,
derived from its pairing with every actual tangent vector. -/
theorem gradient_smul (g : M → ℝ) (hs : ContMDiff P IR ∞ g) (a : ℝ) :
    ThinPartSourceSmooth.gradient Γ h e (fun y => a*g y)=
      fun y => a • ThinPartSourceSmooth.gradient Γ h e g y := by
  symm
  apply ThinPartSourceSmooth.gradient_unique Γ h pr e ep sm hg (fun y => a*g y)
    (contMDiff_const.mul hs)
  intro y v
  rw [real_inner_smul_left,ThinPartSourceSmooth.gradient_pair Γ h pr e ep sm hg g hs]
  change a*(mvfderiv P g y v)=mvfderiv P (fun y => a*g y) y v
  have hc := mvfderiv_mul (I := P) (f := fun _ : M => a) mdifferentiableAt_const
    (hs.mdifferentiable (by simp) y)
  have heq : (fun _ : M => a)*g=(fun y => a*g y) := by funext z; rfl
  rw [heq] at hc
  simpa [mvfderiv_const] using
    congrArg (fun L : TangentSpace P y →L[ℝ] ℝ => L v) hc.symm

variable [IsContMDiffRiemannianBundle P 1 Plane (fun y : M => TangentSpace P y)]
include h ep sm hg in
/-- The literal connection-trace Laplacian is linear under a constant real scalar. -/
theorem laplacian_smul (g : M → ℝ) (hs : ContMDiff P IR ∞ g) (a : ℝ) (y : M) :
    ThinPartSourceSmooth.laplacian Γ h e (fun y => a*g y) y=
      a*ThinPartSourceSmooth.laplacian Γ h e g y := by
  rw [ThinPartSourceSmooth.laplacian,gradient_smul Γ h pr e ep sm hg g hs]
  let X : (y : M) → TangentSpace P y := fun y => ThinPartSourceSmooth.gradient Γ h e g y
  have hc := (ThinPartConnectionTransport.connection M).isCovariantDerivativeOnUniv.smul_const a
    (σ := X) ((ThinPartSourceSmooth.gradientTest Γ h pr e ep sm g hs).regular.mdifferentiable (by simp) y)
  change -(LinearMap.trace ℝ (TangentSpace P y))
      ((ThinPartConnectionTransport.connection M (a • X) y).toLinearMap)=
    a*(-(LinearMap.trace ℝ (TangentSpace P y))
      ((ThinPartConnectionTransport.connection M X y).toLinearMap))
  rw [hc]
  simp only [ContinuousLinearMap.toLinearMap_smul,map_smul,smul_eq_mul,mul_neg]

variable {ι : Type*} [Fintype ι]

/-- Literal aggregate scalar square density. -/
def massDensity (g : ι → M → ℝ) (y : M) : ℝ := ∑ i,(g i y)^2

/-- Literal aggregate original metric gradient square density. -/
def energyDensity (g : ι → M → ℝ) (y : M) : ℝ :=
  ∑ i,@norm (TangentSpace P y) _ (ThinPartSourceSmooth.gradient Γ h e (g i) y)^2

/-- Literal aggregate original connection-trace shifted-residual square density. -/
def residualDensity (g : ι → M → ℝ) (sigma : ℝ) (y : M) : ℝ :=
  ∑ i,(ThinPartSourceSmooth.laplacian Γ h e (g i) y-sigma*g i y)^2

variable (F : Diffeomorph P P M M ω)
    (hF : ∀ (y : M) (u v : TangentSpace P y),
      inner ℝ (mfderiv P P F y u) (mfderiv P P F y v)=inner ℝ u v)
    (g : ι → M → ℝ) (hs : ∀ i,ContMDiff P IR ∞ (g i))
    (perm : Equiv.Perm ι) (a : ι → ℝ) (ha : ∀ i,(a i)^2=1)
    (he : ∀ i y,g i (F y)=a i*g (perm i) y)

include he ha in
/-- Actual signed-permutation equivariance gives pointwise aggregate mass invariance. -/
theorem mass_invariant (y : M) : massDensity g (F y)=massDensity g y := by
  unfold massDensity
  calc
    _ = ∑ i,(g (perm i) y)^2 := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [he,mul_pow,ha,one_mul]
    _ = _ := Equiv.sum_comp perm (fun i => (g i y)^2)

include h ep sm hg hF hs he ha in
/-- Actual metric gradient transport and actual component laws give aggregate
energy invariance, including orientation-reversing source symmetries. -/
theorem energy_invariant (y : M) : energyDensity Γ h e g (F y)=energyDensity Γ h e g y := by
  unfold energyDensity
  calc
    _ = ∑ i,@norm (TangentSpace P y) _ (ThinPartSourceSmooth.gradient Γ h e (g (perm i)) y)^2 := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [← ThinPartSourceSymmetry.gradient_norm_sq Γ h pr e ep sm hg F hF (g i) (hs i) y]
      have hf : g i ∘ F=fun y => a i*g (perm i) y := funext (he i)
      rw [hf,gradient_smul Γ h pr e ep sm hg (g (perm i)) (hs (perm i)),norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,ha,one_mul]
    _ = _ := Equiv.sum_comp perm (fun i => @norm (TangentSpace P y) _ (ThinPartSourceSmooth.gradient Γ h e (g i) y)^2)

include h ep sm hg hF hs he ha in
/-- Naturality and constant linearity of the actual connection-trace Laplacian
give pointwise aggregate shifted-residual invariance. -/
theorem residual_invariant (sigma : ℝ) (y : M) :
    residualDensity Γ h e g sigma (F y)=residualDensity Γ h e g sigma y := by
  unfold residualDensity
  calc
    _ = ∑ i,(ThinPartSourceSmooth.laplacian Γ h e (g (perm i)) y-sigma*g (perm i) y)^2 := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [← ThinPartSourceSymmetry.laplacian_comp Γ h pr e ep sm hg F hF (g i) (hs i) y,he]
      have hf : g i ∘ F=fun y => a i*g (perm i) y := funext (he i)
      rw [hf,laplacian_smul Γ h pr e ep sm hg (g (perm i)) (hs (perm i))]
      calc
        _ = (a i)^2*(ThinPartSourceSmooth.laplacian Γ h e (g (perm i)) y-sigma*g (perm i) y)^2 := by ring
        _ = _ := by rw [ha,one_mul]
    _ = _ := Equiv.sum_comp perm (fun i => (ThinPartSourceSmooth.laplacian Γ h e (g i) y-sigma*g i y)^2)

local notation "μ" => ThinPartSourceVolume.metricVolume Γ h e
include h ep sm hg in
/-- Smooth original scalar squares are integrable via their actual L2 class. -/
theorem mass_integrable (g : M → ℝ) (hs : ContMDiff P IR ∞ g) :
    Integrable (fun y => (g y)^2) μ := by
  exact MemLp.integrable_sq (MemLp.ae_eq (ThinPartSourceSmooth.value_ae Γ h pr e ep sm hg g hs)
    (Lp.memLp (ThinPartSourceSmooth.value Γ h pr e ep sm hg g hs)))

include h ep sm hg in
/-- Actual gradient square integrability is inherited from the proved full-H1
smooth gradient, not assumed for chamber quadrature. -/
theorem energy_integrable (g : M → ℝ) (hs : ContMDiff P IR ∞ g) :
    Integrable (fun y => @norm (TangentSpace P y) _ (ThinPartSourceSmooth.gradient Γ h e g y)^2) μ := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) :=
    ThinPartAmbientMetric.bundle Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
  exact (ThinPartSourceTests.pushforward_energy Γ h pr e ep sm hg
    (ThinPartAmbientSmoothScalar.smoothGradient Γ h (g ∘ e))
    (ThinPartAmbientSmoothScalar.smoothGradient_energy Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
      (g ∘ e) (ThinPartSourceSmooth.pull_smooth Γ h pr e ep sm g hs)
      (ThinPartSourceSmooth.pull_compact Γ h e g))).1

include h ep sm hg in
/-- The actual operator-domain residual supplies integrability of its literal
connection-trace square before any chamber decomposition. -/
theorem residual_integrable (g : M → ℝ) (hs : ContMDiff P IR ∞ g) (sigma : ℝ) :
    Integrable (fun y => (ThinPartSourceSmooth.laplacian Γ h e g y-sigma*g y)^2) μ := by
  let A := ThinPartAmbientL2.canonicalCover Γ h
  let T := ThinPartSourceOperator.laplace Γ h pr e ep sm hg A
  let x := ThinPartSourceSmooth.element Γ h pr e ep sm hg A g hs
  let r : Lp ℝ 2 μ := T x-sigma • (x : Lp ℝ 2 μ)
  have hr : ∀ᵐ y ∂μ,r y=ThinPartSourceSmooth.laplacian Γ h e g y-sigma*g y := by
    filter_upwards [Lp.coeFn_sub (T x) (sigma • (x : Lp ℝ 2 μ)),Lp.coeFn_smul sigma (x : Lp ℝ 2 μ),
      ThinPartSourceSmooth.laplace_ae Γ h pr e ep sm hg A g hs,
      ThinPartSourceSmooth.value_ae Γ h pr e ep sm hg g hs] with y hsub hmul hl hv
    change r y = _
    change (T x-sigma • (x : Lp ℝ 2 μ)) y = _
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at hsub hmul
    rw [hsub,hmul,hl]
    change ThinPartSourceSmooth.laplacian Γ h e g y-sigma*ThinPartSourceSmooth.value Γ h pr e ep sm hg g hs y=_
    rw [hv]
  exact MemLp.integrable_sq (MemLp.ae_eq hr (Lp.memLp r))

include h ep sm hg in
/-- Each literal finite aggregate is integrable and its integral is exactly the
already defined physical mass, energy or residual budget. -/
theorem density_integrals (g : ι → M → ℝ) (hs : ∀ i,ContMDiff P IR ∞ (g i)) (sigma : ℝ) :
    (Integrable (massDensity g) μ ∧ (∫ y,massDensity g y ∂μ)=ThinPartSourceSmooth.trialMass Γ h e Finset.univ g) ∧
    (Integrable (energyDensity Γ h e g) μ ∧ (∫ y,energyDensity Γ h e g y ∂μ)=ThinPartSourceSmooth.trialEnergy Γ h e Finset.univ g) ∧
    (Integrable (residualDensity Γ h e g sigma) μ ∧ (∫ y,residualDensity Γ h e g sigma y ∂μ)=ThinPartSourceSmooth.trialResidual Γ h e Finset.univ g sigma) := by
  classical
  have hm (i : ι) := mass_integrable Γ h pr e ep sm hg (g i) (hs i)
  have hk (i : ι) := energy_integrable Γ h pr e ep sm hg (g i) (hs i)
  have hn (i : ι) := residual_integrable Γ h pr e ep sm hg (g i) (hs i) sigma
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · exact integrable_finsetSum _ (fun i _ => hm i)
  · simpa [massDensity,ThinPartSourceSmooth.trialMass] using integral_finsetSum Finset.univ (fun i _ => hm i)
  · exact integrable_finsetSum _ (fun i _ => hk i)
  · simpa [energyDensity,ThinPartSourceSmooth.trialEnergy] using integral_finsetSum Finset.univ (fun i _ => hk i)
  · exact integrable_finsetSum _ (fun i _ => hn i)
  · simpa [residualDensity,ThinPartSourceSmooth.trialResidual] using integral_finsetSum Finset.univ (fun i _ => hn i)

include h ep sm hg in
/-- Actual analytic metric symmetries derive the measure-preserving input to the
finite chamber formula. No separate volume or integral law is assumed. -/
theorem source_chamber_factor {κ : Type*} [Fintype κ] (T : Set M)
    (D : κ → Diffeomorph P P M M ω)
    (hD : ∀ i y (u v : TangentSpace P y),inner ℝ (mfderiv P P (D i) y u) (mfderiv P P (D i) y v)=inner ℝ u v)
    (hT : MeasurableSet T) (hd : Pairwise (fun i j => AEDisjoint μ (D i '' T) (D j '' T)))
    (hc : ∀ᵐ y ∂μ,y∈⋃ i,D i '' T) (f : M → ℝ) (hi : Integrable f μ)
    (hf : ∀ i,∀ y∈T,f (D i y)=f y) :
    (∫ y,f y ∂μ)=(Fintype.card κ : ℝ)*(∫ y in T,f y ∂μ) := by
  exact integral_chambers μ T (fun i => (D i).toHomeomorph.toMeasurableEquiv)
    (fun i => ThinPartSourceSymmetry.measurePreserving Γ h pr e ep sm hg (D i) (hD i)) hT hd hc f hi hf

include h ep sm hg in
/-- All three physical budgets acquire the same derived chamber factor from an
actual a.e. tiling and actual signed-permutation trial laws. The physical Bolza
tiling and action are not supplied by this theorem. -/
theorem source_chamber_budgets {κ : Type*} [Fintype κ] (T : Set M)
    (D : κ → Diffeomorph P P M M ω)
    (hD : ∀ i y (u v : TangentSpace P y),inner ℝ (mfderiv P P (D i) y u) (mfderiv P P (D i) y v)=inner ℝ u v)
    (hT : MeasurableSet T) (hd : Pairwise (fun i j => AEDisjoint μ (D i '' T) (D j '' T)))
    (hc : ∀ᵐ y ∂μ,y∈⋃ i,D i '' T) (g : ι → M → ℝ) (hs : ∀ i,ContMDiff P IR ∞ (g i))
    (perm : κ → Equiv.Perm ι) (a : κ → ι → ℝ) (ha : ∀ i j,(a i j)^2=1)
    (he : ∀ i j y,g j (D i y)=a i j*g (perm i j) y) (sigma : ℝ) :
    ThinPartSourceSmooth.trialMass Γ h e Finset.univ g=(Fintype.card κ : ℝ)*(∫ y in T,massDensity g y ∂μ) ∧
    ThinPartSourceSmooth.trialEnergy Γ h e Finset.univ g=(Fintype.card κ : ℝ)*(∫ y in T,energyDensity Γ h e g y ∂μ) ∧
    ThinPartSourceSmooth.trialResidual Γ h e Finset.univ g sigma=(Fintype.card κ : ℝ)*(∫ y in T,residualDensity Γ h e g sigma y ∂μ) := by
  have hi := density_integrals Γ h pr e ep sm hg g hs sigma
  refine ⟨?_,?_,?_⟩
  · rw [← hi.1.2]
    exact source_chamber_factor Γ h pr e ep sm hg T D hD hT hd hc _ hi.1.1
      (fun i y _ => mass_invariant (D i) g (perm i) (a i) (ha i) (he i) y)
  · rw [← hi.2.1.2]
    exact source_chamber_factor Γ h pr e ep sm hg T D hD hT hd hc _ hi.2.1.1
      (fun i y _ => energy_invariant Γ h pr e ep sm hg (D i) (hD i) g hs (perm i) (a i) (ha i) (he i) y)
  · rw [← hi.2.2.2]
    exact source_chamber_factor Γ h pr e ep sm hg T D hD hT hd hc _ hi.2.2.1
      (fun i y _ => residual_invariant Γ h pr e ep sm hg (D i) (hD i) g hs (perm i) (a i) (ha i) (he i) sigma y)

end Original

/-- A genuine nonzero chamber example: the two half-lines cover every real
point with a null intersection; the positive half contains an interval of mass1. -/
theorem halfline_model :
    (∀ x : ℝ,x∈Ici 0 ∪ Iic 0) ∧
    AEDisjoint volume (Ici (0 : ℝ)) (Iic 0) ∧
    (∫ x in Icc (0 : ℝ) 1,(1 : ℝ) ∂volume)=1 := by
  refine ⟨fun x => ?_,?_,?_⟩
  · by_cases hx : 0≤x
    · exact Or.inl hx
    · exact Or.inr (le_of_not_ge hx)
  · simp [AEDisjoint,Ici_inter_Iic]
  · simp
end Bolza.ThinPartChamberBudgets
