/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartConformalEnergy

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartConformalLaplacian
open Set Topology Filter Bundle MeasureTheory
open scoped ContDiff Manifold Bundle UpperHalfPlane InnerProductSpace
open ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts
local notation "P" => 𝓘(ℝ,Plane)
local notation "IR" => 𝓘(ℝ,ℝ)
variable {M : Type*} [PseudoEMetricSpace M] [ChartedSpace Plane M] [IsManifold P ω M]

/-- The actual chart differential is invertible on the genuine chart source. -/
theorem chart_invertible (c : OpenPartialHomeomorph M Plane)
    (hc : c∈IsManifold.maximalAtlas P ω M) (y : M) (hy : y∈c.source) :
    (mfderiv P P c y).IsInvertible := by
  have hd : c.MDifferentiable P P := ⟨fun z hz =>
    ((contMDiffAt_of_mem_maximalAtlas hc hz).mdifferentiableAt (by simp)).mdifferentiableWithinAt,
    fun z hz => ((contMDiffAt_symm_of_mem_maximalAtlas hc hz).mdifferentiableAt (by simp)).mdifferentiableWithinAt⟩
  exact ⟨hd.mfderiv hy,rfl⟩

/-- Scalar manifold derivatives depend only on the genuine local function germ. -/
theorem scalar_germ_derivative (f g : M → ℝ) (y : M) (he : f =ᶠ[𝓝 y] g) :
    mvfderiv P f y=mvfderiv P g y := by
  have H := he.mfderiv_eq (I := P) (I' := IR)
  apply ContinuousLinearMap.ext
  intro v
  have Hv := congrArg (fun L => L v) H
  simpa [mvfderiv,tangentSpaceCast,NormedSpace.fromTangentSpace,tangentSpaceCastModel] using Hv

/-- A local coordinate frame, defined by actual tangent pullback rather than a
supplied frame or a globally chosen trivialization. -/
def frame (c : OpenPartialHomeomorph M Plane) (v : Plane) (y : M) : TangentSpace P y :=
  VectorField.mpullback P P c (fun _ : Plane => v) y

theorem frame_forward (c : OpenPartialHomeomorph M Plane)
    (hc : c∈IsManifold.maximalAtlas P ω M) (y : M) (hy : y∈c.source) (v : Plane) :
    mfderiv P P c y (frame c v y)=v :=
  (chart_invertible c hc y hy).self_apply_inverse v

theorem frame_inverse (c : OpenPartialHomeomorph M Plane)
    (hc : c∈IsManifold.maximalAtlas P ω M) (p : Plane) (hp : p∈c.target) (v : Plane) :
    frame c v (c.symm p)=mfderiv P P c.symm p v := by
  have hd : c.MDifferentiable P P := ⟨fun z hz =>
    ((contMDiffAt_of_mem_maximalAtlas hc hz).mdifferentiableAt (by simp)).mdifferentiableWithinAt,
    fun z hz => ((contMDiffAt_symm_of_mem_maximalAtlas hc hz).mdifferentiableAt (by simp)).mdifferentiableWithinAt⟩
  apply (chart_invertible c hc _ (c.map_target hp)).injective
  rw [frame_forward c hc _ (c.map_target hp)]
  exact (congrArg (fun L => L v) (hd.comp_symm_deriv hp)).symm

theorem frame_regular (c : OpenPartialHomeomorph M Plane)
    (hc : c∈IsManifold.maximalAtlas P ω M) (y : M) (hy : y∈c.source) (v : Plane) :
    MDifferentiableAt P (P).tangent (fun z => (⟨z,frame c v z⟩ : TangentBundle P M)) y := by
  exact ((ThinPartFermiCurvature.constant_regular v).mdifferentiable (by simp) (c y)).mpullback_vectorField
    (contMDiffAt_of_mem_maximalAtlas hc hy) (chart_invertible c hc y hy) (by simp)

/-- Genuine coordinate frame fields commute at every point in the chart source. -/
theorem frame_bracket (c : OpenPartialHomeomorph M Plane)
    (hc : c∈IsManifold.maximalAtlas P ω M) (y : M) (hy : y∈c.source) (u v : Plane) :
    VectorField.mlieBracket P (frame c u) (frame c v) y=0 := by
  have H := VectorField.mpullback_mlieBracket
    ((ThinPartFermiCurvature.constant_regular u).mdifferentiable (by simp) (c y))
    ((ThinPartFermiCurvature.constant_regular v).mdifferentiable (by simp) (c y))
    (contMDiffAt_of_mem_maximalAtlas hc hy) (by simp)
  rw [ThinPartFermiCurvature.constant_bracket] at H
  change VectorField.mlieBracket P (VectorField.mpullback P P c (fun _ : Plane => u))
    (VectorField.mpullback P P c (fun _ : Plane => v)) y=0
  simpa only [VectorField.mpullback_apply,Pi.zero_apply,map_zero] using H.symm

/-- Actual local coordinate fields span every original tangent. -/
theorem frame_span (c : OpenPartialHomeomorph M Plane)
    (hc : c∈IsManifold.maximalAtlas P ω M) (y : M) (hy : y∈c.source) (v : TangentSpace P y) :
    v=(mfderiv P P c y v).1 • frame c (1,0) y+(mfderiv P P c y v).2 • frame c (0,1) y := by
  apply (chart_invertible c hc y hy).injective
  rw [map_add,map_smul,map_smul,frame_forward c hc y hy,frame_forward c hc y hy]
  change (mfderiv P P c y v : Plane)=(mfderiv P P c y v).1 • ((1,0) : Plane)+
    (mfderiv P P c y v).2 • ((0,1) : Plane)
  apply Prod.ext <;> simp

variable [RiemannianBundle (fun y : M => TangentSpace P y)]

/-- Actual inverse-chart conformality gives the original frame pairings locally. -/
theorem frame_pairing (c : OpenPartialHomeomorph M Plane)
    (hc : c∈IsManifold.maximalAtlas P ω M) (q : Plane → ℝ)
    (hm : ∀ p∈c.target,∀ u v : Plane,
      inner ℝ (mfderiv P P c.symm p u) (mfderiv P P c.symm p v)=q p*(u.1*v.1+u.2*v.2))
    (y : M) (hy : y∈c.source) (u v : Plane) :
    inner ℝ (frame c u y) (frame c v y)=q (c y)*(u.1*v.1+u.2*v.2) := by
  have H := hm (c y) (c.map_source hy) u v
  have hu := frame_inverse c hc (c y) (c.map_source hy) u
  have hv := frame_inverse c hc (c y) (c.map_source hy) v
  rw [c.left_inv hy] at hu hv
  rw [hu,hv]
  rw [c.left_inv hy] at H
  exact H

/-- The genuine conformal frame computes the trace of every actual tangent
endomorphism through its original metric pairings. -/
theorem frame_trace (c : OpenPartialHomeomorph M Plane)
    (hc : c∈IsManifold.maximalAtlas P ω M) (q : Plane → ℝ)
    (hm : ∀ p∈c.target,∀ u v : Plane,
      inner ℝ (mfderiv P P c.symm p u) (mfderiv P P c.symm p v)=q p*(u.1*v.1+u.2*v.2))
    (y : M) (hy : y∈c.source) (L : TangentSpace P y →ₗ[ℝ] TangentSpace P y) :
    q (c y)*LinearMap.trace ℝ (TangentSpace P y) L=
      inner ℝ (L (frame c (1,0) y)) (frame c (1,0) y)+
      inner ℝ (L (frame c (0,1) y)) (frame c (0,1) y) := by
  let D := (mfderiv P P c y).toLinearMap
  have ht : LinearMap.trace ℝ (TangentSpace P y) L=
      (D (L (frame c (1,0) y))).1+(D (L (frame c (0,1) y))).2 := by
    have he : L=((LinearMap.fst ℝ ℝ ℝ).comp (D.comp L)).smulRight (frame c (1,0) y)+
        ((LinearMap.snd ℝ ℝ ℝ).comp (D.comp L)).smulRight (frame c (0,1) y) := by
      apply LinearMap.ext
      intro v
      exact frame_span c hc y hy (L v)
    nth_rw 1 [he]
    rw [map_add,LinearMap.trace_smulRight,LinearMap.trace_smulRight]
    rfl
  have he (v : TangentSpace P y) (u : Plane) :
      inner ℝ v (frame c u y)=q (c y)*((D v).1*u.1+(D v).2*u.2) := by
    conv_lhs => rw [frame_span c hc y hy v]
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,
      frame_pairing c hc q hm y hy,frame_pairing c hc q hm y hy]
    change (mfderiv P P c y v).1*(q (c y)*(1*u.1+0*u.2))+
      (mfderiv P P c y v).2*(q (c y)*(0*u.1+1*u.2))=
      q (c y)*((mfderiv P P c y v).1*u.1+(mfderiv P P c y v).2*u.2)
    ring
  rw [ht,he,he]
  simp
  ring

variable [IsContMDiffRiemannianBundle P 1 Plane (fun y : M => TangentSpace P y)]

/-- In dimension two the two actual Levi-Civita coordinate-frame terms cancel.
The proof uses local metric germs and commuting genuine chart fields; it assumes
no Christoffel coefficients or connection correctness law. -/
theorem frame_connection_cancel (c : OpenPartialHomeomorph M Plane)
    (hc : c∈IsManifold.maximalAtlas P ω M) (q : Plane → ℝ)
    (hm : ∀ p∈c.target,∀ u v : Plane,
      inner ℝ (mfderiv P P c.symm p u) (mfderiv P P c.symm p v)=q p*(u.1*v.1+u.2*v.2))
    (y : M) (hy : y∈c.source) :
    ThinPartConnectionTransport.connection M (frame c (1,0)) y (frame c (1,0) y)+
      ThinPartConnectionTransport.connection M (frame c (0,1)) y (frame c (0,1) y)=0 := by
  let E₁ := frame c ((1,0) : Plane)
  let E₂ := frame c ((0,1) : Plane)
  have hdiag : (fun z => inner ℝ (E₁ z) (E₁ z)) =ᶠ[𝓝 y] (fun z => inner ℝ (E₂ z) (E₂ z)) := by
    filter_upwards [c.open_source.mem_nhds hy] with z hz
    dsimp only [E₁,E₂]
    rw [frame_pairing c hc q hm z hz,frame_pairing c hc q hm z hz]
    norm_num
  have hcross : (fun z => inner ℝ (E₁ z) (E₂ z)) =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) := by
    filter_upwards [c.open_source.mem_nhds hy] with z hz
    dsimp only [E₁,E₂]
    rw [frame_pairing c hc q hm z hz]
    norm_num
  have hcross' : (fun z => inner ℝ (E₂ z) (E₁ z)) =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) := by
    simpa only [real_inner_comm] using hcross
  have dd := scalar_germ_derivative _ _ y hdiag
  have d12 : mvfderiv P (fun z => inner ℝ (E₁ z) (E₂ z)) y=0 := by
    rw [scalar_germ_derivative _ _ y hcross,mvfderiv_const]
  have d21 : mvfderiv P (fun z => inner ℝ (E₂ z) (E₁ z)) y=0 := by
    rw [scalar_germ_derivative _ _ y hcross',mvfderiv_const]
  have hk (u v : Plane) := (ThinPartConnectionTransport.connection_leviCivita M).apply_eq P
    (frame_regular c hc y hy u) (frame_regular c hc y hy u) (frame_regular c hc y hy v)
  have h11 := hk (1,0) (1,0)
  have h12 := hk (1,0) (0,1)
  have h21 := hk (0,1) (1,0)
  have h22 := hk (0,1) (0,1)
  simp only [frame_bracket c hc y hy,inner_zero_right,sub_zero,add_zero] at h11 h12 h21 h22
  let V := ThinPartConnectionTransport.connection M E₁ y (E₁ y)+
    ThinPartConnectionTransport.connection M E₂ y (E₂ y)
  have hZero (u : TangentSpace P y) : (0 : TangentSpace P y →L[ℝ] ℝ) u = 0 := rfl
  have h1 : inner ℝ V (E₁ y)=0 := by
    change inner ℝ (_+_) (frame c (1,0) y)=0
    rw [inner_add_left,h11,h21]
    rw [dd,d12,d21]
    simp only [hZero, zero_add, add_zero]
    ring
  have h2 : inner ℝ V (E₂ y)=0 := by
    change inner ℝ (_+_) (frame c (0,1) y)=0
    rw [inner_add_left,h12,h22]
    rw [dd,d12,d21]
    simp only [hZero, zero_add, add_zero]
    ring
  change V=0
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  nth_rw 2 [frame_span c hc y hy V]
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
  change _*inner ℝ V (E₁ y)+_*inner ℝ V (E₂ y)=0
  rw [h1,h2]
  simp

/-- Directional differentiation along the genuine coordinate frame is literal
Euclidean differentiation after composition with the actual inverse chart. -/
theorem frame_directional (c : OpenPartialHomeomorph M Plane)
    (hc : c∈IsManifold.maximalAtlas P ω M) (F : M → ℝ) (p : Plane) (hp : p∈c.target)
    (hF : MDifferentiableAt P IR F (c.symm p)) (v : Plane) :
    mvfderiv P F (c.symm p) (frame c v (c.symm p))=fderiv ℝ (F ∘ c.symm) p v := by
  rw [frame_inverse c hc p hp]
  have H := mvfderiv_comp_apply p hF
    ((contMDiffAt_symm_of_mem_maximalAtlas hc hp).mdifferentiableAt (by simp)) v
  rw [mvfderiv_eq_fderiv] at H
  exact H.symm

/-- The entire actual connection trace in a conformal chart, derived from
metric compatibility and the dimension-two coordinate-frame cancellation. -/
theorem divergence_coordinates (c : OpenPartialHomeomorph M Plane)
    (hc : c∈IsManifold.maximalAtlas P ω M) (q : Plane → ℝ)
    (hm : ∀ p∈c.target,∀ u v : Plane,
      inner ℝ (mfderiv P P c.symm p u) (mfderiv P P c.symm p v)=q p*(u.1*v.1+u.2*v.2))
    (X : (y : M) → TangentSpace P y) (p : Plane) (hp : p∈c.target)
    (hX : MDifferentiableAt P (P).tangent (fun y => (⟨y,X y⟩ : TangentBundle P M)) (c.symm p)) :
    q p*ThinPartMetricDivergence.divergence X (c.symm p)=
      fderiv ℝ ((fun y => inner ℝ (X y) (frame c (1,0) y)) ∘ c.symm) p (1,0)+
      fderiv ℝ ((fun y => inner ℝ (X y) (frame c (0,1) y)) ∘ c.symm) p (0,1) := by
  have h1 := frame_regular c hc (c.symm p) (c.map_target hp) (1,0)
  have h2 := frame_regular c hc (c.symm p) (c.map_target hp) (0,1)
  have ht := frame_trace c hc q hm (c.symm p) (c.map_target hp)
    (ThinPartConnectionTransport.connection M X (c.symm p)).toLinearMap
  rw [c.right_inv hp] at ht
  have H1 := (ThinPartConnectionTransport.connection_leviCivita M).isMetricCompatible.mvfderiv_inner_eq
    (frame c (1,0)) hX h1
  have H2 := (ThinPartConnectionTransport.connection_leviCivita M).isMetricCompatible.mvfderiv_inner_eq
    (frame c (0,1)) hX h2
  have H0 := congrArg (fun v => inner ℝ (X (c.symm p)) v)
    (frame_connection_cancel c hc q hm (c.symm p) (c.map_target hp))
  simp only [inner_add_right,inner_zero_right] at H0
  rw [frame_directional c hc _ p hp (hX.inner_bundle h1)] at H1
  rw [frame_directional c hc _ p hp (hX.inner_bundle h2)] at H2
  change q p*ThinPartMetricDivergence.divergence X (c.symm p)=
    inner ℝ (ThinPartConnectionTransport.connection M X (c.symm p) (frame c (1,0) (c.symm p)))
      (frame c (1,0) (c.symm p))+
    inner ℝ (ThinPartConnectionTransport.connection M X (c.symm p) (frame c (0,1) (c.symm p)))
      (frame c (0,1) (c.symm p)) at ht
  dsimp only at H1 H2
  linarith

/-- Positive-sign planar Laplacian, with the project's Delta=-div grad convention. -/
def flatLaplacian (f : Plane → ℝ) (p : Plane) : ℝ :=
  -(fderiv ℝ (fun z => fderiv ℝ f z (1,0)) p (1,0)+
    fderiv ℝ (fun z => fderiv ℝ f z (0,1)) p (0,1))

section Original
variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
variable (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (pr : ℍ → M) (e : Ambient Γ ≃ₜ M)
    (ep : ∀ z,e (ambientProjection Γ z)=pr z) (sm : IsLocalDiffeomorph 𝓘(ℝ,ℂ) P ω pr)
    (hg : ∀ (z : ℍ) (u v : TangentSpace 𝓘(ℝ,ℂ) z),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) P pr z u) (mfderiv 𝓘(ℝ,ℂ) P pr z v)=
        upperMetric z (ThinPartFermiCovering.realTangent z u) (ThinPartFermiCovering.realTangent z v))
local notation "μ" => ThinPartSourceVolume.metricVolume Γ h e
include h ep sm hg

omit [IsContMDiffRiemannianBundle P 1 Plane (fun y : M => TangentSpace P y)] in
/-- The actual original connection-trace Laplace representative is the literal
coordinate negative Euclidean Laplacian divided by its derived positive coefficient.
Source metric regularity is derived from the same supplied cover. -/
theorem source_laplacian :
    letI := ThinPartSourceMetricRegularity.source_analytic_bundle pr sm hg
      (ThinPartCurvatureIntegral.source_surjective Γ pr e ep)
    letI : IsContMDiffRiemannianBundle P 1 Plane (fun y : M => TangentSpace P y) :=
      IsContMDiffRiemannianBundle.of_le (show (1 : ℕ∞ω) ≤ ω by simp)
    ∀ (c : OpenPartialHomeomorph M Plane) (hc : c∈IsManifold.maximalAtlas P ω M)
      (q : Plane → ℝ),
      (∀ p∈c.target,∀ u v : Plane,
        inner ℝ (mfderiv P P c.symm p u) (mfderiv P P c.symm p v)=q p*(u.1*v.1+u.2*v.2)) →
      ∀ (g : M → ℝ),ContMDiff P IR ∞ g → ∀ p∈c.target,
        ThinPartSourceSmooth.laplacian Γ h e g (c.symm p)=flatLaplacian (g ∘ c.symm) p/q p := by
  letI := ThinPartSourceMetricRegularity.source_analytic_bundle pr sm hg
    (ThinPartCurvatureIntegral.source_surjective Γ pr e ep)
  letI : IsContMDiffRiemannianBundle P 1 Plane (fun y : M => TangentSpace P y) :=
    IsContMDiffRiemannianBundle.of_le (show (1 : ℕ∞ω) ≤ ω by simp)
  intro c hc q hm g hs p hp
  let G : (y : M) → TangentSpace P y := ThinPartSourceSmooth.gradient Γ h e g
  have hG : MDifferentiableAt P (P).tangent (fun y => (⟨y,G y⟩ : TangentBundle P M)) (c.symm p) :=
    (ThinPartSourceSmooth.gradientTest Γ h pr e ep sm g hs).regular.mdifferentiable (by simp) _
  have H := divergence_coordinates c hc q hm G p hp hG
  have he (v : Plane) : ((fun y => @inner ℝ (TangentSpace P y) _ (G y) (frame c v y)) ∘ c.symm) =ᶠ[𝓝 p]
      (fun z => fderiv ℝ (g ∘ c.symm) z v) := by
    filter_upwards [c.open_target.mem_nhds hp] with z hz
    dsimp only [Function.comp_apply,G]
    rw [frame_inverse c hc z hz]
    exact (ThinPartConformalEnergy.chart_derivative Γ h pr e ep sm hg c hc g hs z hz v).symm
  rw [(he (1,0)).fderiv_eq,(he (0,1)).fderiv_eq] at H
  apply (eq_div_iff (ne_of_gt (ThinPartConformalEnergy.conformal_positive c hc p hp (q p) (hm p hp)))).mpr
  change (-ThinPartMetricDivergence.divergence G (c.symm p))*q p=flatLaplacian (g ∘ c.symm) p
  unfold flatLaplacian
  linarith

omit [IsContMDiffRiemannianBundle P 1 Plane (fun y : M => TangentSpace P y)] in
/-- The actual stronger-domain shifted residual budget has the derived conformal
coordinate integrand for the same original scalar, with no Laplacian or integral
correctness premise. -/
theorem source_residual_integral :
    letI := ThinPartSourceMetricRegularity.source_analytic_bundle pr sm hg
      (ThinPartCurvatureIntegral.source_surjective Γ pr e ep)
    letI : IsContMDiffRiemannianBundle P 1 Plane (fun y : M => TangentSpace P y) :=
      IsContMDiffRiemannianBundle.of_le (show (1 : ℕ∞ω) ≤ ω by simp)
    ∀ (c : OpenPartialHomeomorph M Plane) (hc : c∈IsManifold.maximalAtlas P ω M)
      (q : Plane → ℝ),
      (∀ p∈c.target,∀ u v : Plane,
        inner ℝ (mfderiv P P c.symm p u) (mfderiv P P c.symm p v)=q p*(u.1*v.1+u.2*v.2)) →
      ∀ (g : M → ℝ),ContMDiff P IR ∞ g → ∀ sigma : ℝ,
        (∫ y in c.source,(ThinPartSourceSmooth.laplacian Γ h e g y-sigma*g y)^2 ∂μ)=
          ∫ p in c.target,q p*(flatLaplacian (g ∘ c.symm) p/q p-sigma*g (c.symm p))^2 := by
  letI := ThinPartSourceMetricRegularity.source_analytic_bundle pr sm hg
    (ThinPartCurvatureIntegral.source_surjective Γ pr e ep)
  letI : IsContMDiffRiemannianBundle P 1 Plane (fun y : M => TangentSpace P y) :=
    IsContMDiffRiemannianBundle.of_le (show (1 : ℕ∞ω) ≤ ω by simp)
  intro c hc q hm g hs sigma
  exact ThinPartSheetBudgets.conformal_chart_integral Γ h pr e ep sm hg c hc q
    (fun p => (flatLaplacian (g ∘ c.symm) p/q p-sigma*g (c.symm p))^2)
    (fun p hp => (ThinPartConformalEnergy.conformal_positive c hc p hp (q p) (hm p hp)).le)
    hm _ (ThinPartChamberBudgets.residual_integrable Γ h pr e ep sm hg g hs sigma).aestronglyMeasurable
    (fun p hp => by rw [source_laplacian Γ h pr e ep sm hg c hc q hm g hs p hp])

omit [IsContMDiffRiemannianBundle P 1 Plane (fun y : M => TangentSpace P y)] in
/-- Every finite actual smooth trial family has the literal coordinate shifted
residual budget. The complete-domain admission and integrability are derived. -/
theorem source_family_residual_integral :
    letI := ThinPartSourceMetricRegularity.source_analytic_bundle pr sm hg
      (ThinPartCurvatureIntegral.source_surjective Γ pr e ep)
    letI : IsContMDiffRiemannianBundle P 1 Plane (fun y : M => TangentSpace P y) :=
      IsContMDiffRiemannianBundle.of_le (show (1 : ℕ∞ω) ≤ ω by simp)
    ∀ {ι : Type*} [Fintype ι] (c : OpenPartialHomeomorph M Plane)
      (hc : c∈IsManifold.maximalAtlas P ω M) (q : Plane → ℝ),
      (∀ p∈c.target,∀ u v : Plane,
        inner ℝ (mfderiv P P c.symm p u) (mfderiv P P c.symm p v)=q p*(u.1*v.1+u.2*v.2)) →
      ∀ (g : ι → M → ℝ),(∀ i,ContMDiff P IR ∞ (g i)) → ∀ sigma : ℝ,
        (∫ y in c.source,ThinPartChamberBudgets.residualDensity Γ h e g sigma y ∂μ)=
          ∑ i,∫ p in c.target,q p*(flatLaplacian (g i ∘ c.symm) p/q p-sigma*g i (c.symm p))^2 := by
  letI := ThinPartSourceMetricRegularity.source_analytic_bundle pr sm hg
    (ThinPartCurvatureIntegral.source_surjective Γ pr e ep)
  letI : IsContMDiffRiemannianBundle P 1 Plane (fun y : M => TangentSpace P y) :=
    IsContMDiffRiemannianBundle.of_le (show (1 : ℕ∞ω) ≤ ω by simp)
  intro ι _ c hc q hm g hs sigma
  classical
  unfold ThinPartChamberBudgets.residualDensity
  rw [integral_finsetSum Finset.univ (fun i _ =>
    (ThinPartChamberBudgets.residual_integrable Γ h pr e ep sm hg (g i) (hs i) sigma).integrableOn)]
  exact Finset.sum_congr rfl (fun i _ => source_residual_integral Γ h pr e ep sm hg c hc q hm (g i) (hs i) sigma)

end Original

/-- A nonconstant actual coordinate scalar fixes the negative-divergence sign:
the positive-convention flat Laplacian of x²+y² is minus four. -/
theorem flat_quadratic (p : Plane) : flatLaplacian (fun z : Plane => z.1^2+z.2^2) p= -4 := by
  have hd (z : Plane) := ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := z)).pow 2).add
    ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := z)).pow 2)
  have hx : (fun z : Plane => fderiv ℝ (fun z : Plane => z.1^2+z.2^2) z (1,0))=fun z => 2*z.1 := by
    funext z
    change fderiv ℝ ((fun z : Plane => z.1^2)+(fun z : Plane => z.2^2)) z (1,0)=2*z.1
    rw [(hd z).fderiv]
    simp
  have hy : (fun z : Plane => fderiv ℝ (fun z : Plane => z.1^2+z.2^2) z (0,1))=fun z => 2*z.2 := by
    funext z
    change fderiv ℝ ((fun z : Plane => z.1^2)+(fun z : Plane => z.2^2)) z (0,1)=2*z.2
    rw [(hd z).fderiv]
    simp
  unfold flatLaplacian
  rw [hx,hy,((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).const_mul 2).fderiv,
    ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).const_mul 2).fderiv]
  norm_num

end Bolza.ThinPartConformalLaplacian
