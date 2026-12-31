/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartSourceMetricRegularity
public import Bolza.ThinPartSourceOperator
public import Mathlib.LinearAlgebra.Trace

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartMetricDivergence
open Topology Bundle MeasureTheory
open scoped ContDiff Manifold Bundle UpperHalfPlane ENNReal
open ThinPartFermi ThinPartEmbeddedCollar
local notation "P" => 𝓘(ℝ, Plane)

/-- The trace of a genuine product-space endomorphism is its two diagonal entries. -/
theorem trace_plane (L : Plane →ₗ[ℝ] Plane) :
    LinearMap.trace ℝ Plane L = (L (1,0)).1 + (L (0,1)).2 := by
  have he : L = ((LinearMap.fst ℝ ℝ ℝ).comp L).smulRight (1,0) +
      ((LinearMap.snd ℝ ℝ ℝ).comp L).smulRight (0,1) := by
    ext v <;> simp
  nth_rw 1 [he]
  rw [map_add,LinearMap.trace_smulRight,LinearMap.trace_smulRight]
  rfl

/-- Divergence defined directly from the library Levi-Civita connection of the installed metric. -/
def divergence {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold P ω M]
    [RiemannianBundle (fun y : M => TangentSpace P y)]
    [IsContMDiffRiemannianBundle P 1 Plane (fun y : M => TangentSpace P y)]
    (X : (y : M) → TangentSpace P y) (y : M) : ℝ :=
  LinearMap.trace ℝ (TangentSpace P y)
    (ThinPartConnectionTransport.connection M X y).toLinearMap

/-- The actual Fermi Levi-Civita trace is the literal Gram-weighted coordinate divergence. -/
theorem fermi_divergence (X : Plane → Plane) (hX : ContDiff ℝ 1 X) (p : Plane) :
    letI : RiemannianBundle (fun q : Plane => TangentSpace P q) := ThinPartFermiCurvature.bundle
    letI : IsContMDiffRiemannianBundle P 1 Plane (fun q : Plane => TangentSpace P q) :=
      ThinPartFermiCurvature.planeMetricC1
    divergence X p = ThinPartWeightedDivergence.weightedDivergence (fun q => Real.cosh q.1) X p := by
  letI : RiemannianBundle (fun q : Plane => TangentSpace P q) := ThinPartFermiCurvature.bundle
  letI : IsContMDiffRiemannianBundle P 1 Plane (fun q : Plane => TangentSpace P q) :=
    ThinPartFermiCurvature.planeMetricC1
  change LinearMap.trace ℝ Plane (ThinPartFermiCurvature.connection (fun q => X q) p).toLinearMap = _
  rw [trace_plane]
  change (ThinPartFermiCurvature.nabla X p (1,0)).1 +
    (ThinPartFermiCurvature.nabla X p (0,1)).2 = _
  rw [ThinPartFermiCurvature.connection_field X p (1,0) (hX.differentiable (by simp) p),
    ThinPartFermiCurvature.connection_field X p (0,1) (hX.differentiable (by simp) p),
    ThinPartWeightedDivergence.weightedDivergence_expansion _ (show ContDiff ℝ 1 (fun q : Plane => Real.cosh q.1) from Real.contDiff_cosh.comp contDiff_fst) X hX p (ne_of_gt (Real.cosh_pos p.1))]
  have h1 := (hX.differentiable (by simp) p).hasFDerivAt.fst.fderiv
  have h2 := (hX.differentiable (by simp) p).hasFDerivAt.snd.fderiv
  have hc : fderiv ℝ (fun q : Plane => Real.cosh q.1) p =
      Real.sinh p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ := by
    exact (hasFDerivAt_fst.cosh).fderiv
  simp only [Prod.fst_add,Prod.snd_add,zero_mul,mul_zero,one_mul,mul_one,add_zero,zero_add]
  rw [ThinPartWeightedDivergence.divergence,ThinPartWeightedDivergence.directional,hc,h1,h2]
  simp only [IsSMulApply.smul_apply,ContinuousLinearMap.comp_apply,smul_eq_mul,Real.tanh_eq_sinh_div_cosh]
  change (fderiv ℝ X p (1,0)).1 + ((fderiv ℝ X p (0,1)).2 +
      (Real.sinh p.1 / Real.cosh p.1) * (X p).1) =
    (fderiv ℝ X p (1,0)).1 + (fderiv ℝ X p (0,1)).2 +
      (Real.sinh p.1 * (X p).1) / Real.cosh p.1
  ring

section LocalIsometry
variable {N M : Type*} [TopologicalSpace N] [ChartedSpace Plane N] [IsManifold P ω N]
    [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold P ω M]
    [RiemannianBundle (fun x : N => TangentSpace P x)]
    [RiemannianBundle (fun y : M => TangentSpace P y)]
    [IsContMDiffRiemannianBundle P 1 Plane (fun x : N => TangentSpace P x)]
    [IsContMDiffRiemannianBundle P 1 Plane (fun y : M => TangentSpace P y)]
variable (f : N → M) (sm : IsLocalDiffeomorph P P ω f)
    (hg : ∀ (x : N) (u v : TangentSpace P x),
      inner ℝ (mfderiv P P f x u) (mfderiv P P f x v) = inner ℝ u v)
include sm hg

/-- Trace conjugacy derives intrinsic divergence transport, with no volume or quotient input. -/
theorem divergence_natural (X : (y : M) → TangentSpace P y) (x : N)
    (hX : MDifferentiableAt P (P).tangent (fun y => (⟨y,X y⟩ : TangentBundle P M)) (f x)) :
    divergence X (f x) = divergence (VectorField.mpullback P P f X) x := by
  let D := mfderiv P P f x
  have hi := sm.isInvertible_mfderiv (by simp) x
  let E : TangentSpace P x ≃ₗ[ℝ] TangentSpace P (f x) :=
    LinearEquiv.ofBijective D.toLinearMap hi.bijective
  have he : E.conj (ThinPartConnectionTransport.connection N (VectorField.mpullback P P f X) x).toLinearMap =
      (ThinPartConnectionTransport.connection M X (f x)).toLinearMap := by
    apply LinearMap.ext
    intro v
    have hn := ThinPartConnectionTransport.connection_direction f sm hg X x v hX
    have hq : D.inverse v = E.symm v := by
      apply hi.injective
      rw [hi.self_apply_inverse]
      exact (E.apply_symm_apply v).symm
    rw [hq] at hn
    have ht := congrArg D hn
    rw [hi.self_apply_inverse] at ht
    exact ht.symm
  unfold divergence
  rw [← he,LinearMap.trace_conj']
end LocalIsometry

section Original
variable {M : Type*} [PseudoEMetricSpace M] [ChartedSpace Plane M] [IsManifold P ω M]
    [RiemannianBundle (fun y : M => TangentSpace P y)]
    [IsContMDiffRiemannianBundle P 1 Plane (fun y : M => TangentSpace P y)]
variable (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : ThinPartAmbientCharts.LocalDisjoint Γ)
    (pr : ℍ → M) (e : ThinPartEmbeddedCollar.Ambient Γ ≃ₜ M)
    (ep : ∀ z, e (ThinPartEmbeddedCollar.ambientProjection Γ z) = pr z)
    (sm : IsLocalDiffeomorph 𝓘(ℝ,ℂ) P ω pr)
    (hg : ∀ (z : ℍ) (u v : TangentSpace 𝓘(ℝ,ℂ) z),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) P pr z u) (mfderiv 𝓘(ℝ,ℂ) P pr z v) =
        upperMetric z (ThinPartFermiCovering.realTangent z u) (ThinPartFermiCovering.realTangent z v))
include h ep sm hg

/-- At every actual covering lift the independent connection trace has the literal weighted formula. -/
theorem source_projection (X : M → Plane)
    (hX : ContMDiff P (P).tangent 1 (fun y => (⟨y,X y⟩ : TangentBundle P M))) (p : Plane) :
    divergence X (ThinPartSourceTests.projection pr p) =
      ThinPartWeightedDivergence.weightedDivergence (fun q => Real.cosh q.1)
        (ThinPartSourceTests.testField pr X) p := by
  letI : RiemannianBundle (fun q : Plane => TangentSpace P q) := ThinPartFermiCurvature.bundle
  letI : IsContMDiffRiemannianBundle P 1 Plane (fun q : Plane => TangentSpace P q) :=
    ThinPartFermiCurvature.planeMetricC1
  have hs := ThinPartCurvatureLocality.sourceProjection_local pr sm
  have hm (p : Plane) (u v : TangentSpace P p) :
      inner ℝ (mfderiv P P (pr ∘ lift 1) p u) (mfderiv P P (pr ∘ lift 1) p v) = @inner ℝ (TangentSpace P p) _ u v := by
    exact (ThinPartCurvatureLocality.sourceProjection_metric pr sm hg p u v).trans
      (ThinPartFermiCurvature.installed_inner p u v).symm
  have ht := hX.mpullback_vectorField (ThinPartSourceTests.projection_analytic Γ h pr e ep sm)
    (ThinPartSourceTests.projection_isInvertible Γ h pr e ep sm) (by simp)
  have hr : ContDiff ℝ 1 (ThinPartSourceTests.testField pr X) :=
    contMDiff_iff_contDiff.mp ((contMDiff_snd_tangentBundle_modelSpace Plane P).comp ht)
  exact (divergence_natural (pr ∘ lift 1) hs hm X p (hX.mdifferentiable (by simp) _)).trans
    (fermi_divergence _ hr p)

/-- The source full-H1 divergence equals the independently defined Levi-Civita trace everywhere. -/
theorem source_divergence (X : M → Plane)
    (hX : ContMDiff P (P).tangent 1 (fun y => (⟨y,X y⟩ : TangentBundle P M))) :
    ThinPartSourceTests.divergence Γ pr e X = divergence X := by
  funext y
  let p := ThinPartFermi.inverse 1 (e.symm y).out
  have he : ThinPartSourceTests.projection pr p = y := by
    rw [ThinPartSourceTests.projection_eq Γ h pr e ep sm]
    change e (ThinPartEmbeddedCollar.ambientProjection Γ (lift 1 p)) = y
    rw [ThinPartFermi.inverse_right 1 one_ne_zero]
    exact (congrArg e (Quotient.out_eq (e.symm y))).trans (e.apply_symm_apply y)
  rw [← he,ThinPartSourceTests.divergence_projection Γ h pr e ep sm X hX]
  exact (source_projection Γ h pr e ep sm hg X hX p).symm
end Original
end Bolza.ThinPartMetricDivergence
