/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartAmbientSmoothScalar
public import Mathlib.Analysis.InnerProductSpace.LinearPMap

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartAmbientOperator
open Topology MeasureTheory Set Filter Bundle
open scoped UpperHalfPlane ENNReal ContDiff Manifold InnerProductSpace
open ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts ThinPartAmbientScalarH1
open ThinPartAmbientResolvent
local notation "P" => 𝓘(ℝ,Plane)
variable {Γ : Subgroup (ℍ ≃ᵢ ℍ)} {h : LocalDisjoint Γ}
variable (C : ThinPartAmbientL2.Cover Γ h) (ha : AnalyticAction Γ)
local instance : NormedAddCommGroup (ScalarH1 C ha) := scalarNormedGroup C ha
local instance : InnerProductSpace ℝ (ScalarH1 C ha) := scalarInnerProduct C ha
local instance : CompleteSpace (ScalarH1 C ha) := scalar_complete C ha

/-- The actual operator domain is the actual scalar L2 weak-resolvent range. -/
def operatorDomain : Submodule ℝ (ThinPartAmbientWeakGraph.Scalar Γ h) := (resolvent C ha).range

/-- The already proved injectivity gives the algebraic inverse on the actual range. -/
def rangeEquiv : ThinPartAmbientWeakGraph.Scalar Γ h ≃ₗ[ℝ] operatorDomain C ha :=
  LinearEquiv.ofInjective (resolvent C ha).toLinearMap (ThinPartAmbientSmoothScalar.resolvent_injective Γ h ha C)

def load : operatorDomain C ha →ₗ[ℝ] ThinPartAmbientWeakGraph.Scalar Γ h := (rangeEquiv C ha).symm.toLinearMap

theorem rangeEquiv_value (f : ThinPartAmbientWeakGraph.Scalar Γ h) :
    ((rangeEquiv C ha f : operatorDomain C ha) : ThinPartAmbientWeakGraph.Scalar Γ h) = resolvent C ha f := rfl

theorem load_rangeEquiv (f : ThinPartAmbientWeakGraph.Scalar Γ h) : load C ha (rangeEquiv C ha f) = f :=
  (rangeEquiv C ha).symm_apply_apply f

theorem resolvent_load (u : operatorDomain C ha) : resolvent C ha (load C ha u) = u.val :=
  LinearEquiv.ofInjective_symm_apply (h := ThinPartAmbientSmoothScalar.resolvent_injective Γ h ha C) _ _

/-- No boundedness is asserted for this inverse-minus-identity operator. -/
def laplace : ThinPartAmbientWeakGraph.Scalar Γ h →ₗ.[ℝ] ThinPartAmbientWeakGraph.Scalar Γ h where
  domain := operatorDomain C ha
  toFun := load C ha - (operatorDomain C ha).subtype

theorem laplace_apply (u : operatorDomain C ha) : laplace C ha u = load C ha u - u.val := rfl

theorem laplace_rangeEquiv (f : ThinPartAmbientWeakGraph.Scalar Γ h) :
    laplace C ha (rangeEquiv C ha f) = f - resolvent C ha f := by
  rw [laplace_apply,load_rangeEquiv,rangeEquiv_value]

/-- Every operator-domain scalar has a derived value in the already complete actual H1. -/
def h1Lift (u : operatorDomain C ha) : ScalarH1 C ha := solve C ha (load C ha u)

theorem h1Lift_value (u : operatorDomain C ha) : value C ha (h1Lift C ha u) = u.val := by
  rw [h1Lift,← resolvent_apply,resolvent_load]

/-- The operator is identified by the full actual H1 Dirichlet pairing. -/
theorem laplace_weak (u : operatorDomain C ha) (v : ScalarH1 C ha) :
    dirichlet C ha (h1Lift C ha u) v = inner ℝ (laplace C ha u) (value C ha v) := by
  have he := solve_weak C ha (load C ha u) v
  change inner ℝ (value C ha (h1Lift C ha u)) (value C ha v) + dirichlet C ha (h1Lift C ha u) v = _ at he
  rw [h1Lift_value] at he
  rw [laplace_apply,inner_sub_left]
  linarith

theorem laplace_nonneg (u : operatorDomain C ha) : 0 ≤ inner ℝ (laplace C ha u) u.val := by
  rw [← h1Lift_value C ha u,← laplace_weak]
  exact dirichlet_nonneg C ha _

theorem operatorDomain_dense : Dense (operatorDomain C ha : Set (ThinPartAmbientWeakGraph.Scalar Γ h)) :=
  ThinPartAmbientSmoothScalar.resolvent_denseRange Γ h ha C

/-- Symmetry is proved on the actual full operator domain. -/
theorem laplace_formalAdjoint : (laplace C ha).IsFormalAdjoint (laplace C ha) := by
  intro u v
  change inner ℝ (load C ha u-u.val) v.val = inner ℝ u.val (load C ha v-v.val)
  rw [inner_sub_left,inner_sub_right]
  have he := resolvent_symmetric C ha (load C ha u) (load C ha v)
  rw [resolvent_load,resolvent_load] at he
  exact congrArg (fun t : ℝ => t-inner ℝ u.val v.val) he.symm

/-- Adjoint vectors satisfy an actual resolvent equation, proving no extra adjoint domain exists. -/
theorem adjoint_resolvent (y : (laplace C ha).adjoint.domain) :
    resolvent C ha ((laplace C ha).adjoint y+y.val) = y.val := by
  apply ext_inner_right ℝ
  intro f
  have he := LinearPMap.adjoint_isFormalAdjoint (operatorDomain_dense C ha) y (rangeEquiv C ha f)
  rw [laplace_rangeEquiv] at he
  change inner ℝ ((laplace C ha).adjoint y) (resolvent C ha f) = inner ℝ y.val (f-resolvent C ha f) at he
  rw [inner_sub_right] at he
  rw [map_add,inner_add_left,resolvent_symmetric,resolvent_symmetric]
  linarith

theorem adjoint_domain : (laplace C ha).adjoint.domain = (laplace C ha).domain := by
  apply le_antisymm
  · intro y hy
    exact ⟨(laplace C ha).adjoint ⟨y,hy⟩+y,adjoint_resolvent C ha ⟨y,hy⟩⟩
  · exact (LinearPMap.IsFormalAdjoint.le_adjoint (operatorDomain_dense C ha) (laplace_formalAdjoint C ha)).1

/-- Actual unbounded Hilbert adjoint equality, not merely formal symmetry. -/
theorem laplace_selfAdjoint : IsSelfAdjoint (laplace C ha) := by
  apply LinearPMap.isSelfAdjoint_def.mpr
  apply LinearPMap.ext (adjoint_domain C ha)
  intro x hx hy
  apply LinearPMap.adjoint_apply_eq (operatorDomain_dense C ha)
  intro v
  exact laplace_formalAdjoint C ha ⟨x,hy⟩ v

theorem laplace_closed : (laplace C ha).IsClosed := (laplace_selfAdjoint C ha).isClosed

/-- The unit-shift inverse identity holds for every actual L2 load. -/
theorem shifted_inverse (f : ThinPartAmbientWeakGraph.Scalar Γ h) :
    laplace C ha (rangeEquiv C ha f)+resolvent C ha f = f := by
  rw [laplace_rangeEquiv,sub_add_cancel]

/-- The other unit-shift inverse law holds on the full actual operator domain. -/
theorem resolvent_shifted (u : operatorDomain C ha) :
    resolvent C ha (laplace C ha u+u.val) = u.val := by
  rw [laplace_apply,sub_add_cancel,resolvent_load]

theorem shifted_unique (u : operatorDomain C ha) (f : ThinPartAmbientWeakGraph.Scalar Γ h)
    (hu : laplace C ha u+u.val = f) : u.val = resolvent C ha f := by
  rw [← hu,resolvent_shifted]

/-- The full H1 weak condition is equivalent to membership and value of the actual operator. -/
theorem weak_iff_operator (u : ScalarH1 C ha) (f : ThinPartAmbientWeakGraph.Scalar Γ h) :
    (∀ v : ScalarH1 C ha, dirichlet C ha u v = inner ℝ f (value C ha v)) ↔
      ∃ hu : value C ha u ∈ (laplace C ha).domain, laplace C ha ⟨value C ha u,hu⟩ = f := by
  constructor
  · intro hw
    have hs : u = solve C ha (f+value C ha u) := by
      apply solve_unique
      intro v
      rw [hw v,inner_add_left]
      ring
    have hr : value C ha u = resolvent C ha (f+value C ha u) := by
      rw [resolvent_apply,← hs]
    have hu : value C ha u ∈ (laplace C ha).domain := ⟨f+value C ha u,hr.symm⟩
    refine ⟨hu,?_⟩
    have hl : load C ha ⟨value C ha u,hu⟩ = f+value C ha u :=
      ThinPartAmbientSmoothScalar.resolvent_injective Γ h ha C ((resolvent_load C ha _).trans hr)
    rw [laplace_apply,hl,add_sub_cancel_right]
  · rintro ⟨hu,he⟩ v
    have hh : h1Lift C ha ⟨value C ha u,hu⟩ = u := by
      apply inclusion_injective C ha
      simpa only [inclusion_apply] using h1Lift_value C ha ⟨value C ha u,hu⟩
    rw [← hh,laplace_weak,he]

/-- No H1 element is silently assigned to the stronger operator domain. -/
theorem domain_iff_weak (x : ThinPartAmbientWeakGraph.Scalar Γ h) :
    x ∈ (laplace C ha).domain ↔ ∃ u : ScalarH1 C ha, value C ha u = x ∧
      ∃ f : ThinPartAmbientWeakGraph.Scalar Γ h, ∀ v : ScalarH1 C ha,
        dirichlet C ha u v = inner ℝ f (value C ha v) := by
  constructor
  · intro hx
    exact ⟨h1Lift C ha ⟨x,hx⟩,h1Lift_value C ha _,laplace C ha ⟨x,hx⟩,laplace_weak C ha _⟩
  · rintro ⟨u,hu,f,hw⟩
    rw [← hu]
    exact ((weak_iff_operator C ha u f).mp hw).choose

open ThinPartAmbientSmoothScalar

open scoped Bundle in
/-- The unbounded operator pairing is the installed geometric gradient pairing. -/
theorem laplace_gradient_pair (u : operatorDomain C ha) (v : ScalarH1 C ha) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    inner ℝ (laplace C ha u) (value C ha v) =
      ∫ q, @inner ℝ (TangentSpace P q) _ (gradient C ha (h1Lift C ha u) q) (gradient C ha v q)
        ∂ThinPartAmbientVolume.metricVolume Γ h := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  exact (laplace_weak C ha u v).symm.trans (dirichlet_integral C ha _ _)

/-- The actual L2 negative intrinsic divergence of a compact smooth scalar gradient. -/
def smoothLaplace (g : Ambient Γ → ℝ)
    (hg : letI := chartedSpace Γ h; letI := analytic_manifold Γ h ha; ContMDiff P (𝓘(ℝ,ℝ)) ∞ g)
    (hc : HasCompactSupport g) : ThinPartAmbientWeakGraph.Scalar Γ h :=
  -ThinPartAmbientWeakTests.divergenceL2 Γ h ha (gradientTest Γ h ha g hg hc)

/-- Every H1 competitor tests the actual compact smooth gradient, yielding -div grad. -/
theorem smoothLaplace_weak (g : Ambient Γ → ℝ)
    (hg : letI := chartedSpace Γ h; letI := analytic_manifold Γ h ha; ContMDiff P (𝓘(ℝ,ℝ)) ∞ g)
    (hc : HasCompactSupport g) (v : ScalarH1 C ha) :
    dirichlet C ha (smoothH1 Γ h ha C g hg hc) v = inner ℝ (smoothLaplace ha g hg hc) (value C ha v) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  let G := gradientTest Γ h ha g hg hc
  let t := (scalarH1Equiv C ha).symm v
  have hw := (ThinPartAmbientWeakGraph.weakGraph_iff_manifold C ha (t : ThinPartAmbientWeakGraph.State Γ h)).mp t.property G
  change (∫ q, (ThinPartAmbientWeakGraph.valueMap C ha t) q*ThinPartAmbientDivergence.divergence Γ h G.field q
    ∂ThinPartAmbientVolume.metricVolume Γ h) = _ at hw
  rw [value_graph] at hw
  change (∫ q, value C ha v q*ThinPartAmbientDivergence.divergence Γ h G.field q
    ∂ThinPartAmbientVolume.metricVolume Γ h) =
      -(∫ q, @inner ℝ (TangentSpace P q) _ (gradient C ha v q) (G.field q)
        ∂ThinPartAmbientVolume.metricVolume Γ h) at hw
  calc
    _ = ∫ q, @inner ℝ (TangentSpace P q) _ (gradient C ha (smoothH1 Γ h ha C g hg hc) q)
        (gradient C ha v q) ∂ThinPartAmbientVolume.metricVolume Γ h := dirichlet_integral C ha _ _
    _ = ∫ q, @inner ℝ (TangentSpace P q) _ (gradient C ha v q) (G.field q)
        ∂ThinPartAmbientVolume.metricVolume Γ h := by
      apply integral_congr_ae
      filter_upwards [smoothH1_gradient Γ h ha C g hg hc] with q hq
      rw [hq,real_inner_comm]
      rfl
    _ = -(∫ q, value C ha v q*ThinPartAmbientDivergence.divergence Γ h G.field q
        ∂ThinPartAmbientVolume.metricVolume Γ h) := by linarith
    _ = inner ℝ (smoothLaplace ha g hg hc) (value C ha v) := by
      rw [smoothLaplace,inner_neg_left,ThinPartAmbientWeakTests.divergenceL2,
        ThinPartAmbientWeakGraph.scalar_pair]
      congr 1
      apply integral_congr_ae
      filter_upwards with q
      exact mul_comm _ _

/-- Compact smooth scalar membership in the stronger operator domain is proved explicitly. -/
theorem smooth_operator (g : Ambient Γ → ℝ)
    (hg : letI := chartedSpace Γ h; letI := analytic_manifold Γ h ha; ContMDiff P (𝓘(ℝ,ℝ)) ∞ g)
    (hc : HasCompactSupport g) :
    ∃ hgD : smoothValue Γ h ha g hg hc ∈ (laplace C ha).domain,
      laplace C ha ⟨smoothValue Γ h ha g hg hc,hgD⟩ = smoothLaplace ha g hg hc :=
  (weak_iff_operator C ha (smoothH1 Γ h ha C g hg hc) (smoothLaplace ha g hg hc)).mp
    (smoothLaplace_weak C ha g hg hc)

variable [IsFiniteMeasure (ThinPartAmbientVolume.metricVolume Γ h)]

/-- Finite-volume constants belong to the actual operator domain and are killed by it. -/
theorem constant_domain (c : ℝ) : ThinPartAmbientCentering.constantValue (h := h) c ∈ (laplace C ha).domain :=
  ⟨ThinPartAmbientCentering.constantValue (h := h) c,resolvent_constant C ha c⟩

theorem laplace_constant (c : ℝ) : laplace C ha ⟨ThinPartAmbientCentering.constantValue (h := h) c,constant_domain C ha c⟩ = 0 := by
  have he := (weak_iff_operator C ha (ThinPartAmbientCentering.constant C ha c) 0).mp (by
    intro v
    rw [dirichlet_constant,inner_zero_left])
  exact he.choose_spec

/-- Actual operator outputs have integral zero, derived from the existing resolvent mean law. -/
theorem laplace_integral (u : operatorDomain C ha) :
    (∫ q, laplace C ha u q ∂ThinPartAmbientVolume.metricVolume Γ h) = 0 := by
  rw [laplace_apply]
  have he := resolvent_integral C ha (load C ha u)
  rw [resolvent_load] at he
  have hl : Integrable (fun q => load C ha u q) (ThinPartAmbientVolume.metricVolume Γ h) :=
    (Lp.memLp _).integrable (by norm_num)
  have hu : Integrable (fun q => u.val q) (ThinPartAmbientVolume.metricVolume Γ h) :=
    (Lp.memLp _).integrable (by norm_num)
  have hp : (∫ q, (load C ha u-u.val) q ∂ThinPartAmbientVolume.metricVolume Γ h) =
      (∫ q, load C ha u q ∂ThinPartAmbientVolume.metricVolume Γ h) -
        ∫ q, u.val q ∂ThinPartAmbientVolume.metricVolume Γ h := by
    rw [integral_congr_ae (Lp.coeFn_sub (load C ha u) u.val)]
    change (∫ q, load C ha u q-u.val q ∂ThinPartAmbientVolume.metricVolume Γ h) = _
    exact integral_sub hl hu
  rw [hp,← he,sub_self]

/-- The genuine cyclic quotient has a nonzero actual operator-domain value. -/
theorem genuine_cyclic_domain :
    let D := ThinPartAmbientL2.canonicalCover (periodGroup 1) (cyclic_localDisjoint 1)
    ∃ u : operatorDomain D (cyclic_analytic 1), u.val ≠ 0 := by
  let D := ThinPartAmbientL2.canonicalCover (periodGroup 1) (cyclic_localDisjoint 1)
  obtain ⟨u,hu,hm⟩ := genuine_cyclic_scalar
  let f := value D (cyclic_analytic 1) u
  have hf : f ≠ 0 := by
    intro hz
    change ‖f‖^2 = 1 at hm
    rw [hz,norm_zero,zero_pow (by norm_num : (2 : ℕ) ≠ 0)] at hm
    norm_num at hm
  refine ⟨rangeEquiv D (cyclic_analytic 1) f,?_⟩
  intro hz
  exact hf (ThinPartAmbientSmoothScalar.resolvent_eq_zero _ _ _ _ f hz)

end Bolza.ThinPartAmbientOperator
