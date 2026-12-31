/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartSourceH1

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartSourceOperator
open Topology Set Filter MeasureTheory Bundle
open scoped UpperHalfPlane ContDiff Manifold ENNReal Bundle
open ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts
local notation "C" => 𝓘(ℝ, ℂ)
local notation "P" => 𝓘(ℝ, Plane)
variable (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
variable {M : Type*} [PseudoEMetricSpace M] [ChartedSpace Plane M] [IsManifold P ω M]
variable [MeasurableSpace M] [BorelSpace M]
variable [RiemannianBundle (fun y : M => TangentSpace P y)]
variable (pr : ℍ → M) (e : Ambient Γ ≃ₜ M)
variable (ep : ∀ z, e (ambientProjection Γ z) = pr z) (sm : IsLocalDiffeomorph C P ω pr)
variable (hg : ∀ (z : ℍ) (v u : TangentSpace C z),
  @inner ℝ (TangentSpace P (pr z)) _ (mfderiv C P pr z v) (mfderiv C P pr z u) =
    upperMetric z (ThinPartFermiCovering.realTangent z v) (ThinPartFermiCovering.realTangent z u))
local notation "ha" => ThinPartIsometryAnalytic.groups_analytic Γ
local notation "μ" => ThinPartSourceVolume.metricVolume Γ h e
local notation "ν" => ThinPartAmbientVolume.metricVolume Γ h
local notation "U" => ThinPartSourceVolume.scalarL2Equiv Γ h pr e ep sm hg
variable (A : ThinPartAmbientL2.Cover Γ h)
local notation "H" => ThinPartSourceH1.ScalarH1 Γ h pr e ep sm hg A
local notation "E" => ThinPartSourceH1.h1Equiv Γ h pr e ep sm hg A
local notation "sv" => ThinPartSourceH1.value Γ h pr e ep sm hg A
local notation "sg" => ThinPartSourceH1.gradient Γ h pr e ep sm hg A
local instance : NormedAddCommGroup H := ThinPartSourceH1.scalarNormedGroup Γ h pr e ep sm hg A
local instance : InnerProductSpace ℝ H := ThinPartSourceH1.scalarInnerProduct Γ h pr e ep sm hg A
local instance : CompleteSpace H := ThinPartSourceH1.scalar_complete Γ h pr e ep sm hg A
local instance : NormedAddCommGroup (ThinPartAmbientScalarH1.ScalarH1 A ha) := ThinPartAmbientScalarH1.scalarNormedGroup A ha
local instance : InnerProductSpace ℝ (ThinPartAmbientScalarH1.ScalarH1 A ha) := ThinPartAmbientScalarH1.scalarInnerProduct A ha
include ep sm hg

/-- Full source H1 pullback has exactly the already constructed scalar L2 value. -/
theorem value_pull (u : H) : ThinPartAmbientScalarH1.value A ha (E u) = U (sv u) := rfl

/-- Actual source gradients have the exact original-fiber pairing, rather than only equal energies. -/
theorem pairing_formula (u v : H) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    (fun y => @inner ℝ (TangentSpace P y) _ (sg u y) (sg v y)) =
      fun y => @inner ℝ (TangentSpace P (e.symm y)) _
        (ThinPartAmbientScalarH1.gradient A ha (E u) (e.symm y))
        (ThinPartAmbientScalarH1.gradient A ha (E v) (e.symm y)) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  funext y
  have hh := ThinPartSourceTests.pullback_inner Γ h pr e ep sm hg (sg u) (sg v) (e.symm y)
  change @inner ℝ (TangentSpace P (e.symm y)) _
    (ThinPartSourceTests.pullback Γ h e (ThinPartSourceTests.pushforward Γ h e _) (e.symm y))
    (ThinPartSourceTests.pullback Γ h e (ThinPartSourceTests.pushforward Γ h e _) (e.symm y)) = _ at hh
  rw [ThinPartSourceTests.pullback_pushforward Γ h pr e ep sm,
    ThinPartSourceTests.pullback_pushforward Γ h pr e ep sm,e.apply_symm_apply] at hh
  exact hh.symm

/-- Arbitrary native H1 gradient pairings are genuinely integrable. -/
theorem native_pair_integrable (u v : ThinPartAmbientScalarH1.ScalarH1 A ha) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    Integrable (fun q => @inner ℝ (TangentSpace P q) _
      (ThinPartAmbientScalarH1.gradient A ha u q) (ThinPartAmbientScalarH1.gradient A ha v q)) ν := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  let s := ThinPartAmbientWeakGraph.gradientSlots Γ h ((ThinPartAmbientScalarH1.scalarH1Equiv A ha).symm u)
  let t := ThinPartAmbientWeakGraph.gradientSlots Γ h ((ThinPartAmbientScalarH1.scalarH1Equiv A ha).symm v)
  change Integrable (fun q => @inner ℝ (TangentSpace P q) _ (A.realization ha s q) (A.realization ha t q)) ν
  simp_rw [A.realization_pairing ha,A.realization_components ha]
  exact ((Lp.memLp (s 0)).integrable_mul (Lp.memLp (t 0))).add
    ((Lp.memLp (s 1)).integrable_mul (Lp.memLp (t 1)))

theorem pairing_integrable (u v : H) :
    Integrable (fun y => @inner ℝ (TangentSpace P y) _ (sg u y) (sg v y)) μ := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  rw [pairing_formula Γ h pr e ep sm hg A]
  have hi := native_pair_integrable Γ h pr e ep sm hg A (E u) (E v)
  exact ((ThinPartSourceVolume.inverse_measurePreserving Γ h pr e ep sm hg).integrable_comp hi.aestronglyMeasurable).mpr hi

/-- The source Dirichlet form is the literal integral of original geometric gradient pairings. -/
def dirichlet (u v : H) : ℝ := ∫ y, @inner ℝ (TangentSpace P y) _ (sg u y) (sg v y) ∂μ

theorem dirichlet_pull (u v : H) : dirichlet Γ h pr e ep sm hg A u v =
    ThinPartAmbientResolvent.dirichlet A ha (E u) (E v) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  unfold dirichlet
  rw [pairing_formula Γ h pr e ep sm hg A,
    ThinPartSourceH1.inverse_integral Γ h pr e ep sm hg _
      (native_pair_integrable Γ h pr e ep sm hg A (E u) (E v)).aestronglyMeasurable]
  exact (ThinPartAmbientResolvent.dirichlet_integral A ha (E u) (E v)).symm

/-- Representation by all actual source H1 tests is equivalent to representation on the entire native H1. -/
theorem weak_pull_iff (u : H) (f : Lp ℝ 2 μ) :
    (∀ v : H, dirichlet Γ h pr e ep sm hg A u v = inner ℝ f (sv v)) ↔
    (∀ w : ThinPartAmbientScalarH1.ScalarH1 A ha,
      ThinPartAmbientResolvent.dirichlet A ha (E u) w = inner ℝ (U f) (ThinPartAmbientScalarH1.value A ha w)) := by
  constructor
  · intro hw w
    let v := (E).symm w
    have he : E v = w := (E).apply_symm_apply w
    calc
      _ = ThinPartAmbientResolvent.dirichlet A ha (E u) (E v) := by rw [he]
      _ = dirichlet Γ h pr e ep sm hg A u v := (dirichlet_pull Γ h pr e ep sm hg A u v).symm
      _ = inner ℝ f (sv v) := hw v
      _ = inner ℝ (U f) (U (sv v)) := ((U).inner_map_map f (sv v)).symm
      _ = _ := by rw [← value_pull Γ h pr e ep sm hg A,he]
  · intro hw v
    have hh := hw (E v)
    rw [← dirichlet_pull Γ h pr e ep sm hg A,value_pull Γ h pr e ep sm hg A,(U).inner_map_map] at hh
    exact hh

/-- Independent original-source full-form graph, including a genuine full-H1 lift of its scalar value. -/
def Represents (x f : Lp ℝ 2 μ) : Prop := ∃ u : H, sv u = x ∧
  ∀ v : H, dirichlet Γ h pr e ep sm hg A u v = inner ℝ f (sv v)

theorem represents_iff_native (x f : Lp ℝ 2 μ) : Represents Γ h pr e ep sm hg A x f ↔
    ∃ hx : U x ∈ ThinPartAmbientOperator.operatorDomain A ha,
      ThinPartAmbientOperator.laplace A ha ⟨U x,hx⟩ = U f := by
  constructor
  · rintro ⟨u,hu,hw⟩
    have hh := (ThinPartAmbientOperator.weak_iff_operator A ha (E u) (U f)).mp
      ((weak_pull_iff Γ h pr e ep sm hg A u f).mp hw)
    rwa [value_pull Γ h pr e ep sm hg A,hu] at hh
  · rintro ⟨hx,hf⟩
    let w : ThinPartAmbientOperator.operatorDomain A ha := ⟨U x,hx⟩
    let u := (E).symm (ThinPartAmbientOperator.h1Lift A ha w)
    have he : E u = ThinPartAmbientOperator.h1Lift A ha w := (E).apply_symm_apply _
    have hv : sv u = x := by
      apply (U).injective
      rw [← value_pull Γ h pr e ep sm hg A,he,ThinPartAmbientOperator.h1Lift_value]
    refine ⟨u,hv,(weak_pull_iff Γ h pr e ep sm hg A u f).mpr ?_⟩
    intro v
    rw [he,ThinPartAmbientOperator.laplace_weak,hf]

/-- The stronger source submodule follows from the proved intrinsic full-form representation criterion. -/
def operatorDomain : Submodule ℝ (Lp ℝ 2 μ) :=
  (ThinPartAmbientOperator.operatorDomain A ha).comap (U).toLinearEquiv.toLinearMap

def domainIsometry : operatorDomain Γ h pr e ep sm hg A ≃ₗᵢ[ℝ] ThinPartAmbientOperator.operatorDomain A ha :=
  { toLinearEquiv := {
      toFun := fun u => ⟨U u.val,u.property⟩
      invFun := fun v => ⟨(U).symm v.val,by
        change U ((U).symm v.val) ∈ ThinPartAmbientOperator.operatorDomain A ha
        rw [LinearIsometryEquiv.apply_symm_apply]; exact v.property⟩
      left_inv := fun u => Subtype.ext ((U).symm_apply_apply u.val)
      right_inv := fun v => Subtype.ext ((U).apply_symm_apply v.val)
      map_add' := fun u v => Subtype.ext (map_add U u.val v.val)
      map_smul' := fun r u => Subtype.ext (map_smul U r u.val) }
    norm_map' := fun u => (U).norm_map u.val }

theorem domainIsometry_value (u : operatorDomain Γ h pr e ep sm hg A) :
    (domainIsometry Γ h pr e ep sm hg A u).val = U u.val := rfl

/-- The original-source partial operator, retaining the entire derived stronger domain. -/
def laplace : Lp ℝ 2 μ →ₗ.[ℝ] Lp ℝ 2 μ where
  domain := operatorDomain Γ h pr e ep sm hg A
  toFun := (U).symm.toLinearEquiv.toLinearMap.comp
    ((ThinPartAmbientOperator.laplace A ha).toFun.comp (domainIsometry Γ h pr e ep sm hg A).toLinearEquiv.toLinearMap)

theorem laplace_intertwine (u : operatorDomain Γ h pr e ep sm hg A) :
    U (laplace Γ h pr e ep sm hg A u) = ThinPartAmbientOperator.laplace A ha (domainIsometry Γ h pr e ep sm hg A u) :=
  (U).apply_symm_apply _

/-- Exact equality with the independently specified original geometric full-form graph. -/
theorem operator_graph_iff (x f : Lp ℝ 2 μ) :
    (∃ hx : x ∈ operatorDomain Γ h pr e ep sm hg A, laplace Γ h pr e ep sm hg A ⟨x,hx⟩ = f) ↔
      Represents Γ h pr e ep sm hg A x f := by
  rw [represents_iff_native Γ h pr e ep sm hg A]
  constructor
  · rintro ⟨hx,hf⟩
    exact ⟨hx,(laplace_intertwine Γ h pr e ep sm hg A ⟨x,hx⟩).symm.trans (congrArg U hf)⟩
  · rintro ⟨hx,hf⟩
    refine ⟨hx,(U).injective ?_⟩
    exact (laplace_intertwine Γ h pr e ep sm hg A ⟨x,hx⟩).trans hf

theorem domain_iff_weak (x : Lp ℝ 2 μ) : x ∈ operatorDomain Γ h pr e ep sm hg A ↔
    ∃ f, Represents Γ h pr e ep sm hg A x f := by
  constructor
  · intro hx
    exact ⟨_,(operator_graph_iff Γ h pr e ep sm hg A x _).mp ⟨hx,rfl⟩⟩
  · rintro ⟨f,hf⟩
    exact ((operator_graph_iff Γ h pr e ep sm hg A x f).mpr hf).choose

def h1Lift (u : operatorDomain Γ h pr e ep sm hg A) : H :=
  (E).symm (ThinPartAmbientOperator.h1Lift A ha (domainIsometry Γ h pr e ep sm hg A u))

theorem h1Lift_value (u : operatorDomain Γ h pr e ep sm hg A) : sv (h1Lift Γ h pr e ep sm hg A u) = u.val := by
  apply (U).injective
  rw [← value_pull Γ h pr e ep sm hg A]
  change ThinPartAmbientScalarH1.value A ha (E ((E).symm _)) = _
  rw [LinearEquiv.apply_symm_apply,ThinPartAmbientOperator.h1Lift_value,domainIsometry_value]

theorem laplace_weak (u : operatorDomain Γ h pr e ep sm hg A) (v : H) :
    dirichlet Γ h pr e ep sm hg A (h1Lift Γ h pr e ep sm hg A u) v =
      inner ℝ (laplace Γ h pr e ep sm hg A u) (sv v) := by
  rw [dirichlet_pull Γ h pr e ep sm hg A]
  change ThinPartAmbientResolvent.dirichlet A ha (E ((E).symm _)) (E v) = _
  rw [LinearEquiv.apply_symm_apply,ThinPartAmbientOperator.laplace_weak,value_pull Γ h pr e ep sm hg A,
    ← laplace_intertwine Γ h pr e ep sm hg A,(U).inner_map_map]

theorem laplace_nonneg (u : operatorDomain Γ h pr e ep sm hg A) :
    0 ≤ inner ℝ (laplace Γ h pr e ep sm hg A u) u.val := by
  rw [← (U).inner_map_map,laplace_intertwine Γ h pr e ep sm hg A]
  exact ThinPartAmbientOperator.laplace_nonneg A ha (domainIsometry Γ h pr e ep sm hg A u)

theorem graph_norm_square (u : operatorDomain Γ h pr e ep sm hg A) :
    ‖u.val‖^2 + ‖laplace Γ h pr e ep sm hg A u‖^2 =
      ‖(domainIsometry Γ h pr e ep sm hg A u).val‖^2 +
        ‖ThinPartAmbientOperator.laplace A ha (domainIsometry Γ h pr e ep sm hg A u)‖^2 := by
  rw [domainIsometry_value,← laplace_intertwine Γ h pr e ep sm hg A,(U).norm_map,(U).norm_map]

/-- Source unit-shift inverse on all source L2 loads. -/
def resolvent : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  (U).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((ThinPartAmbientResolvent.resolvent A ha).comp (U).toContinuousLinearEquiv.toContinuousLinearMap)

theorem resolvent_intertwine (f : Lp ℝ 2 μ) :
    U (resolvent Γ h pr e ep sm hg A f) = ThinPartAmbientResolvent.resolvent A ha (U f) :=
  (U).apply_symm_apply _

/-- Full source H1 shifted weak solution for every source L2 load. -/
def solve : Lp ℝ 2 μ →L[ℝ] H :=
  (ThinPartSourceH1.h1Isometry Γ h pr e ep sm hg A).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((ThinPartAmbientResolvent.solve A ha).comp (U).toContinuousLinearEquiv.toContinuousLinearMap)

theorem solve_intertwine (f : Lp ℝ 2 μ) : E (solve Γ h pr e ep sm hg A f) = ThinPartAmbientResolvent.solve A ha (U f) :=
  (E).apply_symm_apply _

theorem resolvent_value (f : Lp ℝ 2 μ) : resolvent Γ h pr e ep sm hg A f = sv (solve Γ h pr e ep sm hg A f) := by
  apply (U).injective
  rw [resolvent_intertwine Γ h pr e ep sm hg A,← value_pull Γ h pr e ep sm hg A,
    solve_intertwine Γ h pr e ep sm hg A,ThinPartAmbientResolvent.resolvent_apply]

def shiftedElement (f : Lp ℝ 2 μ) : operatorDomain Γ h pr e ep sm hg A :=
  ⟨resolvent Γ h pr e ep sm hg A f,by
    change U (resolvent Γ h pr e ep sm hg A f) ∈ ThinPartAmbientOperator.operatorDomain A ha
    rw [resolvent_intertwine Γ h pr e ep sm hg A]
    exact (ThinPartAmbientOperator.rangeEquiv A ha (U f)).property⟩

theorem shifted_inverse (f : Lp ℝ 2 μ) :
    laplace Γ h pr e ep sm hg A (shiftedElement Γ h pr e ep sm hg A f) + resolvent Γ h pr e ep sm hg A f = f := by
  have hd : domainIsometry Γ h pr e ep sm hg A (shiftedElement Γ h pr e ep sm hg A f) =
      ThinPartAmbientOperator.rangeEquiv A ha (U f) :=
    Subtype.ext (resolvent_intertwine Γ h pr e ep sm hg A f)
  apply (U).injective
  rw [map_add,laplace_intertwine Γ h pr e ep sm hg A,hd,resolvent_intertwine Γ h pr e ep sm hg A]
  exact ThinPartAmbientOperator.shifted_inverse A ha (U f)

theorem resolvent_shifted (u : operatorDomain Γ h pr e ep sm hg A) :
    resolvent Γ h pr e ep sm hg A (laplace Γ h pr e ep sm hg A u + u.val) = u.val := by
  apply (U).injective
  rw [resolvent_intertwine Γ h pr e ep sm hg A,map_add,laplace_intertwine Γ h pr e ep sm hg A]
  exact ThinPartAmbientOperator.resolvent_shifted A ha (domainIsometry Γ h pr e ep sm hg A u)

theorem resolvent_symmetric (f g : Lp ℝ 2 μ) :
    inner ℝ (resolvent Γ h pr e ep sm hg A f) g = inner ℝ f (resolvent Γ h pr e ep sm hg A g) := by
  rw [← (U).inner_map_map (resolvent Γ h pr e ep sm hg A f) g,
    ← (U).inner_map_map f (resolvent Γ h pr e ep sm hg A g),
    resolvent_intertwine Γ h pr e ep sm hg A,resolvent_intertwine Γ h pr e ep sm hg A]
  exact ThinPartAmbientResolvent.resolvent_symmetric A ha (U f) (U g)

theorem operatorDomain_dense : Dense (operatorDomain Γ h pr e ep sm hg A : Set (Lp ℝ 2 μ)) := by
  exact ((U).toContinuousLinearEquiv.toHomeomorph.isOpenQuotientMap.dense_preimage_iff).mpr
    (ThinPartAmbientOperator.operatorDomain_dense A ha)

theorem laplace_formalAdjoint : (laplace Γ h pr e ep sm hg A).IsFormalAdjoint (laplace Γ h pr e ep sm hg A) := by
  intro u v
  rw [← (U).inner_map_map (laplace Γ h pr e ep sm hg A u) v.val,
    ← (U).inner_map_map u.val (laplace Γ h pr e ep sm hg A v),
    laplace_intertwine Γ h pr e ep sm hg A,laplace_intertwine Γ h pr e ep sm hg A]
  exact ThinPartAmbientOperator.laplace_formalAdjoint A ha
    (domainIsometry Γ h pr e ep sm hg A u) (domainIsometry Γ h pr e ep sm hg A v)

theorem laplace_shifted (f : Lp ℝ 2 μ) :
    laplace Γ h pr e ep sm hg A (shiftedElement Γ h pr e ep sm hg A f) = f-resolvent Γ h pr e ep sm hg A f := by
  have hh := shifted_inverse Γ h pr e ep sm hg A f
  exact eq_sub_iff_add_eq.mpr hh

theorem adjoint_resolvent (y : (laplace Γ h pr e ep sm hg A).adjoint.domain) :
    resolvent Γ h pr e ep sm hg A ((laplace Γ h pr e ep sm hg A).adjoint y + y.val) = y.val := by
  apply ext_inner_right ℝ
  intro f
  have he := LinearPMap.adjoint_isFormalAdjoint (T := laplace Γ h pr e ep sm hg A) (operatorDomain_dense Γ h pr e ep sm hg A) y (shiftedElement Γ h pr e ep sm hg A f)
  rw [laplace_shifted Γ h pr e ep sm hg A] at he
  change inner ℝ ((laplace Γ h pr e ep sm hg A).adjoint y) (resolvent Γ h pr e ep sm hg A f) =
    inner ℝ y.val (f-resolvent Γ h pr e ep sm hg A f) at he
  rw [inner_sub_right] at he
  rw [map_add,inner_add_left,resolvent_symmetric Γ h pr e ep sm hg A,resolvent_symmetric Γ h pr e ep sm hg A]
  linarith

theorem adjoint_domain : (laplace Γ h pr e ep sm hg A).adjoint.domain = (laplace Γ h pr e ep sm hg A).domain := by
  apply le_antisymm
  · intro y hy
    have hh := adjoint_resolvent Γ h pr e ep sm hg A ⟨y,hy⟩
    have hd := (shiftedElement Γ h pr e ep sm hg A ((laplace Γ h pr e ep sm hg A).adjoint ⟨y,hy⟩+y)).property
    change resolvent Γ h pr e ep sm hg A ((laplace Γ h pr e ep sm hg A).adjoint ⟨y,hy⟩+y) ∈ operatorDomain Γ h pr e ep sm hg A at hd
    rw [hh] at hd
    exact hd
  · exact (LinearPMap.IsFormalAdjoint.le_adjoint (T := laplace Γ h pr e ep sm hg A) (S := laplace Γ h pr e ep sm hg A) (operatorDomain_dense Γ h pr e ep sm hg A)
      (laplace_formalAdjoint Γ h pr e ep sm hg A)).1

theorem laplace_selfAdjoint : IsSelfAdjoint (laplace Γ h pr e ep sm hg A) := by
  apply (LinearPMap.isSelfAdjoint_def (A := laplace Γ h pr e ep sm hg A)).mpr
  apply LinearPMap.ext (f := (laplace Γ h pr e ep sm hg A).adjoint) (g := laplace Γ h pr e ep sm hg A) (adjoint_domain Γ h pr e ep sm hg A)
  intro x hx hy
  apply LinearPMap.adjoint_apply_eq (T := laplace Γ h pr e ep sm hg A) (operatorDomain_dense Γ h pr e ep sm hg A)
  intro v
  exact laplace_formalAdjoint Γ h pr e ep sm hg A ⟨x,hy⟩ v

theorem laplace_closed : (laplace Γ h pr e ep sm hg A).IsClosed :=
  (laplace_selfAdjoint Γ h pr e ep sm hg A).isClosed

/-- Entire source Laplace eigenspaces retain all stronger-domain conditions and exact equations. -/
def eigenspace (lambda : ℝ) : Submodule ℝ (Lp ℝ 2 μ) :=
  (ThinPartAmbientEigenspaces.eigenspace A ha lambda).comap (U).toLinearEquiv.toLinearMap

theorem eigenspace_iff (lambda : ℝ) (x : Lp ℝ 2 μ) :
    x ∈ eigenspace Γ h pr e ep sm hg A lambda ↔
      ∃ hx : x ∈ operatorDomain Γ h pr e ep sm hg A, laplace Γ h pr e ep sm hg A ⟨x,hx⟩ = lambda • x := by
  change U x ∈ ThinPartAmbientEigenspaces.eigenspace A ha lambda ↔ _
  rw [ThinPartAmbientEigenspaces.eigenspace_iff]
  constructor
  · rintro ⟨hx,he⟩
    refine ⟨hx,(U).injective ?_⟩
    rw [laplace_intertwine Γ h pr e ep sm hg A,map_smul]
    exact he
  · rintro ⟨hx,he⟩
    refine ⟨hx,?_⟩
    exact (laplace_intertwine Γ h pr e ep sm hg A ⟨x,hx⟩).symm.trans
      ((congrArg U he).trans (map_smul U lambda x))

def eigenspaceIsometry (lambda : ℝ) : eigenspace Γ h pr e ep sm hg A lambda ≃ₗᵢ[ℝ]
    ThinPartAmbientEigenspaces.eigenspace A ha lambda :=
  { toLinearEquiv := {
      toFun := fun u => ⟨U u.val,u.property⟩
      invFun := fun v => ⟨(U).symm v.val,by
        change U ((U).symm v.val) ∈ ThinPartAmbientEigenspaces.eigenspace A ha lambda
        rw [LinearIsometryEquiv.apply_symm_apply]; exact v.property⟩
      left_inv := fun u => Subtype.ext ((U).symm_apply_apply u.val)
      right_inv := fun v => Subtype.ext ((U).apply_symm_apply v.val)
      map_add' := fun u v => Subtype.ext (map_add U u.val v.val)
      map_smul' := fun r u => Subtype.ext (map_smul U r u.val) }
    norm_map' := fun u => (U).norm_map u.val }

theorem eigenspaceIsometry_value (lambda : ℝ) (f : eigenspace Γ h pr e ep sm hg A lambda) :
    (eigenspaceIsometry Γ h pr e ep sm hg A lambda f).val = U f.val := rfl

theorem multiplicity_eq (lambda : ℝ) : Module.finrank ℝ (eigenspace Γ h pr e ep sm hg A lambda) =
    Module.finrank ℝ (ThinPartAmbientEigenspaces.eigenspace A ha lambda) :=
  (eigenspaceIsometry Γ h pr e ep sm hg A lambda).toLinearEquiv.finrank_eq

theorem compact_eigenspace_finite [CompactSpace M] (lambda : ℝ) :
    FiniteDimensional ℝ (eigenspace Γ h pr e ep sm hg A lambda) := by
  letI : CompactSpace (Ambient Γ) := e.symm.compactSpace
  letI := ThinPartUniformizingAction.finite_volume Γ h ha
  letI := ThinPartAmbientEigenspaces.eigenspace_finite A ha lambda
  exact Module.Finite.equiv (eigenspaceIsometry Γ h pr e ep sm hg A lambda).toLinearEquiv.symm

/-- A positive full source eigenvector, from genuine attained compact-source spectral data. -/
theorem compact_nonzero_eigen [CompactSpace M] : ∃ lambda : ℝ, 0 < lambda ∧
    ∃ f : Lp ℝ 2 μ, f ≠ 0 ∧ f ∈ eigenspace Γ h pr e ep sm hg A lambda := by
  letI : CompactSpace (Ambient Γ) := e.symm.compactSpace
  letI := ThinPartUniformizingAction.finite_volume Γ h ha
  obtain ⟨v,hv,he⟩ := ThinPartAmbientEigenspaces.firstValue_attained A ha
  refine ⟨_,ThinPartAmbientEigenspaces.firstValue_pos A ha,(U).symm v,?_,?_⟩
  · intro hz
    exact hv ((U).symm.injective (hz.trans (map_zero (U).symm).symm))
  · change U ((U).symm v) ∈ ThinPartAmbientEigenspaces.eigenspace A ha _
    rwa [LinearIsometryEquiv.apply_symm_apply]

omit ep sm hg in
/-- A genuine noncompact cyclic source has a nonzero actual stronger-domain value. -/
theorem genuine_cyclic_domain :
    let Γ := periodGroup 1
    let h := cyclic_localDisjoint 1
    let hc := ThinPartIsometryAnalytic.groups_analytic Γ
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h hc
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h hc
    letI := ThinPartAmbientLengthMetric.emetric Γ h hc
    let sm := ThinPartSmoothSource.projection_local_diffeomorph Γ h
    let hg := ThinPartAmbientMetric.installed_projection_inner Γ h hc
    let A := ThinPartAmbientL2.canonicalCover Γ h
    ∃ u : operatorDomain Γ h (ambientProjection Γ) (Homeomorph.refl (Ambient Γ)) (fun _ => rfl) sm hg A,
      u.val ≠ 0 := by
  dsimp only
  let Γ := periodGroup 1
  let h := cyclic_localDisjoint 1
  let hc := ThinPartIsometryAnalytic.groups_analytic Γ
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h hc
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h hc
  letI := ThinPartAmbientLengthMetric.emetric Γ h hc
  let sm := ThinPartSmoothSource.projection_local_diffeomorph Γ h
  let hg := ThinPartAmbientMetric.installed_projection_inner Γ h hc
  let A := ThinPartAmbientL2.canonicalCover Γ h
  obtain ⟨v,hv⟩ := ThinPartAmbientOperator.genuine_cyclic_domain
  let F := domainIsometry Γ h (ambientProjection Γ) (Homeomorph.refl (Ambient Γ)) (fun _ => rfl) sm hg A
  refine ⟨F.symm v,?_⟩
  intro hz
  apply hv
  have hh := congrArg (fun x : Lp ℝ 2 (ThinPartSourceVolume.metricVolume Γ h (Homeomorph.refl (Ambient Γ))) =>
    ThinPartSourceVolume.scalarL2Equiv Γ h (ambientProjection Γ) (Homeomorph.refl (Ambient Γ)) (fun _ => rfl) sm hg x) hz
  rw [map_zero] at hh
  change (F (F.symm v)).val = 0 at hh
  rwa [LinearIsometryEquiv.apply_symm_apply] at hh

end Bolza.ThinPartSourceOperator
