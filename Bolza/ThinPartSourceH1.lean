/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartSourceTests

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartSourceH1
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
local notation "L" => ThinPartSourceVolume.scalarL2Equiv Γ h pr e ep sm hg

/-- The original source's full integration-by-parts condition, including both actual integrability terms. -/
def WeakIdentity (u : Lp ℝ 2 μ) (V : M → Plane) : Prop :=
  ∀ X : ThinPartSourceTests.TestField M,
    Integrable (fun y => u y * ThinPartSourceTests.divergence Γ pr e X.field y) μ ∧
    Integrable (fun y => @inner ℝ (TangentSpace P y) _ (V y) (X.field y)) μ ∧
    (∫ y, u y * ThinPartSourceTests.divergence Γ pr e X.field y ∂μ) =
      -(∫ y, @inner ℝ (TangentSpace P y) _ (V y) (X.field y) ∂μ)

/-- Independent original-source weak gradient: actual Borel section, square energy and every compact C1 test. -/
def IsWeakGradient (u : Lp ℝ 2 μ) (V : M → Plane) : Prop :=
  (@Measurable M (TangentBundle P M) inferInstance (borel _)
    (fun y => (⟨y,V y⟩ : TangentBundle P M))) ∧
  Integrable (fun y => @norm (TangentSpace P y) _ (V y)^2) μ ∧
  WeakIdentity Γ h pr e u V

/-- Actual native full compact-test identities, without a chosen gradient representative. -/
def NativeIdentity (u : ThinPartAmbientWeakGraph.Scalar Γ h) (V : Ambient Γ → Plane) : Prop := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  exact ∀ X : ThinPartAmbientWeakTests.TestField Γ h ha,
    Integrable (fun q => u q * ThinPartAmbientDivergence.divergence Γ h X.field q) ν ∧
    Integrable (fun q => @inner ℝ (TangentSpace P q) _ (V q) (X.field q)) ν ∧
    (∫ q, u q * ThinPartAmbientDivergence.divergence Γ h X.field q ∂ν) =
      -(∫ q, @inner ℝ (TangentSpace P q) _ (V q) (X.field q) ∂ν)

include ep sm hg

theorem inverse_integral (f : Ambient Γ → ℝ) (hf : AEStronglyMeasurable f ν) :
    (∫ y, f (e.symm y) ∂μ) = ∫ q, f q ∂ν := by
  have hp := ThinPartSourceVolume.inverse_measurePreserving Γ h pr e ep sm hg
  rw [← hp.map_eq] at hf ⊢
  exact (integral_map hp.aemeasurable hf).symm

/-- All original-source tests and both integrability terms pull to the native manifold. -/
theorem weak_pull (u : Lp ℝ 2 μ) (V : M → Plane)
    (hw : WeakIdentity Γ h pr e u V) :
    NativeIdentity Γ h (L u) (ThinPartSourceTests.pullback Γ h e V) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  intro X
  let Y := ThinPartSourceTests.pushforwardTest Γ h pr e ep sm X
  have hI := (hw Y).1
  have hJ := (hw Y).2.1
  have hd (q : Ambient Γ) : ThinPartSourceTests.divergence Γ pr e Y.field (e q) =
      ThinPartAmbientDivergence.divergence Γ h X.field q := by
    change ThinPartSourceTests.divergence Γ pr e (ThinPartSourceTests.pushforward Γ h e X.field) (e q) = _
    rw [ThinPartSourceTests.divergence_pushforward Γ h pr e ep sm,e.symm_apply_apply]
  have hv : (fun q => L u q * ThinPartAmbientDivergence.divergence Γ h X.field q) =ᵐ[ν]
      (fun q => u (e q) * ThinPartSourceTests.divergence Γ pr e Y.field (e q)) := by
    filter_upwards [ThinPartSourceVolume.scalarPull_ae Γ h pr e ep sm hg u] with q hq
    change ThinPartSourceVolume.scalarPull Γ h pr e ep sm hg u q * _ = _
    rw [hq,hd]
  have hi : (fun q => @inner ℝ (TangentSpace P q) _ (ThinPartSourceTests.pullback Γ h e V q) (X.field q)) =
      fun q => @inner ℝ (TangentSpace P (e q)) _ (V (e q)) (Y.field (e q)) := by
    funext q
    have hh := ThinPartSourceTests.pullback_inner Γ h pr e ep sm hg V Y.field q
    change @inner ℝ (TangentSpace P q) _ (ThinPartSourceTests.pullback Γ h e V q)
      (ThinPartSourceTests.pullback Γ h e (ThinPartSourceTests.pushforward Γ h e X.field) q) = _ at hh
    rw [ThinPartSourceTests.pullback_pushforward Γ h pr e ep sm] at hh
    exact hh
  have hp := ThinPartSourceVolume.measurePreserving Γ h pr e ep sm hg
  refine ⟨((hp.integrable_comp hI.aestronglyMeasurable).mpr hI).congr hv.symm,?_,?_⟩
  · rw [hi]
    exact (hp.integrable_comp hJ.aestronglyMeasurable).mpr hJ
  · calc
      _ = ∫ q, u (e q) * ThinPartSourceTests.divergence Γ pr e Y.field (e q) ∂ν := integral_congr_ae hv
      _ = ∫ y, u y * ThinPartSourceTests.divergence Γ pr e Y.field y ∂μ :=
        ThinPartSourceVolume.forward_integral Γ h pr e ep sm hg _ hI.aestronglyMeasurable
      _ = -(∫ y, @inner ℝ (TangentSpace P y) _ (V y) (Y.field y) ∂μ) := (hw Y).2.2
      _ = -(∫ q, @inner ℝ (TangentSpace P (e q)) _ (V (e q)) (Y.field (e q)) ∂ν) :=
        congrArg Neg.neg (ThinPartSourceVolume.forward_integral Γ h pr e ep sm hg _ hJ.aestronglyMeasurable).symm
      _ = _ := by rw [hi]

/-- All native tests give genuine original-source weak identities, including both integrability terms. -/
theorem weak_push (u : ThinPartAmbientWeakGraph.Scalar Γ h) (V : Ambient Γ → Plane)
    (hw : NativeIdentity Γ h u V) :
    WeakIdentity Γ h pr e ((L).symm u) (ThinPartSourceTests.pushforward Γ h e V) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  intro X
  let Y := ThinPartSourceTests.pullbackTest Γ h pr e ep sm X
  have hI := (hw Y).1
  have hJ := (hw Y).2.1
  have hd (y : M) : ThinPartSourceTests.divergence Γ pr e X.field y =
      ThinPartAmbientDivergence.divergence Γ h Y.field (e.symm y) := by
    exact congrFun (ThinPartSourceTests.divergence_formula Γ h pr e ep sm X.field) y
  have hv : (fun y => (L).symm u y * ThinPartSourceTests.divergence Γ pr e X.field y) =ᵐ[μ]
      (fun y => u (e.symm y) * ThinPartAmbientDivergence.divergence Γ h Y.field (e.symm y)) := by
    filter_upwards [ThinPartSourceVolume.scalarPush_ae Γ h pr e ep sm hg u] with y hy
    change ThinPartSourceVolume.scalarPush Γ h pr e ep sm hg u y * _ = _
    rw [hy,hd]
  have hi : (fun y => @inner ℝ (TangentSpace P y) _ (ThinPartSourceTests.pushforward Γ h e V y) (X.field y)) =
      fun y => @inner ℝ (TangentSpace P (e.symm y)) _ (V (e.symm y)) (Y.field (e.symm y)) := by
    funext y
    have hh := ThinPartSourceTests.pullback_inner Γ h pr e ep sm hg (ThinPartSourceTests.pushforward Γ h e V) X.field (e.symm y)
    rw [ThinPartSourceTests.pullback_pushforward Γ h pr e ep sm,e.apply_symm_apply] at hh
    exact hh.symm
  have hp := ThinPartSourceVolume.inverse_measurePreserving Γ h pr e ep sm hg
  refine ⟨((hp.integrable_comp hI.aestronglyMeasurable).mpr hI).congr hv.symm,?_,?_⟩
  · rw [hi]
    exact (hp.integrable_comp hJ.aestronglyMeasurable).mpr hJ
  · calc
      _ = ∫ y, u (e.symm y) * ThinPartAmbientDivergence.divergence Γ h Y.field (e.symm y) ∂μ := integral_congr_ae hv
      _ = ∫ q, u q * ThinPartAmbientDivergence.divergence Γ h Y.field q ∂ν :=
        inverse_integral Γ h pr e ep sm hg _ hI.aestronglyMeasurable
      _ = -(∫ q, @inner ℝ (TangentSpace P q) _ (V q) (Y.field q) ∂ν) := (hw Y).2.2
      _ = -(∫ y, @inner ℝ (TangentSpace P (e.symm y)) _ (V (e.symm y)) (Y.field (e.symm y)) ∂μ) :=
        congrArg Neg.neg (inverse_integral Γ h pr e ep sm hg _ hJ.aestronglyMeasurable).symm
      _ = _ := by rw [hi]

variable (A : ThinPartAmbientL2.Cover Γ h)

/-- Both full admission directions follow from actual test, field, scalar and Gram-volume laws. -/
theorem domain_iff (u : Lp ℝ 2 μ) :
    (∃ V, IsWeakGradient Γ h pr e u V) ↔ L u ∈ ThinPartAmbientWeakGraph.valueDomain A ha := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  constructor
  · rintro ⟨V,hV,hE,hw⟩
    exact (ThinPartAmbientWeakGraph.valueDomain_iff_manifold A ha _).mpr
      ⟨ThinPartSourceTests.pullback Γ h e V,ThinPartSourceTests.pullback_measurable Γ h pr e ep sm V hV,
        (ThinPartSourceTests.pullback_energy Γ h pr e ep sm hg V hE).1,weak_pull Γ h pr e ep sm hg u V hw⟩
  · intro hu
    obtain ⟨V,hV,hE,hw⟩ := (ThinPartAmbientWeakGraph.valueDomain_iff_manifold A ha _).mp hu
    refine ⟨ThinPartSourceTests.pushforward Γ h e V,ThinPartSourceTests.pushforward_measurable Γ h pr e ep sm V hV,
      (ThinPartSourceTests.pushforward_energy Γ h pr e ep sm hg V hE).1,?_⟩
    have hh := weak_push Γ h pr e ep sm hg (L u) V hw
    rw [LinearIsometryEquiv.symm_apply_apply] at hh
    exact hh

/-- After full-domain equivalence has been proved, its algebra is the derived preimage submodule. -/
def valueDomain : Submodule ℝ (Lp ℝ 2 μ) :=
  (ThinPartAmbientWeakGraph.valueDomain A ha).comap (L).toLinearEquiv.toLinearMap

theorem mem_valueDomain_iff (u : Lp ℝ 2 μ) :
    u ∈ valueDomain Γ h pr e ep sm hg A ↔ ∃ V, IsWeakGradient Γ h pr e u V :=
  (domain_iff Γ h pr e ep sm hg A u).symm

/-- The original-source scalar domain receives its graph topology, rather than the inherited L2 topology. -/
def ScalarH1 : Type _ := ↥(valueDomain Γ h pr e ep sm hg A)

def scalarAddCommGroup : AddCommGroup (ScalarH1 Γ h pr e ep sm hg A) :=
  inferInstanceAs (AddCommGroup (valueDomain Γ h pr e ep sm hg A))
attribute [instance] scalarAddCommGroup

def scalarModule : Module ℝ (ScalarH1 Γ h pr e ep sm hg A) :=
  inferInstanceAs (Module ℝ (valueDomain Γ h pr e ep sm hg A))
attribute [instance] scalarModule

/-- This equivalence follows from the independent full-test domain theorem above. -/
def h1Equiv : ScalarH1 Γ h pr e ep sm hg A ≃ₗ[ℝ] ThinPartAmbientScalarH1.ScalarH1 A ha where
  toFun u := ⟨L u.val,u.property⟩
  invFun v := ⟨(L).symm v.val,by change L ((L).symm v.val) ∈ ThinPartAmbientWeakGraph.valueDomain A ha; rw [LinearIsometryEquiv.apply_symm_apply]; exact v.property⟩
  left_inv u := Subtype.ext ((L).symm_apply_apply u.val)
  right_inv v := Subtype.ext ((L).apply_symm_apply v.val)
  map_add' u v := Subtype.ext (map_add L u.val v.val)
  map_smul' r u := Subtype.ext (map_smul L r u.val)

def scalarNormedGroup : NormedAddCommGroup (ScalarH1 Γ h pr e ep sm hg A) := by
  letI := ThinPartAmbientScalarH1.scalarNormedGroup A ha
  exact NormedAddCommGroup.induced _ _ (h1Equiv Γ h pr e ep sm hg A) (h1Equiv Γ h pr e ep sm hg A).injective

def scalarNormedSpace :
    letI := scalarNormedGroup Γ h pr e ep sm hg A
    NormedSpace ℝ (ScalarH1 Γ h pr e ep sm hg A) := by
  letI := ThinPartAmbientScalarH1.scalarNormedGroup A ha
  letI := ThinPartAmbientScalarH1.scalarNormedSpace A ha
  letI := scalarNormedGroup Γ h pr e ep sm hg A
  exact NormedSpace.induced ℝ _ _ (h1Equiv Γ h pr e ep sm hg A)

def scalarInnerProduct :
    letI := scalarNormedGroup Γ h pr e ep sm hg A
    InnerProductSpace ℝ (ScalarH1 Γ h pr e ep sm hg A) := by
  letI := ThinPartAmbientScalarH1.scalarNormedGroup A ha
  letI := ThinPartAmbientScalarH1.scalarInnerProduct A ha
  letI := scalarNormedGroup Γ h pr e ep sm hg A
  exact InnerProductSpace.induced (h1Equiv Γ h pr e ep sm hg A)

def h1Isometry :
    letI := ThinPartAmbientScalarH1.scalarNormedGroup A ha
    letI := ThinPartAmbientScalarH1.scalarNormedSpace A ha
    letI := scalarNormedGroup Γ h pr e ep sm hg A
    letI := scalarNormedSpace Γ h pr e ep sm hg A
    ScalarH1 Γ h pr e ep sm hg A ≃ₗᵢ[ℝ] ThinPartAmbientScalarH1.ScalarH1 A ha := by
  letI := ThinPartAmbientScalarH1.scalarNormedGroup A ha
  letI := ThinPartAmbientScalarH1.scalarNormedSpace A ha
  letI := scalarNormedGroup Γ h pr e ep sm hg A
  letI := scalarNormedSpace Γ h pr e ep sm hg A
  exact { h1Equiv Γ h pr e ep sm hg A with norm_map' := fun _ => rfl }

theorem scalar_complete :
    letI := scalarNormedGroup Γ h pr e ep sm hg A
    CompleteSpace (ScalarH1 Γ h pr e ep sm hg A) := by
  letI := ThinPartAmbientScalarH1.scalarNormedGroup A ha
  letI := ThinPartAmbientScalarH1.scalarNormedSpace A ha
  letI := ThinPartAmbientScalarH1.scalar_complete A ha
  letI := scalarNormedGroup Γ h pr e ep sm hg A
  letI := scalarNormedSpace Γ h pr e ep sm hg A
  exact (h1Isometry Γ h pr e ep sm hg A).toIsometryEquiv.completeSpace

def value (u : ScalarH1 Γ h pr e ep sm hg A) : Lp ℝ 2 μ := u.val

def gradient (u : ScalarH1 Γ h pr e ep sm hg A) : M → Plane :=
  ThinPartSourceTests.pushforward Γ h e
    (ThinPartAmbientScalarH1.gradient A ha (h1Equiv Γ h pr e ep sm hg A u))

/-- The selected source gradient satisfies its independent full original-source weak condition. -/
theorem gradient_spec (u : ScalarH1 Γ h pr e ep sm hg A) :
    IsWeakGradient Γ h pr e (value Γ h pr e ep sm hg A u) (gradient Γ h pr e ep sm hg A u) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  let v := h1Equiv Γ h pr e ep sm hg A u
  let s := (ThinPartAmbientScalarH1.scalarH1Equiv A ha).symm v
  have hw : NativeIdentity Γ h (ThinPartAmbientScalarH1.value A ha v) (ThinPartAmbientScalarH1.gradient A ha v) := by
    intro X
    have hv := ThinPartAmbientScalarH1.value_graph A ha v
    refine ⟨?_,ThinPartAmbientWeakGraph.pairing_integrable A ha s X,?_⟩
    · rw [← hv]
      exact ThinPartAmbientWeakGraph.value_product_integrable ha s X
    · rw [← hv]
      exact (ThinPartAmbientWeakGraph.weakGraph_iff_manifold A ha s).mp s.property X
  refine ⟨ThinPartSourceTests.pushforward_measurable Γ h pr e ep sm _ (ThinPartAmbientWeakGraph.gradient_measurable A ha s),
    (ThinPartSourceTests.pushforward_energy Γ h pr e ep sm hg _ (ThinPartAmbientWeakGraph.gradient_energy A ha s).1).1,?_⟩
  have hh := weak_push Γ h pr e ep sm hg _ _ hw
  change WeakIdentity Γ h pr e ((L).symm (L u.val)) (gradient Γ h pr e ep sm hg A u) at hh
  rw [LinearIsometryEquiv.symm_apply_apply] at hh
  exact hh

/-- Actual source H1 norm is source L2 mass plus original installed gradient energy. -/
theorem scalar_norm_energy (u : ScalarH1 Γ h pr e ep sm hg A) :
    letI := scalarNormedGroup Γ h pr e ep sm hg A
    ‖u‖^2 = ‖value Γ h pr e ep sm hg A u‖^2 +
      ∫ y, @norm (TangentSpace P y) _ (gradient Γ h pr e ep sm hg A u y)^2 ∂μ := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  letI := ThinPartAmbientScalarH1.scalarNormedGroup A ha
  letI := scalarNormedGroup Γ h pr e ep sm hg A
  have hh := ThinPartAmbientScalarH1.scalar_norm_energy A ha (h1Equiv Γ h pr e ep sm hg A u)
  have he := (ThinPartSourceTests.pushforward_energy Γ h pr e ep sm hg _
    (ThinPartAmbientWeakGraph.gradient_energy A ha ((ThinPartAmbientScalarH1.scalarH1Equiv A ha).symm
      (h1Equiv Γ h pr e ep sm hg A u))).1).2
  change ‖h1Equiv Γ h pr e ep sm hg A u‖^2 = _
  rw [hh,← he]
  have hn := (L).norm_map u.val
  change ‖L u.val‖^2 + _ = ‖u.val‖^2 + _
  rw [hn]
  rfl

/-- Every competing original-source weak gradient agrees with the selected one almost everywhere. -/
theorem field_unique (u : ScalarH1 Γ h pr e ep sm hg A) (V : M → Plane)
    (hV : IsWeakGradient Γ h pr e (value Γ h pr e ep sm hg A u) V) :
    ∀ᵐ y ∂μ, gradient Γ h pr e ep sm hg A u y = V y := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  have hw := weak_pull Γ h pr e ep sm hg _ V hV.2.2
  have hu := ThinPartAmbientScalarH1.field_unique A ha (h1Equiv Γ h pr e ep sm hg A u)
    (ThinPartSourceTests.pullback Γ h e V)
    (ThinPartSourceTests.pullback_measurable Γ h pr e ep sm V hV.1)
    (ThinPartSourceTests.pullback_energy Γ h pr e ep sm hg V hV.2.1).1 (fun X => (hw X).2.2)
  have hy := (ThinPartSourceVolume.inverse_measurePreserving Γ h pr e ep sm hg).quasiMeasurePreserving.ae hu
  filter_upwards [hy] with y hyy
  change ThinPartSourceTests.pushforward Γ h e _ y = V y
  rw [ThinPartSourceTests.pushforward_formula Γ h pr e ep sm,hyy]
  have hh := congrFun (ThinPartSourceTests.pushforward_pullback Γ h pr e ep sm V) y
  rw [ThinPartSourceTests.pushforward_formula Γ h pr e ep sm] at hh
  exact hh

omit ep sm hg in
/-- A genuine cyclic source has a nonzero complete weak-H1 value, with its actual original Gram measure. -/
theorem genuine_cyclic_h1 :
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
    ∃ u : ScalarH1 Γ h (ambientProjection Γ) (Homeomorph.refl (Ambient Γ)) (fun _ => rfl) sm hg A,
      u ≠ 0 := by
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
  obtain ⟨v,hv,hm⟩ := ThinPartAmbientScalarH1.genuine_cyclic_scalar
  let E := h1Equiv Γ h (ambientProjection Γ) (Homeomorph.refl (Ambient Γ)) (fun _ => rfl) sm hg A
  refine ⟨E.symm v,?_⟩
  intro hz
  exact hv (E.symm.injective (hz.trans (map_zero E.symm).symm))

end Bolza.ThinPartSourceH1
