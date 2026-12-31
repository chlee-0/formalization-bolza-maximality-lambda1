/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartFermiMetricVolume

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartFermiWeakTests
open Topology MeasureTheory Bundle
open scoped ContDiff Manifold ENNReal
open ThinPartFermi ThinPartFermiQuotient ThinPartFermiTangent
local notation "P" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)
variable (ell : ℝ) [NeZero ell]

/-- Actual coordinate components of an arbitrary tangent section. -/
def components (X : ∀ q : Space ell, TangentSpace P q) (q : Space ell) : Plane :=
  globalCoordinates ell q (X q)

theorem components_trivialization (X : ∀ q : Space ell, TangentSpace P q)
    (q0 q : Space ell) (hq : q ∈ (chartAt Plane q0).source) :
    (trivializationAt Plane (TangentSpace P : Space ell → Type) q0 ⟨q,X q⟩).2 = components ell X q := by
  have hb : q ∈ (trivializationAt Plane (TangentSpace P : Space ell → Type) q0).baseSet := hq
  rw [← Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _ hb]
  rw [ThinPartFermiRiemannian.tangent_trivialization_apply ell q0 q hq]
  exact (ThinPartFermiRiemannian.globalCoordinates_apply ell q (X q)).symm

/-- Actual section regularity derives the global component regularity; it is not an input. -/
theorem components_contMDiff (X : ∀ q : Space ell, TangentSpace P q)
    (hX : ContMDiff P (P).tangent 1 (fun q => (⟨q,X q⟩ : TangentBundle P (Space ell)))) :
    ContMDiff P P 1 (components ell X) := by
  intro q0
  have h := hX q0
  rw [contMDiffAt_section_iff] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [(chartAt Plane q0).open_source.mem_nhds (mem_chart_source Plane q0)] with q hq
  exact (components_trivialization ell X q0 q hq).symm

theorem section_eq_field (X : ∀ q : Space ell, TangentSpace P q) (q : Space ell) :
    field ell (components ell X) q = X q :=
  (globalCoordinates ell q).symm_apply_apply _

/-- Scalar tests transported by the actual cylinder homeomorphism. -/
def cylinderScalar (f : Space ell → ℝ) (p : Cylinder) : ℝ :=
  f ((cylinderHomeomorph ell (NeZero.ne ell)).symm p)

theorem parameter_cylinder (p : Plane) :
    cylinderHomeomorph ell (NeZero.ne ell) (parameter ell p) = ThinPartFermiVolume.projection p := by
  rw [parameter,cylinderHomeomorph_mk,project_lift ell (NeZero.ne ell)]

theorem scalar_lift (f : Space ell → ℝ) (p : Plane) :
    cylinderScalar ell f (ThinPartFermiVolume.projection p) = f (parameter ell p) := by
  rw [← parameter_cylinder ell p,cylinderScalar,Homeomorph.symm_apply_apply]

theorem cylinderScalar_continuous (f : Space ell → ℝ) (hf : ContMDiff P IR 1 f) :
    Continuous (cylinderScalar ell f) :=
  hf.continuous.comp (cylinderHomeomorph ell (NeZero.ne ell)).symm.continuous

theorem liftedScalar_contDiff (f : Space ell → ℝ) (hf : ContMDiff P IR 1 f) :
    ContDiff ℝ 1 (fun p => f (parameter ell p)) :=
  contMDiff_iff_contDiff.mp (hf.comp ((parameter_analytic ell).of_le (by simp)))

theorem scalar_radial_C1 (f : Space ell → ℝ) (hf : ContMDiff P IR 1 f) (theta : UnitAddCircle) :
    ContDiff ℝ 1 (fun r => cylinderScalar ell f (r,theta)) := by
  obtain ⟨t,ht⟩ := QuotientAddGroup.mk_surjective theta
  subst theta
  have he : (fun r => cylinderScalar ell f (r,(t : UnitAddCircle))) =
      fun r => f (parameter ell (r,t)) := by funext r; exact scalar_lift ell f (r,t)
  rw [he]
  exact (liftedScalar_contDiff ell f hf).comp (contDiff_id.prodMk contDiff_const)

theorem scalar_angular_C1 (f : Space ell → ℝ) (hf : ContMDiff P IR 1 f) (r : ℝ) :
    ContDiff ℝ 1 (ThinPartCollarCylinder.angularLift (cylinderScalar ell f) r) := by
  have he : ThinPartCollarCylinder.angularLift (cylinderScalar ell f) r =
      fun t => f (parameter ell (r,t)) := by funext t; exact scalar_lift ell f (r,t)
  rw [he]
  exact (liftedScalar_contDiff ell f hf).comp (contDiff_const.prodMk contDiff_id)

/-- Partial derivatives are actual Frechet derivatives of the lifted scalar function. -/
theorem scalar_radial_derivative (f : Space ell → ℝ) (hf : ContMDiff P IR 1 f) (p : Plane) :
    ThinPartCollarCylinder.radialDerivative (cylinderScalar ell f) (ThinPartFermiVolume.projection p) =
      fderiv ℝ (fun p => f (parameter ell p)) p (1,0) := by
  have h := (((liftedScalar_contDiff ell f hf).differentiable (by simp)) p).hasFDerivAt
  have hh : HasDerivAt (fun r : ℝ => (r,p.2)) (1,0) p.1 := by
    simpa using ((hasFDerivAt_id (𝕜 := ℝ) p.1).prodMk (hasFDerivAt_const (𝕜 := ℝ) p.2 p.1)).hasDerivAt
  have hd := h.comp_hasDerivAt p.1 hh
  change deriv (fun r => cylinderScalar ell f (r,(p.2 : UnitAddCircle))) p.1 = _
  have he : (fun r => cylinderScalar ell f (r,(p.2 : UnitAddCircle))) =
      fun r => f (parameter ell (r,p.2)) := by funext r; exact scalar_lift ell f (r,p.2)
  rw [he]
  exact hd.deriv

theorem scalar_angular_derivative (f : Space ell → ℝ) (hf : ContMDiff P IR 1 f) (p : Plane) :
    ThinPartCollarCylinder.angularDerivative (cylinderScalar ell f) (ThinPartFermiVolume.projection p) =
      fderiv ℝ (fun p => f (parameter ell p)) p (0,1) := by
  have h := (((liftedScalar_contDiff ell f hf).differentiable (by simp)) p).hasFDerivAt
  have hh : HasDerivAt (fun t : ℝ => (p.1,t)) (0,1) p.2 := by
    simpa using ((hasFDerivAt_const (𝕜 := ℝ) p.1 p.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) p.2)).hasDerivAt
  have hd := h.comp_hasDerivAt p.2 hh
  rw [ThinPartFermiVolume.projection,ThinPartCollarCylinder.angular_derivative_at_coe]
  have he : ThinPartCollarCylinder.angularLift (cylinderScalar ell f) p.1 =
      fun t => f (parameter ell (p.1,t)) := by funext t; exact scalar_lift ell f (p.1,t)
  rw [he]
  exact hd.deriv

theorem scalar_radial_continuous (f : Space ell → ℝ) (hf : ContMDiff P IR 1 f) :
    Continuous (ThinPartCollarCylinder.radialDerivative (cylinderScalar ell f)) := by
  apply plane_projection_openQuotient.isQuotientMap.continuous_iff.mpr
  change Continuous (fun p => ThinPartCollarCylinder.radialDerivative (cylinderScalar ell f) (ThinPartFermiVolume.projection p))
  simp_rw [scalar_radial_derivative ell f hf]
  exact ((liftedScalar_contDiff ell f hf).continuous_fderiv (by simp)).clm_apply continuous_const

theorem scalar_angular_continuous (f : Space ell → ℝ) (hf : ContMDiff P IR 1 f) :
    Continuous (ThinPartCollarCylinder.angularDerivative (cylinderScalar ell f)) := by
  apply plane_projection_openQuotient.isQuotientMap.continuous_iff.mpr
  change Continuous (fun p => ThinPartCollarCylinder.angularDerivative (cylinderScalar ell f) (ThinPartFermiVolume.projection p))
  simp_rw [scalar_angular_derivative ell f hf]
  exact ((liftedScalar_contDiff ell f hf).continuous_fderiv (by simp)).clm_apply continuous_const

theorem component_fst_contMDiff (X : ∀ q : Space ell, TangentSpace P q)
    (hX : ContMDiff P (P).tangent 1 (fun q => (⟨q,X q⟩ : TangentBundle P (Space ell)))) :
    ContMDiff P IR 1 (fun q => (components ell X q).1) :=
  (show ContDiff ℝ 1 (Prod.fst : Plane → ℝ) from contDiff_fst).contMDiff.comp (components_contMDiff ell X hX)

theorem component_snd_contMDiff (X : ∀ q : Space ell, TangentSpace P q)
    (hX : ContMDiff P (P).tangent 1 (fun q => (⟨q,X q⟩ : TangentBundle P (Space ell)))) :
    ContMDiff P IR 1 (fun q => (components ell X q).2) :=
  (show ContDiff ℝ 1 (Prod.snd : Plane → ℝ) from contDiff_snd).contMDiff.comp (components_contMDiff ell X hX)

def radialComponent (X : ∀ q : Space ell, TangentSpace P q) : Cylinder → ℝ :=
  cylinderScalar ell (fun q => (components ell X q).1)

def angularComponent (X : ∀ q : Space ell, TangentSpace P q) : Cylinder → ℝ :=
  cylinderScalar ell (fun q => (components ell X q).2)

theorem component_field (X : ∀ q : Space ell, TangentSpace P q) (q : Space ell) :
    field ell (fun z => (radialComponent ell X (cylinderHomeomorph ell (NeZero.ne ell) z),
      angularComponent ell X (cylinderHomeomorph ell (NeZero.ne ell) z))) q = X q := by
  have he : (fun z => (radialComponent ell X (cylinderHomeomorph ell (NeZero.ne ell) z),
      angularComponent ell X (cylinderHomeomorph ell (NeZero.ne ell) z))) = components ell X := by
    funext z
    simp [radialComponent,angularComponent,cylinderScalar]
  rw [he,section_eq_field]

/-- Divergence determined by the checked chart-Gram volume density, on actual tangent sections. -/
def divergence (X : ∀ q : Space ell, TangentSpace P q) (q : Space ell) : ℝ :=
  let p := cylinderHomeomorph ell (NeZero.ne ell) q
  (ThinPartCollarCylinder.radialDerivative
      (fun p => radialComponent ell X p*ThinPartCollarCylinder.jacobian ell p) p +
    ThinPartCollarCylinder.angularDerivative
      (fun p => angularComponent ell X p*ThinPartCollarCylinder.jacobian ell p) p) /
    ThinPartCollarCylinder.jacobian ell p

theorem angular_mul_jacobian (f : Cylinder → ℝ) (p : Cylinder) :
    ThinPartCollarCylinder.angularDerivative (fun p => f p*ThinPartCollarCylinder.jacobian ell p) p =
      ThinPartCollarCylinder.angularDerivative f p*ThinPartCollarCylinder.jacobian ell p := by
  rcases p with ⟨r,theta⟩
  obtain ⟨t,ht⟩ := QuotientAddGroup.mk_surjective theta
  subst theta
  rw [ThinPartCollarCylinder.angular_derivative_at_coe,ThinPartCollarCylinder.angular_derivative_at_coe]
  change deriv (fun t => ThinPartCollarCylinder.angularLift f r t*(ell*Real.cosh r)) t =
    deriv (ThinPartCollarCylinder.angularLift f r) t*(ell*Real.cosh r)
  exact deriv_mul_const_field _

theorem divergence_expansion (X : ∀ q : Space ell, TangentSpace P q)
    (hX : ContMDiff P (P).tangent 1 (fun q => (⟨q,X q⟩ : TangentBundle P (Space ell)))) (q : Space ell) :
    divergence ell X q =
      ThinPartCollarCylinder.radialDerivative (radialComponent ell X) (cylinderHomeomorph ell (NeZero.ne ell) q) +
      Real.tanh (cylinderHomeomorph ell (NeZero.ne ell) q).1*radialComponent ell X (cylinderHomeomorph ell (NeZero.ne ell) q) +
      ThinPartCollarCylinder.angularDerivative (angularComponent ell X) (cylinderHomeomorph ell (NeZero.ne ell) q) := by
  have hC : ∀ theta : UnitAddCircle, ContDiff ℝ 1 (fun r => radialComponent ell X (r,theta)) :=
    scalar_radial_C1 ell _ (component_fst_contMDiff ell X hX)
  dsimp (config := { zetaHave := true }) only [divergence]
  rw [ThinPartCollarCylinder.radialDerivative_mul_jacobian ell (radialComponent ell X) hC,
    angular_mul_jacobian]
  dsimp [ThinPartCollarCylinder.jacobian]
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp [NeZero.ne ell,ne_of_gt (Real.cosh_pos _)]
  <;> ring

/-- Actual inverse-chart differentiation recovers the divergence of the checked Gram volume. -/
theorem divergence_lift (X : ∀ q : Space ell, TangentSpace P q)
    (hX : ContMDiff P (P).tangent 1 (fun q => (⟨q,X q⟩ : TangentBundle P (Space ell)))) (p : Plane) :
    divergence ell X (parameter ell p) =
      (fderiv ℝ (fun z : Plane => (components ell X (parameter ell z)).1*(ell*Real.cosh z.1)) p (1,0)+
        fderiv ℝ (fun z : Plane => (components ell X (parameter ell z)).2*(ell*Real.cosh z.1)) p (0,1)) /
      (ell*Real.cosh p.1) := by
  let f1 : Space ell → ℝ := fun q => (components ell X q).1*(ell*Real.cosh (ThinPartFermiRiemannian.radius ell q))
  let f2 : Space ell → ℝ := fun q => (components ell X q).2*(ell*Real.cosh (ThinPartFermiRiemannian.radius ell q))
  have hJ : ContMDiff P IR 1 (fun q : Space ell => ell*Real.cosh (ThinPartFermiRiemannian.radius ell q)) :=
    contMDiff_const.mul (Real.contDiff_cosh.contMDiff.comp ((ThinPartFermiRiemannian.radius_analytic ell).of_le (by simp)))
  have h1 : ContMDiff P IR 1 f1 := (component_fst_contMDiff ell X hX).mul hJ
  have h2 : ContMDiff P IR 1 f2 := (component_snd_contMDiff ell X hX).mul hJ
  have he1 : cylinderScalar ell f1 = fun p => radialComponent ell X p*ThinPartCollarCylinder.jacobian ell p := by
    funext p; simp [cylinderScalar,f1,radialComponent,ThinPartFermiRiemannian.radius,ThinPartCollarCylinder.jacobian]
  have he2 : cylinderScalar ell f2 = fun p => angularComponent ell X p*ThinPartCollarCylinder.jacobian ell p := by
    funext p; simp [cylinderScalar,f2,angularComponent,ThinPartFermiRiemannian.radius,ThinPartCollarCylinder.jacobian]
  have hf1 : (fun z => f1 (parameter ell z)) =
      fun z : Plane => (components ell X (parameter ell z)).1*(ell*Real.cosh z.1) := by
    funext z; simp [f1,ThinPartFermiRiemannian.radius,parameter_cylinder,ThinPartFermiVolume.projection]
  have hf2 : (fun z => f2 (parameter ell z)) =
      fun z : Plane => (components ell X (parameter ell z)).2*(ell*Real.cosh z.1) := by
    funext z; simp [f2,ThinPartFermiRiemannian.radius,parameter_cylinder,ThinPartFermiVolume.projection]
  dsimp (config := { zetaHave := true }) only [divergence]
  rw [parameter_cylinder,← he1,← he2,scalar_radial_derivative ell f1 h1,
    scalar_angular_derivative ell f2 h2,hf1,hf2]
  rfl

theorem divergence_continuous (X : ∀ q : Space ell, TangentSpace P q)
    (hX : ContMDiff P (P).tangent 1 (fun q => (⟨q,X q⟩ : TangentBundle P (Space ell)))) :
    Continuous (divergence ell X) := by
  have h1 := component_fst_contMDiff ell X hX
  have h2 := component_snd_contMDiff ell X hX
  have ht : Continuous (fun p : Cylinder => Real.tanh p.1) :=
    (ThinPartFermiCovering.tanh_analytic.continuous).comp continuous_fst
  have hc : Continuous (fun p : Cylinder =>
      ThinPartCollarCylinder.radialDerivative (radialComponent ell X) p+
      Real.tanh p.1*radialComponent ell X p+
      ThinPartCollarCylinder.angularDerivative (angularComponent ell X) p) :=
    ((scalar_radial_continuous ell _ h1).add (ht.mul (cylinderScalar_continuous ell _ h1))).add
      (scalar_angular_continuous ell _ h2)
  simpa only [Function.comp_def,← divergence_expansion ell X hX] using
    hc.comp (cylinderHomeomorph ell (NeZero.ne ell)).continuous

open scoped Bundle in
/-- Every actual global C1 manifold tangent section is admitted, with no separate partial hypotheses. -/
theorem weak_manifold_pairing (hell : 0 < ell) (w : ℝ) (hw : 0 < w)
    (X : ∀ q : Space ell, TangentSpace P q)
    (hX : ContMDiff P (P).tangent 1 (fun q => (⟨q,X q⟩ : TangentBundle P (Space ell)))) :
    letI : RiemannianBundle (fun q : Space ell => TangentSpace P q) := ThinPartFermiRiemannian.bundle ell
    (∫ q, trial ell (NeZero.ne ell) w q*divergence ell X q ∂ThinPartFermiMetricVolume.metricVolume ell) =
      -(∫ q, inner ℝ (trialGradient ell w q) (X q) ∂ThinPartFermiMetricVolume.metricVolume ell) := by
  letI : RiemannianBundle (fun q : Space ell => TangentSpace P q) := ThinPartFermiRiemannian.bundle ell
  have h1 := component_fst_contMDiff ell X hX
  have h2 := component_snd_contMDiff ell X hX
  have h := ThinPartFermiMetricVolume.weak_inner_pairing ell hell w hw
    (radialComponent ell X) (angularComponent ell X)
    (cylinderScalar_continuous ell _ h1) (scalar_radial_continuous ell _ h1)
    (scalar_angular_continuous ell _ h2) (scalar_radial_C1 ell _ h1) (scalar_angular_C1 ell _ h2)
  simpa only [← divergence_expansion ell X hX,component_field] using h

/-- Both sides of the weak identity are genuine integrable expressions, not totalized integrals. -/
theorem trial_product_integrable (hell : 0 < ell) (w : ℝ) (f : Space ell → ℝ) (hf : Continuous f) :
    Integrable (fun q => trial ell (NeZero.ne ell) w q*f q) (ThinPartFermiMetricVolume.metricVolume ell) := by
  have hc : Continuous (cylinderScalar ell f) := hf.comp (cylinderHomeomorph ell (NeZero.ne ell)).symm.continuous
  have hi : Integrable (fun p => ThinPartCollarCylinder.trial w p*cylinderScalar ell f p)
      (ThinPartCollarCylinder.area ell) := by
    rw [ThinPartCollarCylinder.trial_eq_cutoff,ThinPartCollarCylinder.cutoff_mul]
    exact ThinPartCollarCylinder.cutoff_integrable_area ell w hell.le _
      (((ThinPartCollarExtension.psi_continuous w).comp continuous_fst).mul hc)
  have hh := (cylinderHomeomorph_measurePreserving ell hell).integrable_comp_of_integrable hi
  rw [ThinPartFermiMetricVolume.metricVolume_eq_area ell hell]
  simpa only [Function.comp_def,ThinPartFermiQuotient.trial,cylinderScalar,Homeomorph.symm_apply_apply] using hh

open scoped Bundle in
theorem gradient_pairing_integrable (hell : 0 < ell) (w : ℝ)
    (X : ∀ q : Space ell, TangentSpace P q)
    (hX : ContMDiff P (P).tangent 1 (fun q => (⟨q,X q⟩ : TangentBundle P (Space ell)))) :
    letI : RiemannianBundle (fun q : Space ell => TangentSpace P q) := ThinPartFermiRiemannian.bundle ell
    Integrable (fun q => inner ℝ (trialGradient ell w q) (X q)) (ThinPartFermiMetricVolume.metricVolume ell) := by
  letI : RiemannianBundle (fun q : Space ell => TangentSpace P q) := ThinPartFermiRiemannian.bundle ell
  have hc := cylinderScalar_continuous ell _ (component_fst_contMDiff ell X hX)
  have hi : Integrable (fun p => ThinPartCollarCylinder.radialGradient w p*radialComponent ell X p)
      (ThinPartCollarCylinder.area ell) := by
    rw [ThinPartCollarCylinder.radialGradient_eq_cutoff,ThinPartCollarCylinder.cutoff_mul]
    exact ThinPartCollarCylinder.cutoff_integrable_area ell w hell.le _
      (((ThinPartCollarExtension.psiPrime_continuous w).comp continuous_fst).mul hc)
  have hh := (cylinderHomeomorph_measurePreserving ell hell).integrable_comp_of_integrable hi
  rw [ThinPartFermiMetricVolume.metricVolume_eq_area ell hell]
  have he (q : Space ell) : inner ℝ (trialGradient ell w q) (X q) =
      radialGradient ell (NeZero.ne ell) w q*radialComponent ell X (cylinderHomeomorph ell (NeZero.ne ell) q) := by
    rw [ThinPartFermiRiemannian.installed_inner,← section_eq_field ell X q,trialGradient,field_metric]
    simp only [ThinPartCollarCylinder.metric,mul_zero,zero_mul,add_zero]
    change radialGradient ell (NeZero.ne ell) w q*(components ell X q).1 =
      radialGradient ell (NeZero.ne ell) w q*cylinderScalar ell (fun z => (components ell X z).1)
        (cylinderHomeomorph ell (NeZero.ne ell) q)
    rw [cylinderScalar,Homeomorph.symm_apply_apply]
  simp_rw [he]
  exact hh

/-- Genuine nonzero manifold test sections exist on this actual cylinder. -/
theorem radialFrame_C1 :
    ContMDiff P (P).tangent 1 (fun q => (⟨q,radialFrame ell q⟩ : TangentBundle P (Space ell))) := by
  intro q0
  rw [contMDiffAt_section_iff]
  apply (contMDiffAt_const : ContMDiffAt P P 1 (fun _ : Space ell => ((1 : ℝ),(0 : ℝ))) q0).congr_of_eventuallyEq
  filter_upwards [(chartAt Plane q0).open_source.mem_nhds (mem_chart_source Plane q0)] with q hq
  rw [components_trivialization ell (radialFrame ell) q0 q hq]
  exact field_coordinates ell (fun _ => (1,0)) q

open scoped Bundle in
theorem genuine_unit_test :
    letI : RiemannianBundle (fun q : Space ell => TangentSpace P q) := ThinPartFermiRiemannian.bundle ell
    inner ℝ (radialFrame ell (parameter ell (0,0))) (radialFrame ell (parameter ell (0,0))) = 1 := by
  letI : RiemannianBundle (fun q : Space ell => TangentSpace P q) := ThinPartFermiRiemannian.bundle ell
  rw [ThinPartFermiRiemannian.installed_inner]
  exact (frame_orthonormal ell _).1

end Bolza.ThinPartFermiWeakTests
