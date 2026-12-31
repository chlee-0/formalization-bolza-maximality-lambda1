/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartFermiVolume
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Constructions.SumProd
public import Mathlib.Topology.OpenPartialHomeomorph.Constructions
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.Topology.Homeomorph.Lemmas

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartFermiQuotient
open Topology MeasureTheory
open scoped UpperHalfPlane ENNReal ContDiff Manifold
open ThinPartFermi

abbrev Cylinder := ThinPartCollarCylinder.Cylinder

/-- Real angular translation realized by the actual hyperbolic dilation. -/
def shift (ell t : ℝ) (z : ℍ) : ℍ := dilation (ell*t) z

theorem scale_add (ell theta t : ℝ) : scale ell (theta+t) = Real.exp (ell*t)*scale ell theta := by
  simp [scale,mul_add,Real.exp_add,mul_comm]

theorem lift_add (ell r theta t : ℝ) : lift ell (r,theta+t) = shift ell t (lift ell (r,theta)) := by
  have hx : x ell (r,theta+t) = Real.exp (ell*t)*x ell (r,theta) := by
    dsimp [x]
    rw [scale_add]
    ring
  have hy : y ell (r,theta+t) = Real.exp (ell*t)*y ell (r,theta) := by
    dsimp [y]
    rw [scale_add]
    ring
  apply UpperHalfPlane.coe_injective
  change (lift ell (r,theta+t) : ℂ) = Real.exp (ell*t) • (lift ell (r,theta) : ℂ)
  rw [Complex.real_smul]
  apply Complex.ext
  · simpa only [UpperHalfPlane.coe_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero,lift_re] using hx
  · simpa only [UpperHalfPlane.coe_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,add_zero,lift_im] using hy

theorem inverse_shift (ell : ℝ) (hell : ell ≠ 0) (t : ℝ) (z : ℍ) :
    inverse ell (shift ell t z) = ((inverse ell z).1,(inverse ell z).2+t) := by
  have h := lift_add ell (inverse ell z).1 (inverse ell z).2 t
  have hz : lift ell ((inverse ell z).1,(inverse ell z).2) = z := inverse_right ell hell z
  rw [hz] at h
  rw [← h]
  exact inverse_left ell hell _

theorem shift_zero (ell : ℝ) (hell : ell ≠ 0) (z : ℍ) : shift ell 0 z = z := by
  apply (homeomorph ell hell).symm.injective
  change inverse ell (shift ell 0 z) = inverse ell z
  rw [inverse_shift ell hell]
  simp

theorem shift_add (ell : ℝ) (hell : ell ≠ 0) (s t : ℝ) (z : ℍ) :
    shift ell (s+t) z = shift ell s (shift ell t z) := by
  apply (homeomorph ell hell).symm.injective
  change inverse ell (shift ell (s+t) z) = inverse ell (shift ell s (shift ell t z))
  simp only [inverse_shift ell hell]
  apply Prod.ext
  · rfl
  · ring

theorem shift_isometry (ell t : ℝ) : Isometry (shift ell t) := dilation_isometry (ell*t)

theorem shift_free (ell : ℝ) (hell : ell ≠ 0) (t : ℝ) (z : ℍ) :
    shift ell t z = z ↔ t = 0 := by
  constructor
  · intro h
    have hi := congrArg (fun u : ℍ => (inverse ell u).2) h
    rw [inverse_shift ell hell] at hi
    change (inverse ell z).2+t = (inverse ell z).2 at hi
    linarith
  · rintro rfl
    exact shift_zero ell hell z

theorem integer_free (ell : ℝ) (hell : ell ≠ 0) (n : ℤ) (z : ℍ) :
    shift ell n z = z ↔ n = 0 := by
  rw [shift_free ell hell]
  exact Int.cast_eq_zero

theorem circle_eq_iff (s t : ℝ) :
    (s : UnitAddCircle) = (t : UnitAddCircle) ↔ ∃ n : ℤ, t = s+n := by
  rw [← sub_eq_zero,← AddCircle.coe_sub,AddCircle.coe_eq_zero_iff]
  constructor
  · rintro ⟨n,hn⟩
    simp only [zsmul_eq_mul,mul_one] at hn
    refine ⟨-n,?_⟩
    push_cast
    linarith
  · rintro ⟨n,rfl⟩
    refine ⟨-n,?_⟩
    simp [zsmul_eq_mul]
    <;> ring

theorem plane_projection_eq_iff (p q : Plane) :
    ThinPartFermiVolume.projection p = ThinPartFermiVolume.projection q ↔
      ∃ n : ℤ, q = (p.1,p.2+n) := by
  change (p.1,(p.2 : UnitAddCircle)) = (q.1,(q.2 : UnitAddCircle)) ↔ _
  rw [Prod.mk.injEq,circle_eq_iff]
  constructor
  · rintro ⟨hr,n,hn⟩
    exact ⟨n,Prod.ext hr.symm hn⟩
  · rintro ⟨n,hq⟩
    rw [hq]
    exact ⟨rfl,n,rfl⟩

def project (ell : ℝ) (z : ℍ) : Cylinder := ThinPartFermiVolume.projection (inverse ell z)

theorem project_lift (ell : ℝ) (hell : ell ≠ 0) (p : Plane) :
    project ell (lift ell p) = ThinPartFermiVolume.projection p := by
  rw [project,inverse_left ell hell]

theorem plane_projection_openQuotient : IsOpenQuotientMap ThinPartFermiVolume.projection := by
  change IsOpenQuotientMap (Prod.map (id : ℝ → ℝ) ((↑) : ℝ → UnitAddCircle))
  exact IsOpenQuotientMap.id.prodMap QuotientAddGroup.isOpenQuotientMap_mk

theorem project_continuous (ell : ℝ) : Continuous (project ell) :=
  plane_projection_openQuotient.continuous.comp (inverse_continuous ell)

theorem project_openQuotient (ell : ℝ) (hell : ell ≠ 0) : IsOpenQuotientMap (project ell) :=
  plane_projection_openQuotient.comp (homeomorph ell hell).symm.isOpenQuotientMap

/-- Actual fibers are exactly actual integer hyperbolic dilation orbits. -/
theorem project_eq_iff (ell : ℝ) (hell : ell ≠ 0) (z u : ℍ) :
    project ell z = project ell u ↔ ∃ n : ℤ, u = shift ell n z := by
  change ThinPartFermiVolume.projection (inverse ell z) =
    ThinPartFermiVolume.projection (inverse ell u) ↔ _
  rw [plane_projection_eq_iff]
  constructor
  · rintro ⟨n,hn⟩
    refine ⟨n,?_⟩
    apply (homeomorph ell hell).symm.injective
    change inverse ell u = inverse ell (shift ell n z)
    rw [inverse_shift ell hell]
    exact hn
  · rintro ⟨n,rfl⟩
    exact ⟨n,inverse_shift ell hell _ _⟩

/-- Kernel relation has the proved actual dilation-orbit characterization above. -/
def orbit (ell : ℝ) : Setoid ℍ := Setoid.ker (project ell)

abbrev Space (ell : ℝ) := Quotient (orbit ell)

def quotientMap (ell : ℝ) : ℍ → Space ell := Quotient.mk (orbit ell)

theorem quotientMap_continuous (ell : ℝ) : Continuous (quotientMap ell) := continuous_quotient_mk'

theorem quotientMap_surjective (ell : ℝ) : Function.Surjective (quotientMap ell) := Quotient.mk_surjective

theorem quotientMap_eq_iff (ell : ℝ) (hell : ell ≠ 0) (z u : ℍ) :
    quotientMap ell z = quotientMap ell u ↔ ∃ n : ℤ, u = shift ell n z := by
  change (Quotient.mk (orbit ell) z = Quotient.mk (orbit ell) u) ↔ _
  rw [Quotient.eq]
  exact project_eq_iff ell hell z u

/-- The actual dilation orbit quotient is topologically the actual period-one cylinder. -/
def cylinderHomeomorph (ell : ℝ) (hell : ell ≠ 0) : Space ell ≃ₜ Cylinder :=
  Topology.IsQuotientMap.homeomorph (f := ⟨project ell,project_continuous ell⟩)
    (project_openQuotient ell hell).isQuotientMap

theorem cylinderHomeomorph_mk (ell : ℝ) (hell : ell ≠ 0) (z : ℍ) :
    cylinderHomeomorph ell hell (quotientMap ell z) = project ell z := rfl

instance (ell : ℝ) : MeasurableSpace (Space ell) := borel _
instance (ell : ℝ) : BorelSpace (Space ell) := ⟨rfl⟩

theorem sector_project_measurePreserving (ell : ℝ) (hell : 0 < ell) :
    MeasurePreserving (project ell) ((volume : Measure ℍ).restrict (ThinPartFermiVolume.sector ell))
      (ThinPartCollarCylinder.area ell) := by
  have h := MeasurePreserving.symm (homeomorph ell (ne_of_gt hell)).toMeasurableEquiv
    (ThinPartFermiVolume.lift_restrict_measurePreserving ell hell ThinPartFermiVolume.fundamental)
  exact (ThinPartFermiVolume.projection_measurePreserving ell).comp h

/-- Quotient area is defined from actual hyperbolic volume on a single period. -/
def area (ell : ℝ) : Measure (Space ell) :=
  Measure.map (quotientMap ell) ((volume : Measure ℍ).restrict (ThinPartFermiVolume.sector ell))

theorem cylinderHomeomorph_measurePreserving (ell : ℝ) (hell : 0 < ell) :
    MeasurePreserving (cylinderHomeomorph ell (ne_of_gt hell)) (area ell)
      (ThinPartCollarCylinder.area ell) := by
  refine ⟨(cylinderHomeomorph ell (ne_of_gt hell)).continuous.measurable,?_⟩
  rw [area,Measure.map_map (cylinderHomeomorph ell (ne_of_gt hell)).continuous.measurable
    (quotientMap_continuous ell).measurable]
  have he : (cylinderHomeomorph ell (ne_of_gt hell)) ∘ quotientMap ell = project ell :=
    funext (cylinderHomeomorph_mk ell (ne_of_gt hell))
  rw [he]
  exact (sector_project_measurePreserving ell hell).map_eq

/-- The genuine projection to actual integer dilation orbits is open. -/
theorem quotientMap_openQuotient (ell : ℝ) (hell : ell ≠ 0) :
    IsOpenQuotientMap (quotientMap ell) := by
  have he : quotientMap ell = (cylinderHomeomorph ell hell).symm ∘ project ell := by
    funext z
    apply (cylinderHomeomorph ell hell).injective
    rw [cylinderHomeomorph_mk]
    exact ((cylinderHomeomorph ell hell).apply_symm_apply _).symm
  rw [he]
  exact (cylinderHomeomorph ell hell).symm.isOpenQuotientMap.comp (project_openQuotient ell hell)

/-- Actual circle charts, before asserting a smooth atlas on the orbit quotient. -/
def planarChart (a : ℝ) : OpenPartialHomeomorph Plane Cylinder :=
  (OpenPartialHomeomorph.refl ℝ).prod (AddCircle.openPartialHomeomorphCoe 1 a)

theorem planarChart_source (a : ℝ) :
    (planarChart a).source = Set.univ ×ˢ Set.Ioo a (a+1) := rfl

theorem planarChart_target (a : ℝ) :
    (planarChart a).target = Set.univ ×ˢ ({(a : UnitAddCircle)}ᶜ) := rfl

def localChart (ell : ℝ) (hell : ell ≠ 0) (a : ℝ) : OpenPartialHomeomorph (Space ell) Plane :=
  (cylinderHomeomorph ell hell).toOpenPartialHomeomorph.trans (planarChart a).symm

theorem localChart_source (ell : ℝ) (hell : ell ≠ 0) (a : ℝ) :
    (localChart ell hell a).source = {q | (cylinderHomeomorph ell hell q).2 ≠ (a : UnitAddCircle)} := by
  ext q
  change (q ∈ Set.univ ∧ cylinderHomeomorph ell hell q ∈ (planarChart a).target) ↔ _
  rw [planarChart_target]
  simp [eq_comm]

theorem localChart_target (ell : ℝ) (hell : ell ≠ 0) (a : ℝ) :
    (localChart ell hell a).target = Set.univ ×ˢ Set.Ioo a (a+1) := by
  ext p
  change (p ∈ (planarChart a).source ∧ planarChart a p ∈ Set.univ) ↔ _
  rw [planarChart_source]
  simp

/-- Actual inverse chart parameterization is exactly quotient-of-Fermi-lift. -/
theorem localChart_symm (ell : ℝ) (hell : ell ≠ 0) (a : ℝ) (p : Plane) :
    (localChart ell hell a).symm p = quotientMap ell (lift ell p) := by
  apply (cylinderHomeomorph ell hell).injective
  change cylinderHomeomorph ell hell ((cylinderHomeomorph ell hell).symm (planarChart a p)) = _
  rw [(cylinderHomeomorph ell hell).apply_symm_apply,cylinderHomeomorph_mk,project_lift ell hell]
  rfl

theorem localChart_lift (ell : ℝ) (hell : ell ≠ 0) (a : ℝ) (p : Plane)
    (hp : p.2 ∈ Set.Ioo a (a+1)) : localChart ell hell a (quotientMap ell (lift ell p)) = p := by
  rw [← localChart_symm ell hell a]
  apply (localChart ell hell a).right_inv
  rw [localChart_target]
  exact ⟨Set.mem_univ _,hp⟩

theorem half_ne_zero : ((1/2 : ℝ) : UnitAddCircle) ≠ 0 := by
  intro h
  change ((1/2 : ℝ) : UnitAddCircle) = ((0 : ℝ) : UnitAddCircle) at h
  have he := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := 0)
    (by norm_num : (1/2 : ℝ) ∈ Set.Ico 0 (0+1))
    (by norm_num : (0 : ℝ) ∈ Set.Ico 0 (0+1))).1 h
  norm_num at he

/-- Two explicit charts cover the actual orbit quotient, including their opposite cuts. -/
theorem chart_cover (ell : ℝ) (hell : ell ≠ 0) (q : Space ell) :
    q ∈ (localChart ell hell 0).source ∨ q ∈ (localChart ell hell (1/2)).source := by
  rw [localChart_source,localChart_source]
  by_cases h : (cylinderHomeomorph ell hell q).2 = 0
  · right
    change (cylinderHomeomorph ell hell q).2 ≠ ((1/2 : ℝ) : UnitAddCircle)
    rw [h]
    exact Ne.symm half_ne_zero
  · left
    simpa using h

/-- Scalar derivative of the actual dilation in ambient real coordinates. -/
def linearDilation (ell t : ℝ) : Plane →L[ℝ] Plane :=
  Real.exp (ell*t) • ContinuousLinearMap.id ℝ Plane

theorem linearDilation_hasFDerivAt (ell t : ℝ) (p : Plane) :
    HasFDerivAt (linearDilation ell t) (linearDilation ell t) p :=
  (linearDilation ell t).hasFDerivAt

theorem shift_im (ell t : ℝ) (z : ℍ) : (shift ell t z).im = Real.exp (ell*t)*z.im := by
  exact UpperHalfPlane.pos_real_im _ _

theorem shift_realCoordinates (ell t : ℝ) (z : ℍ) :
    ThinPartFermiVolume.realCoordinates (shift ell t z) =
      linearDilation ell t (ThinPartFermiVolume.realCoordinates z) := by
  apply Prod.ext
  · change (Real.exp (ell*t) • (z : ℂ)).re = Real.exp (ell*t)*z.re
    rw [Complex.real_smul]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
      UpperHalfPlane.coe_re]
  · change (shift ell t z).im = Real.exp (ell*t)*z.im
    exact shift_im ell t z

theorem shift_metric (ell t : ℝ) (z : ℍ) (v u : Plane) :
    upperMetric (shift ell t z) (linearDilation ell t v) (linearDilation ell t u) =
      upperMetric z v u := by
  rw [upperMetric,upperMetric,shift_im]
  change ((Real.exp (ell*t)*v.1)*(Real.exp (ell*t)*u.1)+
    (Real.exp (ell*t)*v.2)*(Real.exp (ell*t)*u.2))/(Real.exp (ell*t)*z.im)^2 = _
  field_simp [ne_of_gt (Real.exp_pos (ell*t)),z.im_ne_zero]
  <;> ring

theorem quotient_integral (ell : ℝ) (hell : 0 < ell) (f : Cylinder → ℝ) :
    (∫ q, f (cylinderHomeomorph ell (ne_of_gt hell) q) ∂area ell) =
      ∫ p, f p ∂ThinPartCollarCylinder.area ell :=
  (cylinderHomeomorph_measurePreserving ell hell).integral_comp
    (cylinderHomeomorph ell (ne_of_gt hell)).toMeasurableEquiv.measurableEmbedding f

theorem quotient_memLp (ell : ℝ) (hell : 0 < ell) (f : Cylinder → ℝ) (p : ℝ≥0∞)
    (hf : MemLp f p (ThinPartCollarCylinder.area ell)) :
    MemLp (fun q => f (cylinderHomeomorph ell (ne_of_gt hell) q)) p (area ell) :=
  hf.comp_measurePreserving (cylinderHomeomorph_measurePreserving ell hell)

def trial (ell : ℝ) (hell : ell ≠ 0) (w : ℝ) (q : Space ell) : ℝ :=
  ThinPartCollarCylinder.trial w (cylinderHomeomorph ell hell q)

def radialGradient (ell : ℝ) (hell : ell ≠ 0) (w : ℝ) (q : Space ell) : ℝ :=
  ThinPartCollarCylinder.radialGradient w (cylinderHomeomorph ell hell q)

theorem trial_mk (ell : ℝ) (hell : ell ≠ 0) (w : ℝ) (z : ℍ) :
    trial ell hell w (quotientMap ell z) = ThinPartFermiVolume.trial w z := by
  rw [trial,cylinderHomeomorph_mk]
  rfl

theorem radialGradient_mk (ell : ℝ) (hell : ell ≠ 0) (w : ℝ) (z : ℍ) :
    radialGradient ell hell w (quotientMap ell z) = ThinPartFermiVolume.radialGradient w z := by
  rw [radialGradient,cylinderHomeomorph_mk]
  rfl

theorem trial_memLp (ell : ℝ) (hell : 0 < ell) (w : ℝ) :
    MemLp (trial ell (ne_of_gt hell) w) 2 (area ell) :=
  quotient_memLp ell hell _ 2 (ThinPartCollarCylinder.trial_memLp_two_area ell w hell.le)

theorem radialGradient_memLp (ell : ℝ) (hell : 0 < ell) (w : ℝ) :
    MemLp (radialGradient ell (ne_of_gt hell) w) 2 (area ell) :=
  quotient_memLp ell hell _ 2 (ThinPartCollarCylinder.radialGradient_memLp_two_area ell w hell.le)

theorem trial_mass (ell : ℝ) (hell : 0 < ell) (w : ℝ) (hw : 0 < w) :
    (∫ q, trial ell (ne_of_gt hell) w q^2 ∂area ell) = ell*w :=
  (quotient_integral ell hell (fun p => ThinPartCollarCylinder.trial w p^2)).trans
    (ThinPartCollarCylinder.actual_mass ell w hell.le hw)

theorem trial_moment (ell : ℝ) (hell : 0 < ell) (w : ℝ) (hw : 0 < w) :
    (∫ q, trial ell (ne_of_gt hell) w q ∂area ell) =
      ∫ r in -w..w, ell*ThinPartCollarIntegrals.psi w r*Real.cosh r :=
  (quotient_integral ell hell (ThinPartCollarCylinder.trial w)).trans
    (ThinPartCollarCylinder.actual_moment ell w hell.le hw)

theorem trial_continuous (ell : ℝ) (hell : ell ≠ 0) (w : ℝ) (hw : 0 < w) :
    Continuous (trial ell hell w) :=
  (ThinPartCollarCylinder.trial_continuous w hw).comp (cylinderHomeomorph ell hell).continuous

theorem radial_energy (ell : ℝ) (hell : 0 < ell) (w : ℝ) (hw : 0 < w) :
    (∫ q, radialGradient ell (ne_of_gt hell) w q^2 ∂area ell) =
      ell*(∫ r in -w..w, deriv (ThinPartCollarIntegrals.psi w) r^2*Real.cosh r) := by
  have h := ThinPartCollarCylinder.actual_energy ell w hell.le hw
  simp only [ThinPartCollarCylinder.coordinate_gradient_metric] at h
  exact (quotient_integral ell hell (fun p => ThinPartCollarCylinder.radialGradient w p^2)).trans h

/-- Full coordinate weak pairing transported to actual orbit-quotient integrals.
The test derivatives are actual cylinder derivatives; no global manifold H1 claim is made. -/
theorem weak_pairing (ell : ℝ) (hell : 0 < ell) (w : ℝ) (hw : 0 < w)
    (phi eta : Cylinder → ℝ) (hphi : Continuous phi)
    (hR : Continuous (ThinPartCollarCylinder.radialDerivative phi))
    (hA : Continuous (ThinPartCollarCylinder.angularDerivative eta))
    (hRC1 : ∀ theta : UnitAddCircle, ContDiff ℝ 1 (fun r => phi (r,theta)))
    (hAC1 : ∀ r : ℝ, ContDiff ℝ 1 (ThinPartCollarCylinder.angularLift eta r)) :
    (∫ q, trial ell (ne_of_gt hell) w q*
      (ThinPartCollarCylinder.radialDerivative phi (cylinderHomeomorph ell (ne_of_gt hell) q)+
        Real.tanh (cylinderHomeomorph ell (ne_of_gt hell) q).1*phi (cylinderHomeomorph ell (ne_of_gt hell) q)+
        ThinPartCollarCylinder.angularDerivative eta (cylinderHomeomorph ell (ne_of_gt hell) q)) ∂area ell) =
      -(∫ q, radialGradient ell (ne_of_gt hell) w q*phi (cylinderHomeomorph ell (ne_of_gt hell) q) ∂area ell) := by
  change (∫ q, ThinPartCollarCylinder.trial w (cylinderHomeomorph ell (ne_of_gt hell) q)*
    (ThinPartCollarCylinder.radialDerivative phi (cylinderHomeomorph ell (ne_of_gt hell) q)+
      Real.tanh (cylinderHomeomorph ell (ne_of_gt hell) q).1*phi (cylinderHomeomorph ell (ne_of_gt hell) q)+
      ThinPartCollarCylinder.angularDerivative eta (cylinderHomeomorph ell (ne_of_gt hell) q)) ∂area ell) =
    -(∫ q, ThinPartCollarCylinder.radialGradient w (cylinderHomeomorph ell (ne_of_gt hell) q)*
      phi (cylinderHomeomorph ell (ne_of_gt hell) q) ∂area ell)
  rw [quotient_integral ell hell
    (fun p => ThinPartCollarCylinder.trial w p*(ThinPartCollarCylinder.radialDerivative phi p+
      Real.tanh p.1*phi p+ThinPartCollarCylinder.angularDerivative eta p)),
    quotient_integral ell hell (fun p => ThinPartCollarCylinder.radialGradient w p*phi p)]
  simpa only [ThinPartCollarCylinder.coordinate_gradient_pairing] using
    ThinPartCollarCylinder.weak_gradient_pairing ell w hell.le hw phi eta hphi hR hA hRC1 hAC1

theorem trial_not_ae_zero (ell : ℝ) (hell : 0 < ell) (w : ℝ) (hw : 0 < w) :
    ¬ trial ell (ne_of_gt hell) w =ᵐ[area ell] 0 := by
  intro hz
  have hzero : (∫ q, trial ell (ne_of_gt hell) w q^2 ∂area ell) = 0 := by
    calc
      _ = ∫ q : Space ell, (0 : ℝ) ∂area ell := integral_congr_ae (hz.mono (fun q h => by simp [h]))
      _ = 0 := by simp
  rw [trial_mass ell hell w hw] at hzero
  exact (ne_of_gt (mul_pos hell hw)) hzero

/-- A genuine distinct pair of hyperbolic points is identified by the integer orbit quotient. -/
theorem genuine_orbit_pair (ell : ℝ) (hell : ell ≠ 0) :
    shift ell 1 UpperHalfPlane.I ≠ UpperHalfPlane.I ∧
      quotientMap ell (shift ell 1 UpperHalfPlane.I) = quotientMap ell UpperHalfPlane.I := by
  constructor
  · intro hz
    have h := (shift_free ell hell 1 UpperHalfPlane.I).mp hz
    norm_num at h
  · apply Eq.symm
    exact (quotientMap_eq_iff ell hell _ _).2 ⟨1,by norm_num⟩

/-- Distinct radial axes remain distinct in the actual quotient. -/
theorem genuine_distinct_orbits (ell : ℝ) (hell : ell ≠ 0) :
    quotientMap ell (lift ell (0,0)) ≠ quotientMap ell (lift ell (1,0)) := by
  intro h
  have he := congrArg (fun q => (cylinderHomeomorph ell hell q).1) h
  simp only [cylinderHomeomorph_mk,project_lift ell hell,ThinPartFermiVolume.projection] at he
  norm_num at he

def winding (b : ℝ) (p : Plane) : ℤ := -toIcoDiv (by norm_num : 0 < (1 : ℝ)) b p.2

def translation (n : ℤ) (p : Plane) : Plane := p+(0,(n : ℝ))

theorem translation_hasFDerivAt (n : ℤ) (p : Plane) :
    HasFDerivAt (translation n) (ContinuousLinearMap.id ℝ Plane) p :=
  (hasFDerivAt_id p).add_const (0,(n : ℝ))

theorem translation_contDiff (n : ℤ) : ContDiff ℝ ω (translation n) :=
  contDiff_id.add contDiff_const

def transition (ell : ℝ) (hell : ell ≠ 0) (a b : ℝ) (p : Plane) : Plane :=
  localChart ell hell b ((localChart ell hell a).symm p)

/-- The exact totalized chart change is the genuine interval-modulo representative. -/
theorem transition_formula (ell : ℝ) (hell : ell ≠ 0) (a b : ℝ) (p : Plane) :
    transition ell hell a b p = (p.1,toIcoMod (by norm_num : 0 < (1 : ℝ)) b p.2) := by
  change (planarChart b).symm
    (cylinderHomeomorph ell hell ((localChart ell hell a).symm p)) = _
  rw [localChart_symm,cylinderHomeomorph_mk,project_lift ell hell]
  rfl

/-- Away from the target cut, the actual chart change agrees locally with an integer translation. -/
theorem transition_eventually_translation (ell : ℝ) (hell : ell ≠ 0) (a b : ℝ) (p : Plane)
    (hp : (p.2 : UnitAddCircle) ≠ (b : UnitAddCircle)) :
    transition ell hell a b =ᶠ[nhds p] translation (winding b p) := by
  have hm : ¬ p.2 ≡ b [PMOD (1 : ℝ)] :=
    (AddCommGroup.not_modEq_iff_ne_mod_zmultiples).mpr hp
  have he := eventuallyEq_toIcoDiv_nhds (by norm_num : 0 < (1 : ℝ)) b hm
  have hf := he.comp_tendsto (continuous_snd.continuousAt : ContinuousAt (Prod.snd : Plane → ℝ) p)
  filter_upwards [hf] with q hq
  change toIcoDiv (by norm_num : 0 < (1 : ℝ)) b q.2 =
    toIcoDiv (by norm_num : 0 < (1 : ℝ)) b p.2 at hq
  rw [transition_formula]
  apply Prod.ext
  · simp [translation]
  · simp only [toIcoMod,hq,zsmul_eq_mul,mul_one,translation,winding,Prod.snd_add,Int.cast_neg]
    ring

theorem transition_hasFDerivAt (ell : ℝ) (hell : ell ≠ 0) (a b : ℝ) (p : Plane)
    (hp : (p.2 : UnitAddCircle) ≠ (b : UnitAddCircle)) :
    HasFDerivAt (transition ell hell a b) (ContinuousLinearMap.id ℝ Plane) p :=
  (translation_hasFDerivAt (winding b p) p).congr_of_eventuallyEq
    (transition_eventually_translation ell hell a b p hp)

theorem transition_contDiffAt (ell : ℝ) (hell : ell ≠ 0) (a b : ℝ) (p : Plane)
    (hp : (p.2 : UnitAddCircle) ≠ (b : UnitAddCircle)) :
    ContDiffAt ℝ ω (transition ell hell a b) p :=
  (translation_contDiff (winding b p)).contDiffAt.congr_of_eventuallyEq
    (transition_eventually_translation ell hell a b p hp)

/-- Actual overlap derivatives give equal Fermi metric coefficients, with no assumed gluing law. -/
theorem transition_metric (ell : ℝ) (hell : ell ≠ 0) (a b : ℝ) (p v u : Plane)
    (hp : (p.2 : UnitAddCircle) ≠ (b : UnitAddCircle)) :
    ThinPartCollarCylinder.metric ell (transition ell hell a b p).1
      (fderiv ℝ (transition ell hell a b) p v) (fderiv ℝ (transition ell hell a b) p u) =
      ThinPartCollarCylinder.metric ell p.1 v u := by
  rw [(transition_hasFDerivAt ell hell a b p hp).fderiv,transition_formula]
  rfl

theorem transition_analytic (ell : ℝ) (hell : ell ≠ 0) (a b : ℝ) :
    ContDiffOn ℝ ω ((localChart ell hell a).symm.trans (localChart ell hell b))
      ((localChart ell hell a).symm.trans (localChart ell hell b)).source := by
  intro p hp
  have hq : (localChart ell hell a).symm p ∈ (localChart ell hell b).source := hp.2
  rw [localChart_source] at hq
  change (cylinderHomeomorph ell hell ((localChart ell hell a).symm p)).2 ≠ (b : UnitAddCircle) at hq
  rw [localChart_symm,cylinderHomeomorph_mk,project_lift ell hell] at hq
  exact (transition_contDiffAt ell hell a b p hq).contDiffWithinAt

def atlasSet (ell : ℝ) (hell : ell ≠ 0) : Set (OpenPartialHomeomorph (Space ell) Plane) :=
  {e | ∃ a : ℝ, e = localChart ell hell a}

def preferred (ell : ℝ) (hell : ell ≠ 0) (q : Space ell) : OpenPartialHomeomorph (Space ell) Plane := by
  classical
  exact if q ∈ (localChart ell hell 0).source then localChart ell hell 0 else localChart ell hell (1/2)

theorem preferred_source (ell : ℝ) (hell : ell ≠ 0) (q : Space ell) : q ∈ (preferred ell hell q).source := by
  classical
  unfold preferred
  split_ifs with h
  · exact h
  · exact (chart_cover ell hell q).resolve_left h

theorem preferred_mem (ell : ℝ) (hell : ell ≠ 0) (q : Space ell) : preferred ell hell q ∈ atlasSet ell hell := by
  classical
  unfold preferred
  split_ifs
  · exact ⟨0,rfl⟩
  · exact ⟨1/2,rfl⟩

/-- Charted-space structure is constructed on the genuine orbit quotient; only ell nonzero is required. -/
def chartedSpace (ell : ℝ) [NeZero ell] : ChartedSpace Plane (Space ell) where
  atlas := atlasSet ell (NeZero.ne ell)
  chartAt := preferred ell (NeZero.ne ell)
  mem_chart_source := preferred_source ell (NeZero.ne ell)
  chart_mem_atlas := preferred_mem ell (NeZero.ne ell)

attribute [instance] chartedSpace

/-- Actual affine overlap formulas prove a real analytic quotient manifold, not a closed surface. -/
theorem analytic_manifold (ell : ℝ) [NeZero ell] : IsManifold 𝓘(ℝ, Plane) ω (Space ell) := by
  apply isManifold_of_contDiffOn
  intro e e' he he'
  obtain ⟨a,rfl⟩ := he
  obtain ⟨b,rfl⟩ := he'
  simpa only [modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,
    Function.comp_id,Function.id_comp,Set.preimage_id_eq,Set.range_id,Set.inter_univ,id_eq]
    using transition_analytic ell (NeZero.ne ell) a b

attribute [instance] analytic_manifold

theorem hausdorff (ell : ℝ) (hell : ell ≠ 0) : T2Space (Space ell) :=
  (cylinderHomeomorph ell hell).isEmbedding.t2Space

theorem second_countable (ell : ℝ) (hell : ell ≠ 0) : SecondCountableTopology (Space ell) :=
  (cylinderHomeomorph ell hell).secondCountableTopology

end Bolza.ThinPartFermiQuotient
