/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartFermiTangent
public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
public import Mathlib.Analysis.SpecialFunctions.Arsinh

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartFermiCovering
open Topology MeasureTheory
open scoped ContDiff Manifold UpperHalfPlane
open ThinPartFermi ThinPartFermiQuotient

local notation "P" => 𝓘(ℝ, Plane)
local notation "C" => 𝓘(ℝ, ℂ)

/-- The existing library open-inclusion atlas, with real scalar field. -/
theorem real_manifold : IsManifold C ω ℍ :=
  UpperHalfPlane.isOpenEmbedding_coe.isManifold_singleton

attribute [instance] real_manifold

theorem coe_analytic : ContMDiff C C ω ((↑) : ℍ → ℂ) :=
  fun _ => contMDiffAt_extChartAt

theorem tanh_analytic : ContDiff ℝ ω Real.tanh := by
  have he : Real.tanh = (fun r => Real.sinh r/Real.cosh r) := funext Real.tanh_eq_sinh_div_cosh
  rw [he]
  exact Real.contDiff_sinh.div Real.contDiff_cosh (fun r => ne_of_gt (Real.cosh_pos r))

theorem coordinates_analytic (ell : ℝ) : ContDiff ℝ ω (ThinPartFermi.coordinates ell) := by
  have hs : ContDiff ℝ ω (fun p : Plane => scale ell p.2) :=
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_snd)
  exact (hs.mul (tanh_analytic.comp contDiff_fst)).prodMk
    (hs.div (Real.contDiff_cosh.comp contDiff_fst) (fun p => ne_of_gt (Real.cosh_pos p.1)))

theorem lift_coe_analytic (ell : ℝ) : ContDiff ℝ ω (fun p : Plane => (lift ell p : ℂ)) := by
  have hx := (coordinates_analytic ell).fst
  have hy := (coordinates_analytic ell).snd
  exact (Complex.ofRealCLM.contDiff.comp hx).add
    ((Complex.ofRealCLM.contDiff.comp hy).mul contDiff_const)

/-- Analyticity into the actual library upper-half-plane manifold, not just ambient coordinates. -/
theorem lift_analytic (ell : ℝ) : ContMDiff P C ω (lift ell) := by
  intro p
  refine contMDiffAt_iff_target.mpr ⟨(lift_continuous ell).continuousAt,?_⟩
  exact (lift_coe_analytic ell).contMDiff p

def inverseAmbient (ell : ℝ) (z : ℂ) : Plane :=
  (Real.arsinh (z.re/z.im),Real.log (z.im*Real.cosh (Real.arsinh (z.re/z.im)))/ell)

theorem inverseAmbient_analytic (ell : ℝ) (z : ℂ) (hz : 0 < z.im) :
    ContDiffAt ℝ ω (inverseAmbient ell) z := by
  have hratio : ContDiffAt ℝ ω (fun u : ℂ => u.re/u.im) z :=
    Complex.reCLM.contDiff.contDiffAt.div Complex.imCLM.contDiff.contDiffAt (ne_of_gt hz)
  have ha : ContDiffAt ℝ ω Real.arsinh (z.re/z.im) := Real.analyticAt_arsinh.contDiffAt
  have hr : ContDiffAt ℝ ω (fun u : ℂ => Real.arsinh (u.re/u.im)) z :=
    ContDiffAt.comp (g := Real.arsinh) (f := fun u : ℂ => u.re/u.im) z ha hratio
  have hh := Complex.imCLM.contDiff.contDiffAt.mul (Real.contDiff_cosh.contDiffAt.comp z hr)
  have hl := hh.log (ne_of_gt (mul_pos hz (Real.cosh_pos _)))
  exact hr.prodMk (hl.div_const ell)

theorem inverse_analytic (ell : ℝ) : ContMDiff C P ω (inverse ell) := by
  intro z
  exact (inverseAmbient_analytic ell (z : ℂ) z.im_pos).contMDiffAt.comp z (coe_analytic z)

variable (ell : ℝ) [NeZero ell]

/-- Both sides of the actual Fermi homeomorphism are now manifold differentiable. -/
theorem fermi_differentiable :
    (homeomorph ell (NeZero.ne ell)).toOpenPartialHomeomorph.MDifferentiable P C :=
  ⟨fun p _ => ((lift_analytic ell).mdifferentiable (by simp) p).mdifferentiableWithinAt,
    fun z _ => ((inverse_analytic ell).mdifferentiable (by simp) z).mdifferentiableWithinAt⟩

def liftTangent (p : Plane) : Plane ≃L[ℝ] TangentSpace C (lift ell p) :=
  (fermi_differentiable ell).mfderiv (Set.mem_univ p)

def inverseTangent (z : ℍ) : TangentSpace C z ≃L[ℝ] Plane :=
  (fermi_differentiable ell).symm.mfderiv (Set.mem_univ z)

/-- Actual ambient coordinate differential from the library singleton chart. -/
def complexTangent (z : ℍ) : TangentSpace C z ≃L[ℝ] ℂ :=
  (mdifferentiable_chart (I := C) z).mfderiv (mem_chart_source ℂ z)

def realTangent (z : ℍ) : TangentSpace C z ≃L[ℝ] Plane :=
  (complexTangent z).trans Complex.equivRealProdCLM

theorem realCoordinates_analytic : ContMDiff C P ω ThinPartFermiVolume.realCoordinates :=
  Complex.equivRealProdCLM.contDiff.contMDiff.comp coe_analytic

theorem realTangent_apply (z : ℍ) (v : TangentSpace C z) :
    realTangent z v = mfderiv C P ThinPartFermiVolume.realCoordinates z v := by
  have hs : ContMDiff C P ω Complex.equivRealProdCLM := Complex.equivRealProdCLM.contDiff.contMDiff
  have h := mfderiv_comp_apply_of_eq z
    (hs.mdifferentiable (by simp) (z : ℂ))
    (coe_analytic.mdifferentiable (by simp) z) rfl v
  rw [mfderiv_eq_fderiv] at h
  change mfderiv C P ThinPartFermiVolume.realCoordinates z v =
    fderiv ℝ Complex.equivRealProdCLM (z : ℂ) (complexTangent z v) at h
  rw [Complex.equivRealProdCLM.hasFDerivAt.fderiv] at h
  exact h.symm

theorem lift_realTangent (p v : Plane) :
    realTangent (lift ell p) (liftTangent ell p v) = differential ell p v := by
  have h := mfderiv_comp_apply_of_eq p
    (realCoordinates_analytic.mdifferentiable (by simp) (lift ell p))
    ((lift_analytic ell).mdifferentiable (by simp) p) rfl v
  rw [mfderiv_eq_fderiv] at h
  change fderiv ℝ (fun p => ThinPartFermiVolume.realCoordinates (lift ell p)) p v =
    mfderiv C P ThinPartFermiVolume.realCoordinates (lift ell p) (liftTangent ell p v) at h
  rw [← realTangent_apply] at h
  have he : (fun p => ThinPartFermiVolume.realCoordinates (lift ell p)) = ThinPartFermi.coordinates ell :=
    funext (ThinPartFermiVolume.realCoordinates_lift ell)
  rw [he,actual_fderiv] at h
  exact h.symm

theorem quotientMap_eq_parameter_inverse :
    quotientMap ell = ThinPartFermiTangent.parameter ell ∘ inverse ell := by
  funext z
  change quotientMap ell z = quotientMap ell (lift ell (inverse ell z))
  rw [inverse_right ell (NeZero.ne ell)]

/-- The actual hyperbolic cyclic quotient projection is globally real analytic. -/
theorem quotientMap_analytic : ContMDiff C P ω (quotientMap ell) := by
  rw [quotientMap_eq_parameter_inverse ell]
  exact (ThinPartFermiTangent.parameter_analytic ell).comp (inverse_analytic ell)

theorem quotientMap_liftTangent (p v : Plane) :
    mfderiv C P (quotientMap ell) (lift ell p) (liftTangent ell p v) =
      mfderiv P P (ThinPartFermiTangent.parameter ell) p v := by
  have h := mfderiv_comp_apply_of_eq p
    ((quotientMap_analytic ell).mdifferentiable (by simp) (lift ell p))
    ((lift_analytic ell).mdifferentiable (by simp) p) rfl v
  exact h.symm

theorem quotientMap_tangent_bijective (z : ℍ) :
    Function.Bijective (mfderiv C P (quotientMap ell) z) := by
  have hs : Function.Surjective (lift ell) := (homeomorph ell (NeZero.ne ell)).surjective
  obtain ⟨p,rfl⟩ := hs z
  constructor
  · intro v u h
    obtain ⟨v0,rfl⟩ := (liftTangent ell p).surjective v
    obtain ⟨u0,rfl⟩ := (liftTangent ell p).surjective u
    simp only [quotientMap_liftTangent] at h
    exact congrArg (liftTangent ell p) ((ThinPartFermiTangent.parameter_differential_bijective ell p).1 h)
  · intro v
    obtain ⟨u,hu⟩ := (ThinPartFermiTangent.parameter_differential_bijective ell p).2 v
    exact ⟨liftTangent ell p u,(quotientMap_liftTangent ell p u).trans hu⟩

/-- Actual tangent pullback of the explicit hyperbolic conformal coefficient. -/
theorem quotientMap_tangent_metric (z : ℍ) (v u : TangentSpace C z) :
    ThinPartFermiTangent.fiberMetric ell (quotientMap ell z)
      (mfderiv C P (quotientMap ell) z v) (mfderiv C P (quotientMap ell) z u) =
      upperMetric z (realTangent z v) (realTangent z u) := by
  have hs : Function.Surjective (lift ell) := (homeomorph ell (NeZero.ne ell)).surjective
  obtain ⟨p,rfl⟩ := hs z
  obtain ⟨v0,rfl⟩ := (liftTangent ell p).surjective v
  obtain ⟨u0,rfl⟩ := (liftTangent ell p).surjective u
  rw [quotientMap_liftTangent,quotientMap_liftTangent,lift_realTangent,lift_realTangent]
  have h := ThinPartFermiTangent.parameter_upperMetric ell p v0 u0
  rw [actual_fderiv] at h
  exact h

/-- The actual local section of the quotient projection associated to a valid angular chart. -/
def localLift (a : ℝ) (q : Space ell) : ℍ := lift ell (localChart ell (NeZero.ne ell) a q)

theorem localLift_analytic (a : ℝ) (q : Space ell)
    (hq : q ∈ (localChart ell (NeZero.ne ell) a).source) :
    ContMDiffAt P C ω (localLift ell a) q :=
  (lift_analytic ell _).comp q (ThinPartFermiTangent.chart_analytic ell a q hq)

theorem localLift_section (a : ℝ) (q : Space ell)
    (hq : q ∈ (localChart ell (NeZero.ne ell) a).source) :
    quotientMap ell (localLift ell a q) = q := by
  rw [localLift,← localChart_symm ell (NeZero.ne ell) a]
  exact (localChart ell (NeZero.ne ell) a).left_inv hq

/-- A genuine local homeomorphism from an open hyperbolic angular strip. -/
def localProjection (a : ℝ) : OpenPartialHomeomorph ℍ (Space ell) :=
  (homeomorph ell (NeZero.ne ell)).symm.toOpenPartialHomeomorph.trans
    (localChart ell (NeZero.ne ell) a).symm

theorem localProjection_apply (a : ℝ) (z : ℍ) : localProjection ell a z = quotientMap ell z := by
  change (localChart ell (NeZero.ne ell) a).symm (inverse ell z) = quotientMap ell z
  rw [localChart_symm,inverse_right ell (NeZero.ne ell)]

theorem localProjection_symm (a : ℝ) : (localProjection ell a).symm = localLift ell a := rfl

theorem localProjection_source (a : ℝ) :
    (localProjection ell a).source = {z | (inverse ell z).2 ∈ Set.Ioo a (a+1)} := by
  ext z
  change (z ∈ Set.univ ∧ inverse ell z ∈ (localChart ell (NeZero.ne ell) a).target) ↔ _
  rw [localChart_target]
  simp

theorem localProjection_target (a : ℝ) :
    (localProjection ell a).target = (localChart ell (NeZero.ne ell) a).source := by
  ext q
  change (q ∈ (localChart ell (NeZero.ne ell) a).source ∧
    localChart ell (NeZero.ne ell) a q ∈ Set.univ) ↔ _
  simp

theorem localProjection_cover (z : ℍ) :
    z ∈ (localProjection ell ((inverse ell z).2-1/2)).source := by
  rw [localProjection_source]
  change (inverse ell z).2 ∈ Set.Ioo ((inverse ell z).2-1/2) ((inverse ell z).2-1/2+1)
  constructor <;> linarith

theorem localProjection_differentiable (a : ℝ) :
    (localProjection ell a).MDifferentiable C P := by
  have he : (localProjection ell a : ℍ → Space ell) = quotientMap ell := funext (localProjection_apply ell a)
  constructor
  · rw [he]
    exact fun z _ => ((quotientMap_analytic ell).mdifferentiable (by simp) z).mdifferentiableWithinAt
  · rw [localProjection_symm,localProjection_target]
    exact fun q hq => (localLift_analytic ell a q hq).mdifferentiableAt (by simp) |>.mdifferentiableWithinAt

/-- The actual local section has the actual inverse tangent action. -/
theorem localLift_tangent_section (a : ℝ) (q : Space ell)
    (hq : q ∈ (localChart ell (NeZero.ne ell) a).source) (v : TangentSpace P q) :
    mfderiv C P (quotientMap ell) (localLift ell a q) (mfderiv P C (localLift ell a) q v) = v := by
  have ht : q ∈ (localProjection ell a).target := by rwa [localProjection_target]
  have h := congrArg (fun L => L v) ((localProjection_differentiable ell a).comp_symm_deriv ht)
  have he : (localProjection ell a : ℍ → Space ell) = quotientMap ell := funext (localProjection_apply ell a)
  rw [he,localProjection_symm] at h
  exact h

theorem localLift_tangent_metric (a : ℝ) (q : Space ell)
    (hq : q ∈ (localChart ell (NeZero.ne ell) a).source) (v u : TangentSpace P q) :
    upperMetric (localLift ell a q)
      (realTangent (localLift ell a q) (mfderiv P C (localLift ell a) q v))
      (realTangent (localLift ell a q) (mfderiv P C (localLift ell a) q u)) =
      ThinPartFermiTangent.fiberMetric ell q v u := by
  have h := quotientMap_tangent_metric ell (localLift ell a q)
    (mfderiv P C (localLift ell a) q v) (mfderiv P C (localLift ell a) q u)
  rw [localLift_tangent_section ell a q hq,localLift_tangent_section ell a q hq,
    localLift_section ell a q hq] at h
  exact h.symm

/-- Nonzero actual tangent data at the actual upper-half-plane point i. -/
theorem genuine_unit_tangent :
    ThinPartFermiTangent.fiberMetric ell (quotientMap ell UpperHalfPlane.I)
      (mfderiv C P (quotientMap ell) UpperHalfPlane.I ((realTangent UpperHalfPlane.I).symm (1,0)))
      (mfderiv C P (quotientMap ell) UpperHalfPlane.I ((realTangent UpperHalfPlane.I).symm (1,0))) = 1 := by
  rw [quotientMap_tangent_metric,ContinuousLinearEquiv.apply_symm_apply]
  norm_num [upperMetric]

end Bolza.ThinPartFermiCovering
