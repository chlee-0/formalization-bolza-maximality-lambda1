/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartFanTriangles

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartEdgePrimitive
open Topology Set MeasureTheory
open scoped UpperHalfPlane ContDiff Manifold ENNReal
open ThinPartFermiPaths ThinPartHyperbolicDistance ThinPartBisectorGeodesics
open ThinPartFanTriangles ThinPartSideInterior ThinPartFanMeasure
local notation "R" => 𝓘(ℝ, ℝ)
local notation "C" => 𝓘(ℝ, ℂ)

/-- The literal pullback of dx/y on the original upper half-plane, using actual global derivatives. -/
def pullback (G : ℝ → ℍ) (t : ℝ) : ℝ := deriv (fun u => (G u).re) t/(G t).im

/-- Oriented integral of that actual one-form on a real parameter interval. -/
def edgeIntegral (G : ℝ → ℍ) (a b : ℝ) : ℝ := ∫ t in a..b,pullback G t

/-- A global real primitive on the actual radial Fermi line. -/
def phase (r : ℝ) : ℝ := Real.arctan (Real.sinh r)

/-- The actual increasing radial tangent's continuous Euclidean direction angle. -/
def tangentAngle (r : ℝ) : ℝ := -phase r

theorem vertical_re_derivative (a t : ℝ) :
    HasDerivAt (fun u => (verticalLine a u).re) 0 t := by
  convert hasDerivAt_const t a using 1
  funext u
  simp [verticalLine,UpperHalfPlane.vadd_re,ThinPartFermi.lift_re,ThinPartFermi.x]

theorem radial_re_derivative (a theta r : ℝ) :
    HasDerivAt (fun u => (radialLine a theta u).re) (Real.exp theta/(Real.cosh r)^2) r := by
  have hh := ((ThinPartCollarIntegrals.tanh_derivative r).const_mul (Real.exp theta)).const_add a
  convert hh using 1
  · funext u
    simp [radialLine,UpperHalfPlane.vadd_re,ThinPartFermi.lift_re,ThinPartFermi.x,ThinPartFermi.scale]
  · ring

theorem radial_im_derivative (a theta r : ℝ) :
    HasDerivAt (fun u => (radialLine a theta u).im)
      (-(Real.exp theta*Real.sinh r)/(Real.cosh r)^2) r := by
  have hh := (hasDerivAt_const r (Real.exp theta)).div (Real.hasDerivAt_cosh r)
    (ne_of_gt (Real.cosh_pos r))
  convert hh using 1
  · funext u
    simp [radialLine,UpperHalfPlane.vadd_im,ThinPartFermi.lift_im,ThinPartFermi.y,ThinPartFermi.scale]
  · ring

theorem phase_derivative (r : ℝ) : HasDerivAt phase (1/Real.cosh r) r := by
  have hh := (Real.hasDerivAt_sinh r).arctan
  have he : 1+(Real.sinh r)^2=(Real.cosh r)^2 := by nlinarith [Real.cosh_sq_sub_sinh_sq r]
  convert hh using 1
  · rfl
  · rw [he]
    field_simp

theorem angle_derivative (r : ℝ) : HasDerivAt tangentAngle (-(1/Real.cosh r)) r :=
  (phase_derivative r).neg

theorem vertical_pullback (a t : ℝ) : pullback (verticalLine a) t=0 := by
  rw [pullback,(vertical_re_derivative a t).deriv,zero_div]

theorem radial_pullback (a theta r : ℝ) : pullback (radialLine a theta) r=1/Real.cosh r := by
  rw [pullback,(radial_re_derivative a theta r).deriv]
  simp only [radialLine,UpperHalfPlane.vadd_im,ThinPartFermi.lift_im]
  dsimp [ThinPartFermi.y,ThinPartFermi.scale]
  field_simp [ne_of_gt (Real.exp_pos theta),ne_of_gt (Real.cosh_pos r)]

theorem vertical_integral (a s t : ℝ) : edgeIntegral (verticalLine a) s t=0 := by
  simp [edgeIntegral,vertical_pullback]

theorem radial_integral (a theta s t : ℝ) :
    edgeIntegral (radialLine a theta) s t=phase t-phase s := by
  simp only [edgeIntegral,radial_pullback]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => phase_derivative r)
    ((continuous_const.div Real.continuous_cosh (fun r => ne_of_gt (Real.cosh_pos r))).intervalIntegrable s t)

theorem radial_integral_turn (a theta s t : ℝ) :
    edgeIntegral (radialLine a theta) s t=tangentAngle s-tangentAngle t := by
  rw [radial_integral,tangentAngle,tangentAngle]
  ring

theorem angle_cos_sin (r : ℝ) :
    Real.cos (tangentAngle r)=1/Real.cosh r ∧ Real.sin (tangentAngle r)= -Real.tanh r := by
  have he : 1+(Real.sinh r)^2=(Real.cosh r)^2 := by nlinarith [Real.cosh_sq_sub_sinh_sq r]
  have hs : Real.sqrt (1+(Real.sinh r)^2)=Real.cosh r := by
    rw [he,Real.sqrt_sq_eq_abs,abs_of_pos (Real.cosh_pos r)]
  constructor
  · rw [tangentAngle,phase,Real.cos_neg,Real.cos_arctan,hs]
  · rw [tangentAngle,phase,Real.sin_neg,Real.sin_arctan,hs,Real.tanh_eq_sinh_div_cosh]

/-- These are the actual native tangent components, not the affine distance-coordinate coefficients. -/
theorem radial_velocity_angle (a theta r : ℝ) :
    (deriv (fun u => (radialLine a theta u).re) r/(radialLine a theta r).im,
      deriv (fun u => (radialLine a theta u).im) r/(radialLine a theta r).im)=
        (Real.cos (tangentAngle r),Real.sin (tangentAngle r)) := by
  apply Prod.ext
  · exact (radial_pullback a theta r).trans (angle_cos_sin r).1.symm
  · rw [(radial_im_derivative a theta r).deriv,(angle_cos_sin r).2]
    simp only [radialLine,UpperHalfPlane.vadd_im,ThinPartFermi.lift_im]
    dsimp [ThinPartFermi.y,ThinPartFermi.scale]
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp [ne_of_gt (Real.exp_pos theta),ne_of_gt (Real.cosh_pos r)]

/-- Both orientations and the coincident-parameter case use actual derivatives on the whole line. -/
theorem radial_affine_pullback (a theta s t u : ℝ) :
    pullback (fun v => radialLine a theta ((1-v)*s+v*t)) u=
      (t-s)/Real.cosh ((1-u)*s+u*t) := by
  have hf : HasDerivAt (fun v : ℝ => (1-v)*s+v*t) (t-s) u := by
    convert (((hasDerivAt_const u (1:ℝ)).sub (hasDerivAt_id u)).mul_const s).add
      ((hasDerivAt_id u).mul_const t) using 1
    · funext v; rfl
    · ring
  have hh := (radial_re_derivative a theta ((1-u)*s+u*t)).comp u hf
  have hhd : deriv (fun v => (radialLine a theta ((1-v)*s+v*t)).re) u=
      Real.exp theta/(Real.cosh ((1-u)*s+u*t))^2*(t-s) := hh.deriv
  rw [pullback,hhd]
  simp only [radialLine,UpperHalfPlane.vadd_im,ThinPartFermi.lift_im]
  dsimp [ThinPartFermi.y,ThinPartFermi.scale]
  field_simp [ne_of_gt (Real.exp_pos theta),ne_of_gt (Real.cosh_pos ((1-u)*s+u*t))]

theorem radial_affine_integral (a theta s t : ℝ) :
    edgeIntegral (fun u => radialLine a theta ((1-u)*s+u*t)) 0 1=phase t-phase s := by
  have hf (u : ℝ) : HasDerivAt (fun v : ℝ => (1-v)*s+v*t) (t-s) u := by
    convert (((hasDerivAt_const u (1:ℝ)).sub (hasDerivAt_id u)).mul_const s).add
      ((hasDerivAt_id u).mul_const t) using 1
    · funext v; rfl
    · ring
  have hd (u : ℝ) : HasDerivAt (fun v => phase ((1-v)*s+v*t))
      ((t-s)/Real.cosh ((1-u)*s+u*t)) u := by
    convert (phase_derivative ((1-u)*s+u*t)).comp u (hf u) using 1
    · funext v; rfl
    · ring
  have hc : Continuous (fun u : ℝ => (t-s)/Real.cosh ((1-u)*s+u*t)) :=
    continuous_const.div (Real.continuous_cosh.comp
      (((continuous_const.sub continuous_id).mul continuous_const).add (continuous_id.mul continuous_const)))
      (fun u => ne_of_gt (Real.cosh_pos _))
  simp only [edgeIntegral,radial_affine_pullback]
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := 1)
    (fun u _ => hd u) (hc.intervalIntegrable 0 1)
  simpa using hh

theorem vertical_affine_integral (a s t : ℝ) :
    edgeIntegral (fun u => verticalLine a ((1-u)*s+u*t)) 0 1=0 := by
  have he : (fun v : ℝ => (verticalLine a ((1-v)*s+v*t)).re)=fun _ => a := by
    funext v
    simp [verticalLine,UpperHalfPlane.vadd_re,ThinPartFermi.lift_re,ThinPartFermi.x]
  simp [edgeIntegral,pullback,he]

/-- A nonconstant actual unit-radius circle arc has a nonzero oriented one-form integral. -/
theorem genuine_arc_integral :
    edgeIntegral (radialLine 0 0) (-Real.arsinh 1) (Real.arsinh 1)=Real.pi/2 ∧
      edgeIntegral (radialLine 0 0) (Real.arsinh 1) (-Real.arsinh 1)= -Real.pi/2 := by
  simp only [radial_integral,phase,Real.sinh_neg,Real.sinh_arsinh,Real.arctan_neg,Real.arctan_one]
  constructor <;> ring

/-- The radial primitive is written in actual original endpoint coordinates. -/
theorem phase_endpoint (a theta r : ℝ) : phase r=
    Real.arctan (((radialLine a theta r).re-a)/(radialLine a theta r).im) := by
  apply congrArg Real.arctan
  simp only [radialLine,UpperHalfPlane.vadd_re,UpperHalfPlane.vadd_im,add_sub_cancel_left]
  exact (ThinPartFermi.lift_ratio 1 (r,theta)).symm

/-- The literal inverse-height coefficient has the full derivative giving the actual area density. -/
theorem height_derivative (y : ℝ) (hy : 0<y) :
    HasDerivAt (fun v : ℝ => 1/v) (-(1/y^2)) y := by
  convert (hasDerivAt_const y (1:ℝ)).div (hasDerivAt_id y) (ne_of_gt hy) using 1
  · funext v; rfl
  · dsimp <;> ring

theorem density_curl (z : ℍ) : ThinPartFermi.volumeDensity z=
    ENNReal.ofReal (-(deriv (fun y : ℝ => 1/y) z.im)) := by
  rw [ThinPartFermiVolume.density_eq_ofReal,(height_derivative z.im z.im_pos).deriv,neg_neg]

/-- The original library hyperbolic measure is the actual curl density in real coordinates. -/
theorem library_lintegral_curl (g : ThinPartFermi.Plane → ℝ≥0∞) :
    (∫⁻ z : ℍ,g (ThinPartFermiVolume.realCoordinates z))=
      ∫⁻ q in {q : ThinPartFermi.Plane | 0<q.2},
        ENNReal.ofReal (-(deriv (fun y : ℝ => 1/y) q.2))*g q := by
  rw [ThinPartFermiVolume.library_lintegral_real]
  apply setLIntegral_congr_fun (measurableSet_lt measurable_const measurable_snd)
  intro q hq
  dsimp only
  rw [(height_derivative q.2 hq).deriv,neg_neg]

/-- Actual real coordinate velocities, before any normalization. -/
def velocity (G : ℝ → ℍ) (t : ℝ) : ThinPartFermi.Plane :=
  (deriv (fun u => (G u).re) t,deriv (fun u => (G u).im) t)

/-- Normalized directions determine the original conformal metric pairing. -/
theorem metric_direction (z : ℍ) (v w : ThinPartFermi.Plane) (alpha beta : ℝ)
    (hv : (v.1/z.im,v.2/z.im)=(Real.cos alpha,Real.sin alpha))
    (hw : (w.1/z.im,w.2/z.im)=(Real.cos beta,Real.sin beta)) :
    ThinPartFermi.upperMetric z v w=Real.cos (alpha-beta) := by
  have h1 := (div_eq_iff z.im_ne_zero).mp (congrArg Prod.fst hv)
  have h2 := (div_eq_iff z.im_ne_zero).mp (congrArg Prod.snd hv)
  have h3 := (div_eq_iff z.im_ne_zero).mp (congrArg Prod.fst hw)
  have h4 := (div_eq_iff z.im_ne_zero).mp (congrArg Prod.snd hw)
  dsimp only [ThinPartFermi.upperMetric]
  rw [h1,h2,h3,h4,Real.cos_sub]
  field_simp

/-- Actual radial tangents at a common upstairs point have the claimed original metric angle pairing. -/
theorem radial_metric_direction (a theta r b phi s : ℝ)
    (hp : radialLine a theta r=radialLine b phi s) :
    ThinPartFermi.upperMetric (radialLine a theta r)
      (velocity (radialLine a theta) r) (velocity (radialLine b phi) s)=
        Real.cos (tangentAngle r-tangentAngle s) := by
  apply metric_direction
  · exact radial_velocity_angle a theta r
  · have hh := radial_velocity_angle b phi s
    rw [← hp] at hh
    exact hh

/-- Every actual point pair admits a minimizing spoke path with its literal oriented edge integral. -/
theorem pair_primitive_path (p q : ℍ) :
    ∃ H : ℝ → ℍ, ContMDiff R C ω H ∧ H 0=p ∧ H 1=q ∧
      conformalPathLength H=edist p q ∧ (∀ u∈Icc (0:ℝ) 1,H u∈spoke p q) ∧
      ((p.re=q.re ∧ edgeIntegral H 0 1=0) ∨
        ∃ a : ℝ, (p.re-a)^2+p.im^2=(q.re-a)^2+q.im^2 ∧
          edgeIntegral H 0 1=Real.arctan ((q.re-a)/q.im)-Real.arctan ((p.re-a)/p.im)) := by
  obtain ⟨a,u,v,hp,hq,hv⟩ := exists_fermi_line p q
  have hf (s t : ℝ) : ContMDiff R R ω (fun u : ℝ => (1-u)*s+u*t) :=
    (((contDiff_const.sub contDiff_id).mul contDiff_const).add
      (contDiff_id.mul contDiff_const) : ContDiff ℝ ω _).contMDiff
  rcases hv with ⟨hu,hv⟩ | hv
  · have he (w : ThinPartFermi.Plane) (hw : w.1=0) : ((0:ℝ),w.2)=w := Prod.ext hw.symm rfl
    have hpa : verticalLine a u.2=p := by
      change a +ᵥ ThinPartFermi.lift 1 (0,u.2)=p
      rw [he u hu]; exact hp
    have hqa : verticalLine a v.2=q := by
      change a +ᵥ ThinPartFermi.lift 1 (0,v.2)=q
      rw [he v hv]; exact hq
    refine ⟨fun t => verticalLine a ((1-t)*u.2+t*v.2),
      (verticalLine_laws a).2.1.comp (hf _ _),by simpa using hpa,by simpa using hqa,?_,?_,Or.inl ⟨?_,?_⟩⟩
    · simpa only [hpa,hqa] using (verticalLine_laws a).2.2 u.2 v.2
    · intro t ht
      simpa only [hpa,hqa] using model_affine_spoke (verticalLine a) (vertical_open_segment a)
        u.2 v.2 t ht.1 ht.2
    · rw [← hpa,← hqa]
      simp [verticalLine,UpperHalfPlane.vadd_re,ThinPartFermi.lift_re,ThinPartFermi.x]
    · exact vertical_affine_integral a u.2 v.2
  · have hpa : radialLine a u.2 u.1=p := hp
    have hqa : radialLine a u.2 v.1=q := by
      change a +ᵥ ThinPartFermi.lift 1 (v.1,u.2)=q
      rw [show (v.1,u.2)=v from Prod.ext rfl hv]; exact hq
    refine ⟨fun t => radialLine a u.2 ((1-t)*u.1+t*v.1),
      (radialLine_laws a u.2).2.1.comp (hf _ _),by simpa using hpa,by simpa using hqa,?_,?_,Or.inr ⟨a,?_,?_⟩⟩
    · simpa only [hpa,hqa] using (radialLine_laws a u.2).2.2 u.1 v.1
    · intro t ht
      simpa only [hpa,hqa] using model_affine_spoke (radialLine a u.2) (radial_open_segment a u.2)
        u.1 v.1 t ht.1 ht.2
    · have hc (r : ℝ) : ((radialLine a u.2 r).re-a)^2+(radialLine a u.2 r).im^2=(Real.exp u.2)^2 := by
        have hh : radialLine a u.2 r∈Set.range (radialLine a u.2) := mem_range_self r
        rwa [radialLine_range] at hh
      rw [← hpa,← hqa]
      exact (hc u.1).trans (hc v.1).symm
    · rw [radial_affine_integral,phase_endpoint a u.2 v.1,phase_endpoint a u.2 u.1,hpa,hqa]

theorem vertical_im_derivative (a t : ℝ) :
    HasDerivAt (fun u => (verticalLine a u).im) (Real.exp t) t := by
  convert Real.hasDerivAt_exp t using 1
  funext u
  simp [verticalLine,UpperHalfPlane.vadd_im,ThinPartFermi.lift_im,ThinPartFermi.y,ThinPartFermi.scale]

/-- The positive vertical tangent's direction is the actual angle pi/2. -/
theorem vertical_velocity_angle (a t : ℝ) :
    (deriv (fun u => (verticalLine a u).re) t/(verticalLine a t).im,
      deriv (fun u => (verticalLine a u).im) t/(verticalLine a t).im)=
        (Real.cos (Real.pi/2),Real.sin (Real.pi/2)) := by
  rw [(vertical_re_derivative a t).deriv,(vertical_im_derivative a t).deriv]
  simp [verticalLine,UpperHalfPlane.vadd_im,ThinPartFermi.lift_im,ThinPartFermi.y,ThinPartFermi.scale]

/-- The continuous increasing radial direction stays in the branch with positive horizontal component. -/
theorem angle_range (r : ℝ) : -(Real.pi/2)<tangentAngle r ∧ tangentAngle r<Real.pi/2 := by
  have hh := Real.arctan_mem_Ioo (Real.sinh r)
  dsimp [tangentAngle,phase]
  constructor <;> linarith [hh.1,hh.2]

theorem radial_unit_metric (a theta r : ℝ) :
    ThinPartFermi.upperMetric (radialLine a theta r)
      (velocity (radialLine a theta) r) (velocity (radialLine a theta) r)=1 := by
  simpa using radial_metric_direction a theta r a theta r rfl

theorem vertical_unit_metric (a t : ℝ) :
    ThinPartFermi.upperMetric (verticalLine a t)
      (velocity (verticalLine a) t) (velocity (verticalLine a) t)=1 := by
  have hh := metric_direction (verticalLine a t) (velocity (verticalLine a) t)
    (velocity (verticalLine a) t) (Real.pi/2) (Real.pi/2)
      (vertical_velocity_angle a t) (vertical_velocity_angle a t)
  simpa using hh

end Bolza.ThinPartEdgePrimitive
