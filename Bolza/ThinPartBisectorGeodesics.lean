/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartNativeHalfspaces

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartBisectorGeodesics
open Topology Set
open scoped UpperHalfPlane ContDiff Manifold
open ThinPartFermiPaths ThinPartFermi ThinPartFermiCovering ThinPartHyperbolicDistance ThinPartNativeHalfspaces
local notation "R" => 𝓘(ℝ, ℝ)
local notation "C" => 𝓘(ℝ, ℂ)

def verticalLine (a t : ℝ) : ℍ := a +ᵥ lift 1 (0,t)

def radialLine (a theta r : ℝ) : ℍ := a +ᵥ lift 1 (r,theta)

/-- The actual translated vertical line is analytic, isometric and minimizing on every affine subsegment. -/
theorem verticalLine_laws (a : ℝ) :
    Isometry (verticalLine a) ∧ ContMDiff R C ω (verticalLine a) ∧
      ∀ s t : ℝ, conformalPathLength (fun u => verticalLine a ((1-u)*s+u*t)) =
        edist (verticalLine a s) (verticalLine a t) := by
  refine ⟨?_,?_,?_⟩
  · apply Isometry.of_dist_eq
    intro s t
    change dist (a +ᵥ lift 1 (0,s)) (a +ᵥ lift 1 (0,t)) = dist s t
    rw [(UpperHalfPlane.isometry_real_vadd a).dist_eq,vertical_dist,Real.dist_eq]
  · have hf : ContDiff ℝ ω (fun t : ℝ => ((0:ℝ),t)) :=
      contDiff_const.prodMk contDiff_id
    exact (translate_analytic a).comp ((lift_analytic 1).comp hf.contMDiff)
  · intro s t
    have he : (fun u => verticalLine a ((1-u)*s+u*t)) =
        fermiPath a (0,s) ((0,t)-(0,s)) := by
      funext u
      dsimp only [verticalLine,fermiPath]
      apply congrArg (fun p : Plane => a +ᵥ lift 1 p)
      apply Prod.ext <;> dsimp <;> ring
    rw [he]
    exact fermi_line_length a (0,s) (0,t) (Or.inl ⟨rfl,rfl⟩)

/-- The actual translated radial line is analytic, isometric and minimizing on every affine subsegment. -/
theorem radialLine_laws (a theta : ℝ) :
    Isometry (radialLine a theta) ∧ ContMDiff R C ω (radialLine a theta) ∧
      ∀ s t : ℝ, conformalPathLength (fun u => radialLine a theta ((1-u)*s+u*t)) =
        edist (radialLine a theta s) (radialLine a theta t) := by
  refine ⟨?_,?_,?_⟩
  · apply Isometry.of_dist_eq
    intro s t
    change dist (a +ᵥ lift 1 (s,theta)) (a +ᵥ lift 1 (t,theta)) = dist s t
    rw [(UpperHalfPlane.isometry_real_vadd a).dist_eq,radial_dist,Real.dist_eq]
  · have hf : ContDiff ℝ ω (fun r : ℝ => (r,theta)) :=
      contDiff_id.prodMk contDiff_const
    exact (translate_analytic a).comp ((lift_analytic 1).comp hf.contMDiff)
  · intro s t
    have he : (fun u => radialLine a theta ((1-u)*s+u*t)) =
        fermiPath a (s,theta) ((t,theta)-(s,theta)) := by
      funext u
      dsimp only [radialLine,fermiPath]
      apply congrArg (fun p : Plane => a +ᵥ lift 1 p)
      apply Prod.ext <;> dsimp <;> ring
    rw [he]
    exact fermi_line_length a (s,theta) (t,theta) (Or.inr rfl)

/-- The fixed angular Fermi coordinate has its literal Euclidean circle radius. -/
theorem lift_circle (r theta : ℝ) :
    (lift 1 (r,theta)).re^2+(lift 1 (r,theta)).im^2=(Real.exp theta)^2 := by
  have hs := inverse_scale_sq (lift 1 (r,theta))
  have hm : (lift 1 (r,theta)).im*Real.cosh (radius (lift 1 (r,theta))) =
      Real.exp theta := by
    rw [radius_lift,lift_im]
    change (scale 1 theta/Real.cosh r)*Real.cosh r=Real.exp theta
    rw [div_mul_cancel₀ _ (ne_of_gt (Real.cosh_pos r))]
    simp [scale]
  rw [hm] at hs
  exact hs.symm

/-- The entire vertical line is covered, with no endpoint or compactness restriction. -/
theorem verticalLine_range (a : ℝ) : range (verticalLine a) = {z : ℍ | z.re=a} := by
  ext z
  constructor
  · rintro ⟨t,rfl⟩
    simp [verticalLine,UpperHalfPlane.vadd_re,lift_re,x]
  · intro hz
    change z.re=a at hz
    let z0 : ℍ := (-a) +ᵥ z
    have hr : radius z0=0 := by
      simp [radius,z0,UpperHalfPlane.vadd_re,UpperHalfPlane.vadd_im,hz]
    refine ⟨(inverse 1 z0).2,?_⟩
    change a +ᵥ lift 1 (0,(inverse 1 z0).2)=z
    have hp : (0,(inverse 1 z0).2)=inverse 1 z0 := by
      apply Prod.ext
      · exact hr.symm
      · rfl
    rw [hp,inverse_right 1 one_ne_zero]
    simp [z0]

/-- The entire upper real-center circle is the range of one actual radial Fermi line. -/
theorem radialLine_range (a theta : ℝ) : range (radialLine a theta) =
    {z : ℍ | (z.re-a)^2+z.im^2=(Real.exp theta)^2} := by
  ext z
  constructor
  · rintro ⟨r,rfl⟩
    change ((a +ᵥ lift 1 (r,theta)).re-a)^2+
      (a +ᵥ lift 1 (r,theta)).im^2=(Real.exp theta)^2
    rw [UpperHalfPlane.vadd_re,UpperHalfPlane.vadd_im]
    convert lift_circle r theta using 1 <;> ring
  · intro hz
    change (z.re-a)^2+z.im^2=(Real.exp theta)^2 at hz
    let z0 : ℍ := (-a) +ᵥ z
    have hn : z0.re^2+z0.im^2=(Real.exp theta)^2 := by
      dsimp only [z0]
      simp only [UpperHalfPlane.vadd_re,UpperHalfPlane.vadd_im]
      convert hz using 1 <;> ring
    have hs := (inverse_scale_sq z0).trans hn
    have hm : z0.im*Real.cosh (radius z0)=Real.exp theta :=
      (sq_eq_sq₀ (mul_pos z0.im_pos (Real.cosh_pos _)).le (Real.exp_pos theta).le).mp hs
    have ht : (inverse 1 z0).2=theta := by
      change Real.log (z0.im*Real.cosh (radius z0))/1=theta
      rw [hm,Real.log_exp,div_one]
    refine ⟨radius z0,?_⟩
    change a +ᵥ lift 1 (radius z0,theta)=z
    have hp : (radius z0,theta)=inverse 1 z0 := by
      apply Prod.ext
      · rfl
      · exact ht.symm
    rw [hp,inverse_right 1 one_ne_zero]
    simp [z0]

/-- The actual bisector construction retains its explicit vertical or radial model. -/
theorem bisector_line_model (x y : ℍ) (hxy : y≠x) :
    (∃ a : ℝ, range (verticalLine a) = {z | dist z x=dist z y}) ∨
      ∃ a theta : ℝ, range (radialLine a theta) = {z | dist z x=dist z y} := by
  by_cases hh : y.im=x.im
  · have hr : y.re≠x.re := by
      intro he
      exact hxy (UpperHalfPlane.ext (Complex.ext he hh))
    refine Or.inl ⟨(x.re+y.re)/2,?_⟩
    rw [verticalLine_range]
    ext z
    exact (bisector_vertical z x y hh hr).symm
  · let radiusSq := circleRadiusSq x y
    have hR : 0<radiusSq := circle_radius_positive x y hh
    let theta := Real.log (Real.sqrt radiusSq)
    have he : (Real.exp theta)^2=radiusSq := by
      dsimp [theta]
      rw [Real.exp_log (Real.sqrt_pos.mpr hR),Real.sq_sqrt hR.le]
    refine Or.inr ⟨circleCenter x y,theta,?_⟩
    rw [radialLine_range]
    ext z
    rw [he]
    exact (bisector_circle z x y hh).symm

/-- Every distinct-anchor actual bisector has a full analytic isometric parametrization
whose affine subsegments attain the actual conformal/native endpoint distance. -/
theorem bisector_parametrization (x y : ℍ) (hxy : y≠x) :
    ∃ G : ℝ → ℍ, Isometry G ∧ ContMDiff R C ω G ∧
      range G = {z | dist z x=dist z y} ∧
      ∀ s t : ℝ, conformalPathLength (fun u => G ((1-u)*s+u*t)) = edist (G s) (G t) := by
  rcases bisector_line_model x y hxy with ⟨a,ha⟩ | ⟨a,theta,ha⟩
  · exact ⟨verticalLine a,(verticalLine_laws a).1,(verticalLine_laws a).2.1,ha,
      (verticalLine_laws a).2.2⟩
  · exact ⟨radialLine a theta,(radialLine_laws a theta).1,(radialLine_laws a theta).2.1,ha,
      (radialLine_laws a theta).2.2⟩

/-- The genuine bisector of i and 1+i has a nonconstant unit-speed minimizing line. -/
theorem genuine_vertical_bisector :
    range (verticalLine (1/2)) =
      {z | dist z UpperHalfPlane.I=dist z ThinPartIsometryAnalytic.sideAnchor} ∧
      dist (verticalLine (1/2) 0) (verticalLine (1/2) 1)=1 := by
  constructor
  · rw [verticalLine_range]
    ext z
    have hh : ThinPartIsometryAnalytic.sideAnchor.im=UpperHalfPlane.I.im := by
      norm_num [ThinPartIsometryAnalytic.sideAnchor]
    have hr : ThinPartIsometryAnalytic.sideAnchor.re≠UpperHalfPlane.I.re := by
      norm_num [ThinPartIsometryAnalytic.sideAnchor]
    have he := bisector_vertical z UpperHalfPlane.I ThinPartIsometryAnalytic.sideAnchor hh hr
    norm_num [ThinPartIsometryAnalytic.sideAnchor] at he
    exact he.symm
  · have hd := (verticalLine_laws (1/2)).1.dist_eq (0 : ℝ) 1
    norm_num [Real.dist_eq] at hd
    exact hd

end Bolza.ThinPartBisectorGeodesics
