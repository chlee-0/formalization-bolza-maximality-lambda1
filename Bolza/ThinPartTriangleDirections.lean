/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartTriangleBoundary

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartTriangleDirections
open Topology Set MeasureTheory
open scoped UpperHalfPlane ENNReal
open ThinPartFermi (Plane)
open ThinPartTriangleBoundary

/-- Actual original-coordinate velocity of the coordinate spoke. -/
def velocity (x p : ℍ) (r : ℝ) : Plane :=
  (deriv (fun u => (edgeMap x p u).1) r,deriv (fun u => (edgeMap x p u).2) r)

/-- A continuous tangent-angle lift along each directed edge, retaining the negative traversal pi shift. -/
def angle (x p : ℍ) (r : ℝ) : ℝ :=
  if x.re<p.re then -edgePhase x p r else
    if p.re<x.re then Real.pi-edgePhase x p r else
      if x.im<p.im then Real.pi/2 else -Real.pi/2

def direction (x p : ℍ) (r : ℝ) : Plane := (Real.cos (angle x p r),Real.sin (angle x p r))

/-- Explicit nonnegative Euclidean speed of the actual edge; positivity is derived for distinct endpoints. -/
def scale (x p : ℍ) (r : ℝ) : ℝ :=
  if p.re=x.re then |(velocity x p r).2| else
    |p.re-x.re| * Real.sqrt (1+(((edgeMap x p r).1-circleCenter x p)/(edgeMap x p r).2)^2)

theorem velocity_formula (x p : ℍ) (r : ℝ) (hr : r∈Icc (0:ℝ) 1) :
    velocity x p r=(p.re-x.re,
      ((p.re^2+p.im^2)-(x.re^2+x.im^2)-2*(edgeMap x p r).1*(p.re-x.re))/(2*(edgeMap x p r).2)) := by
  rw [velocity,(edgeMap_re_derivative x p r).deriv,(edgeMap_im_derivative x p r hr).deriv]

theorem velocity_circle (x p : ℍ) (hd : p.re≠x.re) (r : ℝ) (hr : r∈Icc (0:ℝ) 1) :
    velocity x p r=(p.re-x.re,-(p.re-x.re)*(((edgeMap x p r).1-circleCenter x p)/(edgeMap x p r).2)) := by
  rw [velocity_formula x p r hr]
  apply Prod.ext
  · rfl
  · dsimp [circleCenter]
    field_simp [sub_ne_zero.mpr hd,ne_of_gt (edgeMap_height x p r hr)]
    ring

theorem velocity_vertical (x p : ℍ) (hd : p.re=x.re) (r : ℝ) (hr : r∈Icc (0:ℝ) 1) :
    velocity x p r=(0,(p.im^2-x.im^2)/(2*(edgeMap x p r).2)) := by
  rw [velocity_formula x p r hr,hd]
  simp

/-- The constructed direction is the actual velocity direction, including both vertical orientations. -/
theorem velocity_direction (x p : ℍ) (r : ℝ) (hr : r∈Icc (0:ℝ) 1) :
    velocity x p r=scale x p r • direction x p r := by
  by_cases he : p.re=x.re
  · rw [scale,if_pos he,velocity_vertical x p he r hr]
    have hxp : ¬x.re<p.re := by simp [he]
    have hpx : ¬p.re<x.re := by simp [he]
    by_cases hi : x.im<p.im
    · have hv : 0<(p.im^2-x.im^2)/(2*(edgeMap x p r).2) :=
        div_pos (by nlinarith [x.im_pos,p.im_pos]) (mul_pos (by norm_num) (edgeMap_height x p r hr))
      simp [direction,angle,hxp,hpx,hi,abs_of_pos hv]
    · have hv : (p.im^2-x.im^2)/(2*(edgeMap x p r).2)≤0 :=
        div_nonpos_of_nonpos_of_nonneg (by nlinarith [x.im_pos,p.im_pos,le_of_not_gt hi])
          (mul_pos (by norm_num) (edgeMap_height x p r hr)).le
      simp [direction,angle,hxp,hpx,hi,abs_of_nonpos hv,neg_div]
  · rw [velocity_circle x p he r hr,scale,if_neg he]
    have hp : 0<Real.sqrt (1+(((edgeMap x p r).1-circleCenter x p)/(edgeMap x p r).2)^2) :=
      Real.sqrt_pos.mpr (by positivity)
    by_cases hx : x.re<p.re
    · apply Prod.ext <;>
        simp [direction,angle,hx,edgePhase,Real.cos_arctan,Real.sin_arctan,
          abs_of_pos (sub_pos.mpr hx)] <;> field_simp [ne_of_gt hp] <;> ring
    · have hx' : p.re<x.re := lt_of_le_of_ne (le_of_not_gt hx) he
      apply Prod.ext <;>
        simp [direction,angle,hx,hx',edgePhase,Real.cos_sub,Real.sin_sub,
          Real.cos_arctan,Real.sin_arctan,abs_of_neg (sub_neg.mpr hx')] <;>
        field_simp [ne_of_gt hp] <;> ring

/-- Every actual nonconstant spoke has positive speed at every admitted parameter. -/
theorem scale_pos (x p : ℍ) (hne : x≠p) (r : ℝ) (hr : r∈Icc (0:ℝ) 1) : 0<scale x p r := by
  by_cases he : p.re=x.re
  · have hi : p.im≠x.im := by
      intro hi
      apply hne
      exact UpperHalfPlane.ext_re_im he.symm hi.symm
    rw [scale,if_pos he,velocity_vertical x p he r hr]
    dsimp only
    apply abs_pos.mpr
    apply div_ne_zero
    · intro hz
      have hh : p.im=x.im := by nlinarith [x.im_pos,p.im_pos]
      exact hi hh
    · exact ne_of_gt (mul_pos (by norm_num) (edgeMap_height x p r hr))
  · rw [scale,if_neg he]
    exact mul_pos (abs_pos.mpr (sub_ne_zero.mpr he)) (Real.sqrt_pos.mpr (by positivity))

/-- Both actual traversal branches have the same primitive-to-tangent turning law. -/
theorem integral_turn (x p : ℍ) :
    edgeIntegral x p=angle x p 0-angle x p 1 := by
  by_cases hx : x.re<p.re
  · rw [edgeIntegral_circle x p (ne_of_gt hx)]
    simp only [angle,if_pos hx]
    ring
  · by_cases hx' : p.re<x.re
    · rw [edgeIntegral_circle x p (ne_of_lt hx')]
      simp only [angle,if_neg hx,if_pos hx']
      ring
    · have he : p.re=x.re := le_antisymm (le_of_not_gt hx) (le_of_not_gt hx')
      rw [edgeIntegral_vertical x p he]
      simp [angle,hx,hx']

/-- The actual original hyperbolic unit tangent at the initial endpoint. -/
def outgoing (x p : ℍ) : Plane := x.im • direction x p 0

theorem outgoing_velocity (x p : ℍ) :
    velocity x p 0=(scale x p 0/x.im) • outgoing x p := by
  rw [velocity_direction x p 0 (by constructor <;> norm_num),outgoing,smul_smul]
  rw [div_mul_cancel₀ _ x.im_ne_zero]

theorem outgoing_unit (x p : ℍ) : ThinPartFermi.upperMetric x (outgoing x p) (outgoing x p)=1 := by
  dsimp [outgoing,direction,ThinPartFermi.upperMetric]
  have hh := Real.cos_sq_add_sin_sq (angle x p 0)
  field_simp [x.im_ne_zero]
  nlinarith

theorem outgoing_pairing (x p q : ℍ) :
    ThinPartFermi.upperMetric x (outgoing x p) (outgoing x q)=Real.cos (angle x p 0-angle x q 0) := by
  dsimp [outgoing,direction,ThinPartFermi.upperMetric]
  rw [Real.cos_sub]
  field_simp [x.im_ne_zero]

/-- This corner is defined by the actual original metric on actual unit outgoing velocities. -/
def corner (x p q : ℍ) : ℝ :=
  Real.arccos (ThinPartFermi.upperMetric x (outgoing x p) (outgoing x q))

theorem corner_cos (x p q : ℍ) :
    Real.cos (corner x p q)=ThinPartFermi.upperMetric x (outgoing x p) (outgoing x q) := by
  rw [corner,outgoing_pairing]
  exact Real.cos_arccos (Real.neg_one_le_cos _) (Real.cos_le_one _)

theorem velocity_endpoint (x p : ℍ) :
    velocity x p 0=(p.re-x.re,
      ((p.re^2+p.im^2)-(x.re^2+x.im^2)-2*x.re*(p.re-x.re))/(2*x.im)) := by
  rw [velocity_formula x p 0 (by constructor <;> norm_num),(edgeMap_endpoints x p).1]
  simp [ThinPartFermiVolume.realCoordinates]

/-- Actual outgoing tangents have the same orientation as the nondegenerate coordinate triangle. -/
theorem endpoint_determinant (x p q : ℍ) :
    (velocity x p 0).1*(velocity x q 0).2-(velocity x p 0).2*(velocity x q 0).1=
      ThinPartTriangleSquare.determinant x p q/(2*x.im) := by
  rw [velocity_endpoint,velocity_endpoint]
  dsimp [ThinPartTriangleSquare.determinant,ThinPartNativeHalfspaces.coordinates]
  field_simp [x.im_ne_zero]
  ring


theorem angle_derivative (x p : ℍ) (r : ℝ) (hr : r∈Icc (0:ℝ) 1) :
    HasDerivAt (angle x p) (-edgeDensity x p r) r := by
  by_cases hx : x.re<p.re
  · convert (edgePhase_derivative x p (ne_of_gt hx) r hr).neg using 1
    funext u
    simp [angle,hx]
  · by_cases hx' : p.re<x.re
    · convert ((hasDerivAt_const r Real.pi).sub (edgePhase_derivative x p (ne_of_lt hx') r hr)) using 1
      · funext u
        simp [angle,hx,hx']
      · ring
    · have he : p.re=x.re := le_antisymm (le_of_not_gt hx) (le_of_not_gt hx')
      convert hasDerivAt_const r (if x.im<p.im then Real.pi/2 else -Real.pi/2) using 1
      · funext u
        simp [angle,hx,hx']
      · simp [edgeDensity,he]

theorem determinant_cyclic (x p q : ℍ) :
    ThinPartTriangleSquare.determinant p q x=ThinPartTriangleSquare.determinant x p q := by
  dsimp [ThinPartTriangleSquare.determinant]
  ring

/-- Genuine nondegeneracy supplies distinct vertices, rather than a nonzero-velocity premise. -/
theorem determinant_vertices (x p q : ℍ) (hd : ThinPartTriangleSquare.determinant x p q≠0) :
    x≠p ∧ x≠q ∧ p≠q := by
  constructor
  · intro he
    apply hd
    rw [he]
    simp [ThinPartTriangleSquare.determinant]
  constructor
  · intro he
    apply hd
    rw [he]
    simp [ThinPartTriangleSquare.determinant]
  · intro he
    apply hd
    rw [he]
    dsimp [ThinPartTriangleSquare.determinant]
    ring

/-- Actual outgoing metric directions inherit the strict left orientation from the actual triangle. -/
theorem outgoing_sin_pos (x p q : ℍ) (hd : 0<ThinPartTriangleSquare.determinant x p q) :
    0<Real.sin (angle x q 0-angle x p 0) := by
  have hv := determinant_vertices x p q (ne_of_gt hd)
  have hs := mul_pos (scale_pos x p hv.1 0 (by constructor <;> norm_num))
    (scale_pos x q hv.2.1 0 (by constructor <;> norm_num))
  have he := endpoint_determinant x p q
  rw [velocity_direction x p 0 (by constructor <;> norm_num),
    velocity_direction x q 0 (by constructor <;> norm_num)] at he
  have he' : scale x p 0*scale x q 0*Real.sin (angle x q 0-angle x p 0)=
      ThinPartTriangleSquare.determinant x p q/(2*x.im) := by
    rw [Real.sin_sub]
    dsimp [direction] at he
    linear_combination he
  have hp : 0<scale x p 0*scale x q 0*Real.sin (angle x q 0-angle x p 0) := by
    rw [he']
    exact div_pos hd (mul_pos (by norm_num) x.im_pos)
  by_contra hn
  have hh := mul_nonpos_of_nonneg_of_nonpos hs.le (le_of_not_gt hn)
  linarith

/-- Each actual nondegenerate oriented corner is strictly between zero and pi in the original metric. -/
theorem corner_strict (x p q : ℍ) (hd : 0<ThinPartTriangleSquare.determinant x p q) :
    0<corner x p q ∧ corner x p q<Real.pi := by
  have hs := outgoing_sin_pos x p q hd
  have hsq := sq_pos_of_pos hs
  have hsum := Real.sin_sq_add_cos_sq (angle x q 0-angle x p 0)
  have hl := Real.neg_one_le_cos (angle x q 0-angle x p 0)
  have hu := Real.cos_le_one (angle x q 0-angle x p 0)
  have hc : Real.cos (angle x p 0-angle x q 0)=Real.cos (angle x q 0-angle x p 0) := by
    rw [Real.cos_sub,Real.cos_sub]
    ring
  rw [corner,outgoing_pairing,hc]
  exact ⟨Real.arccos_pos.mpr (by nlinarith),Real.arccos_lt_pi.mpr (by nlinarith)⟩

theorem three_corners_strict (x p q : ℍ) (hd : 0<ThinPartTriangleSquare.determinant x p q) :
    (0<corner x p q ∧ corner x p q<Real.pi) ∧
      (0<corner p q x ∧ corner p q x<Real.pi) ∧
      (0<corner q x p ∧ corner q x p<Real.pi) := by
  refine ⟨corner_strict x p q hd,corner_strict p q x ?_,corner_strict q x p ?_⟩
  · rwa [determinant_cyclic]
  · rwa [determinant_cyclic,determinant_cyclic]

/-- Stokes is the sum of actual continuous tangent-lift decreases along the three directed edges. -/
theorem triangle_area_edge_turns (x p q : ℍ) (hd : 0<ThinPartTriangleSquare.determinant x p q) :
    ((volume : Measure ℍ) (ThinPartFanTriangles.triangle x p q)).toReal=
      (angle x p 0-angle x p 1)+(angle p q 0-angle p q 1)+(angle q x 0-angle q x 1) := by
  rw [triangle_stokes_cyclic x p q hd,integral_turn,integral_turn,integral_turn]

/-- Incoming and reversed outgoing coordinate velocities are literally negatives. -/
theorem endpoint_velocity_reverse (x p : ℍ) : velocity x p 1= -velocity p x 0 := by
  rw [velocity_formula x p 1 (by constructor <;> norm_num),velocity_endpoint,
    (edgeMap_endpoints x p).2]
  simp [ThinPartFermiVolume.realCoordinates,Complex.measurableEquivRealProd_apply]
  ring

theorem velocity_norm_sq (x p : ℍ) (r : ℝ) (hr : r∈Icc (0:ℝ) 1) :
    (velocity x p r).1^2+(velocity x p r).2^2=(scale x p r)^2 := by
  rw [velocity_direction x p r hr]
  dsimp [direction]
  have hh := Real.cos_sq_add_sin_sq (angle x p r)
  nlinarith [sq_nonneg (scale x p r)]

theorem endpoint_scale_reverse (x p : ℍ) (hne : x≠p) : scale x p 1=scale p x 0 := by
  have h1 := velocity_norm_sq x p 1 (by constructor <;> norm_num)
  have h0 := velocity_norm_sq p x 0 (by constructor <;> norm_num)
  rw [endpoint_velocity_reverse] at h1
  simp only [Prod.fst_neg,Prod.snd_neg,neg_sq] at h1
  have hs := scale_pos x p hne 1 (by constructor <;> norm_num)
  have ht := scale_pos p x (Ne.symm hne) 0 (by constructor <;> norm_num)
  nlinarith

/-- The two actual endpoint directions differ by reversal, irrespective of the chosen real-angle lift. -/
theorem endpoint_direction_reverse (x p : ℍ) (hne : x≠p) : direction x p 1= -direction p x 0 := by
  have hs := ne_of_gt (scale_pos x p hne 1 (by constructor <;> norm_num))
  have hv := endpoint_velocity_reverse x p
  rw [velocity_direction x p 1 (by constructor <;> norm_num),
    velocity_direction p x 0 (by constructor <;> norm_num),← endpoint_scale_reverse x p hne] at hv
  have h1 := congrArg Prod.fst hv
  have h2 := congrArg Prod.snd hv
  apply Prod.ext
  · dsimp only [Prod.smul_fst,Prod.fst_neg,smul_eq_mul] at h1 ⊢
    apply (mul_left_cancel₀ hs)
    simpa only [mul_neg] using h1
  · dsimp only [Prod.smul_snd,Prod.snd_neg,smul_eq_mul] at h2 ⊢
    apply (mul_left_cancel₀ hs)
    simpa only [mul_neg] using h2

end Bolza.ThinPartTriangleDirections
