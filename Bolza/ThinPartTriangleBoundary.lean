/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartTriangleStokes

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartTriangleBoundary
open Topology Set MeasureTheory
open scoped UpperHalfPlane ENNReal Matrix
open ThinPartFermi (Plane)
open ThinPartNativeHalfspaces ThinPartTriangleSquare ThinPartTriangleSquareArea ThinPartTriangleStokes
open ThinPartFanTriangles ThinPartEmbeddedCollar ThinPartAmbientCharts ThinPartCellSides

/-- The actual real/imaginary spoke parametrization, extended as a real map outside the interval. -/
def edgeMap (x p : ℍ) (r : ℝ) : Plane := realMap x p p (r,0)
/-- The literal dx/y coefficient along the actual coordinate spoke. -/
def edgeDensity (x p : ℍ) (r : ℝ) : ℝ := (p.re-x.re)/(edgeMap x p r).2
def edgeIntegral (x p : ℍ) : ℝ := ∫ r in (0:ℝ)..1,edgeDensity x p r

theorem edgeMap_height (x p : ℍ) (r : ℝ) (hr : r∈Icc (0:ℝ) 1) : 0<(edgeMap x p r).2 :=
  realMap_height x p p (r,0) ⟨⟨hr.1,by norm_num⟩,⟨hr.2,by norm_num⟩⟩

theorem edgeMap_coordinates (x p : ℍ) (r : ℝ) :
    edgeMap x p r=((1-r)*x.re+r*p.re,
      Real.sqrt ((1-r)*(x.re^2+x.im^2)+r*(p.re^2+p.im^2)-((1-r)*x.re+r*p.re)^2)) := by
  simp [edgeMap,realMap,chart,coordinates]

/-- Horizontal derivative is the actual original-coordinate velocity. -/
theorem edgeMap_re_derivative (x p : ℍ) (r : ℝ) :
    HasDerivAt (fun u => (edgeMap x p u).1) (p.re-x.re) r := by
  have h := (((hasDerivAt_const r (1:ℝ)).sub (hasDerivAt_id r)).mul_const x.re).add
    ((hasDerivAt_id r).mul_const p.re)
  convert h using 1
  · funext u
    rw [edgeMap_coordinates]
    rfl
  · ring

/-- The boundary coefficients are precisely deriv(x)/y for these actual spoke curves. -/
theorem edgeDensity_pullback (x p : ℍ) (r : ℝ) :
    edgeDensity x p r=deriv (fun u => (edgeMap x p u).1) r/(edgeMap x p r).2 := by
  rw [(edgeMap_re_derivative x p r).deriv]
  rfl

theorem edgeMap_original (x p : ℍ) (r : ℝ) (hr : r∈Icc (0:ℝ) 1) :
    edgeMap x p r=ThinPartFermiVolume.realCoordinates
      (ThinPartNativeHalfspaces.interpolate x p r hr.1 hr.2) := by
  apply Prod.ext
  · simp [edgeMap_coordinates,ThinPartFermiVolume.realCoordinates,
      ThinPartNativeHalfspaces.interpolate,ThinPartNativeHalfspaces.fromCoordinates,
      coordinates]
  · simp [edgeMap_coordinates,ThinPartFermiVolume.realCoordinates,
      ThinPartNativeHalfspaces.interpolate,ThinPartNativeHalfspaces.fromCoordinates,
      coordinates]

theorem coefficient_edges (x p q : ℍ) (r : ℝ) :
    coefficientA x p q (r,0)=edgeDensity x p r ∧
      coefficientA x p q (r,1)=edgeDensity x q r ∧
      coefficientB x p q (1,r)=edgeDensity p q r ∧ coefficientB x p q (0,r)=0 := by
  have he : realMap x p q (1,r)=edgeMap p q r := by
    simp [realMap,edgeMap,chart]
  constructor
  · simp [coefficientA,numeratorA,edgeDensity,edgeMap,realMap,chart,coordinates]
  constructor
  · simp [coefficientA,numeratorA,edgeDensity,edgeMap,realMap,chart,coordinates]
  constructor
  · rw [coefficientB,numeratorB,he]
    simp [edgeDensity,coordinates]
  · simp [coefficientB,numeratorB]

/-- Counterclockwise boundary is the three actual directed spoke integrals; the fourth edge vanishes. -/
theorem boundary_edges (x p q : ℍ) :
    boundary x p q=edgeIntegral x p+edgeIntegral p q-edgeIntegral x q := by
  unfold boundary edgeIntegral
  have h0 : (fun r => coefficientA x p q (r,0))=edgeDensity x p :=
    funext (fun r => (coefficient_edges x p q r).1)
  have h1 : (fun r => coefficientA x p q (r,1))=edgeDensity x q :=
    funext (fun r => (coefficient_edges x p q r).2.1)
  have hb : (fun r => coefficientB x p q (1,r))=edgeDensity p q :=
    funext (fun r => (coefficient_edges x p q r).2.2.1)
  have hz : (fun r => coefficientB x p q (0,r))=(fun _ => (0:ℝ)) :=
    funext (fun r => (coefficient_edges x p q r).2.2.2)
  rw [h0,h1,hb,hz]
  simp only [intervalIntegral.integral_zero]
  ring

theorem triangle_stokes_edges (x p q : ℍ) (hd : 0<determinant x p q) :
    ((volume : Measure ℍ) (ThinPartFanTriangles.triangle x p q)).toReal=
      edgeIntegral x p+edgeIntegral p q-edgeIntegral x q := by
  rw [triangle_stokes_positive x p q hd,boundary_edges]

/-- The real center of the actual circle through distinct horizontal endpoints. -/
def circleCenter (x p : ℍ) : ℝ :=
  ((p.re^2+p.im^2)-(x.re^2+x.im^2))/(2*(p.re-x.re))
/-- An actual circle phase, with no outgoing-direction pi shift silently included. -/
def edgePhase (x p : ℍ) (r : ℝ) : ℝ :=
  Real.arctan (((edgeMap x p r).1-circleCenter x p)/(edgeMap x p r).2)

theorem edgeMap_im_derivative (x p : ℍ) (r : ℝ) (hr : r∈Icc (0:ℝ) 1) :
    HasDerivAt (fun u => (edgeMap x p u).2)
      (((p.re^2+p.im^2)-(x.re^2+x.im^2)-2*(edgeMap x p r).1*(p.re-x.re))/(2*(edgeMap x p r).2)) r := by
  have hp : HasDerivAt (fun u : ℝ => (u,(0:ℝ))) (1,0) r := by
    have hf : HasFDerivAt (fun u : ℝ => (u,(0:ℝ)))
        ((ContinuousLinearMap.id ℝ ℝ).prod 0) r :=
      (hasFDerivAt_id r).prodMk (hasFDerivAt_const (0:ℝ) r)
    simpa using hf.hasDerivAt
  have hh := ((realMap_hasFDerivAt x p p (r,0)
    ⟨⟨hr.1,by norm_num⟩,⟨hr.2,by norm_num⟩⟩).snd).comp_hasDerivAt r
      hp
  convert hh using 1
  · rfl
  · simp [edgeMap,realDifferential_apply,realMatrix,chartMatrix,coordinates,realMap]

theorem edgePhase_derivative (x p : ℍ) (hd : p.re≠x.re) (r : ℝ) (hr : r∈Icc (0:ℝ) 1) :
    HasDerivAt (edgePhase x p) (edgeDensity x p r) r := by
  have hy := ne_of_gt (edgeMap_height x p r hr)
  have hd' : p.re-x.re≠0 := sub_ne_zero.mpr hd
  have hh := (((edgeMap_re_derivative x p r).sub_const (circleCenter x p)).div
    (edgeMap_im_derivative x p r hr) hy).arctan
  convert hh using 1
  · rfl
  · dsimp [edgeDensity,circleCenter]
    field_simp [hy,hd']
    ring

theorem edgeDensity_intervalIntegrable (x p : ℍ) : IntervalIntegrable (edgeDensity x p) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le (by norm_num : (0:ℝ)≤1)]
  exact continuousOn_const.div (((realMap_continuous x p p).comp
    (continuous_id.prodMk continuous_const)).snd.continuousOn)
    (fun r hr => ne_of_gt (edgeMap_height x p r hr))

/-- The literal geodesic boundary integral has an explicit endpoint arctan primitive. -/
theorem edgeIntegral_circle (x p : ℍ) (hd : p.re≠x.re) :
    edgeIntegral x p=edgePhase x p 1-edgePhase x p 0 := by
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r hr => edgePhase_derivative x p hd r (by simpa using hr)) (edgeDensity_intervalIntegrable x p)

/-- Vertical and coincident endpoints retain their genuine zero horizontal one-form integral. -/
theorem edgeIntegral_vertical (x p : ℍ) (hd : p.re=x.re) : edgeIntegral x p=0 := by
  simp [edgeIntegral,edgeDensity,hd]


theorem edgeMap_endpoints (x p : ℍ) :
    edgeMap x p 0=ThinPartFermiVolume.realCoordinates x ∧
      edgeMap x p 1=ThinPartFermiVolume.realCoordinates p := by
  constructor <;> apply Prod.ext <;>
    simp [edgeMap_coordinates,ThinPartFermiVolume.realCoordinates,
      Real.sqrt_sq_eq_abs,abs_of_pos x.im_pos,abs_of_pos p.im_pos]

/-- Endpoint primitive in the actual original coordinates, including the vertical case. -/
def endpointIntegral (x p : ℍ) : ℝ :=
  if p.re=x.re then 0 else
    Real.arctan ((p.re-circleCenter x p)/p.im)-Real.arctan ((x.re-circleCenter x p)/x.im)

theorem edgeIntegral_endpoints (x p : ℍ) : edgeIntegral x p=endpointIntegral x p := by
  by_cases hd : p.re=x.re
  · rw [edgeIntegral_vertical x p hd,endpointIntegral,if_pos hd]
  · rw [edgeIntegral_circle x p hd,endpointIntegral,if_neg hd]
    simp only [edgePhase,(edgeMap_endpoints x p).1,(edgeMap_endpoints x p).2,
      ThinPartFermiVolume.realCoordinates,Complex.measurableEquivRealProd_apply,
      UpperHalfPlane.coe_re,UpperHalfPlane.coe_im]

theorem circleCenter_reverse (x p : ℍ) : circleCenter p x=circleCenter x p := by
  unfold circleCenter
  by_cases hd : p.re=x.re
  · simp [hd]
  · field_simp [sub_ne_zero.mpr hd,sub_ne_zero.mpr (Ne.symm hd)]
    ring

theorem edgeIntegral_reverse (x p : ℍ) : edgeIntegral p x= -edgeIntegral x p := by
  rw [edgeIntegral_endpoints,edgeIntegral_endpoints]
  unfold endpointIntegral
  by_cases hd : p.re=x.re
  · simp [hd]
  · rw [if_neg hd,if_neg (Ne.symm hd),circleCenter_reverse]
    ring

/-- Actual triangle Stokes with all three edges traversed cyclically. -/
theorem triangle_stokes_cyclic (x p q : ℍ) (hd : 0<determinant x p q) :
    ((volume : Measure ℍ) (ThinPartFanTriangles.triangle x p q)).toReal=
      edgeIntegral x p+edgeIntegral p q+edgeIntegral q x := by
  rw [triangle_stokes_edges x p q hd,edgeIntegral_reverse q x]
  ring

/-- An explicit endpoint formula for the original actual triangle area in positive orientation. -/
theorem triangle_area_endpoints (x p q : ℍ) (hd : 0<determinant x p q) :
    ((volume : Measure ℍ) (ThinPartFanTriangles.triangle x p q)).toReal=
      endpointIntegral x p+endpointIntegral p q+endpointIntegral q x := by
  rw [triangle_stokes_cyclic x p q hd,edgeIntegral_endpoints,edgeIntegral_endpoints,edgeIntegral_endpoints]

/-- The signed square Stokes formula handles the opposite traversal as well. -/
theorem triangle_stokes_negative (x p q : ℍ) (hd : determinant x p q<0) :
    ((volume : Measure ℍ) (ThinPartFanTriangles.triangle x p q)).toReal= -boundary x p q := by
  rw [triangle_area_integral x p q (ne_of_lt hd)]
  calc
    _ = ∫ t in square,-(t.1*determinant x p q/(2*(realMap x p q t).2^3)) := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro t ht
      rw [density,abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos ht.1.1 hd.le)]
      ring
    _ = _ := by rw [integral_neg,square_stokes]

/-- No coherent choice of endpoint orientation is needed for the actual absolute boundary area law. -/
theorem triangle_area_absolute_boundary (x p q : ℍ) (hd : determinant x p q≠0) :
    ((volume : Measure ℍ) (ThinPartFanTriangles.triangle x p q)).toReal=|boundary x p q| := by
  rcases lt_or_gt_of_ne hd with hn|hp
  · have he := triangle_stokes_negative x p q hn
    have hb : boundary x p q≤0 := by linarith [ENNReal.toReal_nonneg (a := (volume : Measure ℍ) (ThinPartFanTriangles.triangle x p q))]
    rw [abs_of_nonpos hb]
    exact he
  · have he := triangle_stokes_positive x p q hp
    rw [abs_of_nonneg (he ▸ ENNReal.toReal_nonneg)]
    exact he

theorem triangle_area_absolute_endpoints (x p q : ℍ) (hd : determinant x p q≠0) :
    ((volume : Measure ℍ) (ThinPartFanTriangles.triangle x p q)).toReal=
      |endpointIntegral x p+endpointIntegral p q+endpointIntegral q x| := by
  rw [triangle_area_absolute_boundary x p q hd,boundary_edges,edgeIntegral_endpoints,
    edgeIntegral_endpoints,edgeIntegral_endpoints]
  rw [← edgeIntegral_endpoints q x,edgeIntegral_reverse,edgeIntegral_endpoints]
  congr 1


/-- Actual volume, not just its real projection, is the absolute cyclic endpoint integral. -/
theorem triangle_volume_endpoints (x p q : ℍ) (hd : determinant x p q≠0) :
    (volume : Measure ℍ) (triangle x p q)=
      ENNReal.ofReal |endpointIntegral x p+endpointIntegral p q+endpointIntegral q x| := by
  rw [← triangle_area_absolute_endpoints x p q hd]
  exact (ENNReal.ofReal_toReal (triangle_compact x p q).measure_lt_top.ne).symm

/-- The whole actual quotient area is a finite side sum of derived three-edge endpoint primitives. -/
theorem quotient_endpoint_area (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) :
    ThinPartAmbientVolume.metricVolume Γ h univ=
      ∑' g : sides Γ x, ENNReal.ofReal
        |endpointIntegral x (sideStart Γ h x g)+
          endpointIntegral (sideStart Γ h x g) (sideEnd Γ h x g)+
          endpointIntegral (sideEnd Γ h x g) x| := by
  rw [quotient_triangle_area Γ h x]
  exact tsum_congr (fun g => triangle_volume_endpoints x _ _ (side_determinant_ne Γ h x g))

end Bolza.ThinPartTriangleBoundary
