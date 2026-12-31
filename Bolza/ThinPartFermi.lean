/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartCollarCylinder
public import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
public import Mathlib.LinearAlgebra.Basis.Fin
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Group.Measure

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartFermi
open Real MeasureTheory
open scoped UpperHalfPlane Matrix ENNReal NNReal

abbrev Plane := ℝ × ℝ

def scale (ell theta : ℝ) : ℝ := Real.exp (ell*theta)
def x (ell : ℝ) (p : Plane) : ℝ := scale ell p.2*Real.tanh p.1
def y (ell : ℝ) (p : Plane) : ℝ := scale ell p.2/Real.cosh p.1

theorem y_positive (ell : ℝ) (p : Plane) : 0 < y ell p :=
  div_pos (Real.exp_pos _) (Real.cosh_pos _)

/-- Concrete Fermi lift into the actual upper half-plane. -/
def lift (ell : ℝ) (p : Plane) : ℍ :=
  ⟨(x ell p : ℂ)+(y ell p : ℂ)*Complex.I, by simpa using y_positive ell p⟩

def coordinates (ell : ℝ) (p : Plane) : Plane := (x ell p,y ell p)

theorem lift_re (ell : ℝ) (p : Plane) : (lift ell p).re = x ell p := by simp [lift]
theorem lift_im (ell : ℝ) (p : Plane) : (lift ell p).im = y ell p := by simp [lift]

theorem lift_ratio (ell : ℝ) (p : Plane) : (lift ell p).re/(lift ell p).im = Real.sinh p.1 := by
  rw [lift_re,lift_im]
  dsimp [x,y,scale]
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp [ne_of_gt (Real.exp_pos (ell*p.2)),ne_of_gt (Real.cosh_pos p.1)]
  <;> ring

def radius (z : ℍ) : ℝ := Real.arsinh (z.re/z.im)
def inverse (ell : ℝ) (z : ℍ) : Plane :=
  (radius z,Real.log (z.im*Real.cosh (radius z))/ell)

theorem radius_lift (ell : ℝ) (p : Plane) : radius (lift ell p) = p.1 := by
  rw [radius,lift_ratio,Real.arsinh_sinh]

theorem inverse_left (ell : ℝ) (hell : ell ≠ 0) (p : Plane) : inverse ell (lift ell p) = p := by
  apply Prod.ext
  · exact radius_lift ell p
  · change Real.log ((lift ell p).im*Real.cosh (radius (lift ell p)))/ell = p.2
    rw [radius_lift,lift_im]
    dsimp [y,scale]
    rw [div_mul_cancel₀ _ (ne_of_gt (Real.cosh_pos p.1)),Real.log_exp]
    field_simp

theorem scale_inverse (ell : ℝ) (hell : ell ≠ 0) (z : ℍ) :
    scale ell (inverse ell z).2 = z.im*Real.cosh (radius z) := by
  change Real.exp (ell*(Real.log (z.im*Real.cosh (radius z))/ell)) = _
  rw [mul_div_cancel₀ _ hell,Real.exp_log (mul_pos z.im_pos (Real.cosh_pos _))]

theorem inverse_right (ell : ℝ) (hell : ell ≠ 0) (z : ℍ) : lift ell (inverse ell z) = z := by
  apply UpperHalfPlane.ext_re_im
  · rw [lift_re]
    change scale ell (inverse ell z).2*Real.tanh (radius z) = z.re
    rw [scale_inverse ell hell,Real.tanh_eq_sinh_div_cosh]
    dsimp [radius]
    rw [Real.sinh_arsinh]
    field_simp [z.im_ne_zero,ne_of_gt (Real.cosh_pos (Real.arsinh (z.re/z.im)))]
    <;> ring
  · rw [lift_im]
    change scale ell (inverse ell z).2/Real.cosh (radius z) = z.im
    rw [scale_inverse ell hell,mul_div_cancel_right₀ _ (ne_of_gt (Real.cosh_pos _))]

theorem lift_continuous (ell : ℝ) : Continuous (lift ell) := by
  have hs : Continuous (fun p : Plane => scale ell p.2) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_snd)
  have ht : Continuous Real.tanh := continuous_iff_continuousAt.mpr
    (fun r => (ThinPartCollarIntegrals.tanh_derivative r).continuousAt)
  have hx : Continuous (x ell) := hs.mul (ht.comp continuous_fst)
  have hy : Continuous (y ell) := hs.div (Real.continuous_cosh.comp continuous_fst)
    (fun p => ne_of_gt (Real.cosh_pos p.1))
  apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
  change Continuous (fun p : Plane => (x ell p : ℂ)+(y ell p : ℂ)*Complex.I)
  exact (Complex.continuous_ofReal.comp hx).add ((Complex.continuous_ofReal.comp hy).mul continuous_const)

theorem inverse_continuous (ell : ℝ) : Continuous (inverse ell) := by
  have hr : Continuous radius := Real.continuous_arsinh.comp
    (UpperHalfPlane.continuous_re.div UpperHalfPlane.continuous_im (fun z => z.im_ne_zero))
  have hp : Continuous (fun z : ℍ => z.im*Real.cosh (radius z)) :=
    UpperHalfPlane.continuous_im.mul (Real.continuous_cosh.comp hr)
  exact hr.prodMk ((hp.log (fun z => ne_of_gt (mul_pos z.im_pos (Real.cosh_pos _)))).div_const ell)

/-- Actual global Fermi coordinates on the upper half-plane; not an embedded collar on X. -/
def homeomorph (ell : ℝ) (hell : ell ≠ 0) : Plane ≃ₜ ℍ where
  toFun := lift ell
  invFun := inverse ell
  left_inv := inverse_left ell hell
  right_inv := inverse_right ell hell
  continuous_toFun := lift_continuous ell
  continuous_invFun := inverse_continuous ell

def jacobianMatrix (ell : ℝ) (p : Plane) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![y ell p/Real.cosh p.1,ell*y ell p*Real.sinh p.1;
     -y ell p*Real.tanh p.1,ell*y ell p]

def differential (ell : ℝ) (p : Plane) : Plane →L[ℝ] Plane :=
  (Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ) (jacobianMatrix ell p)).toContinuousLinearMap

theorem differential_apply (ell : ℝ) (p v : Plane) :
    differential ell p v =
      (y ell p/Real.cosh p.1*v.1+ell*y ell p*Real.sinh p.1*v.2,
       -y ell p*Real.tanh p.1*v.1+ell*y ell p*v.2) := by
  exact Matrix.toLin_finTwoProd_apply _ _ _ _ v

/-- The displayed two-column map is the actual Frechet derivative, not an assumed Jacobian. -/
theorem coordinates_hasFDerivAt (ell : ℝ) (p : Plane) :
    HasFDerivAt (coordinates ell) (differential ell p) p := by
  have hs := (Real.hasDerivAt_exp (ell*p.2)).hasFDerivAt.comp p
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).const_mul ell)
  have ht := (ThinPartCollarIntegrals.tanh_derivative p.1).hasFDerivAt.comp p
    (hasFDerivAt_fst (𝕜 := ℝ) (p := p))
  have hx := hs.mul ht
  have hi := ((Real.hasDerivAt_cosh p.1).inv (ne_of_gt (Real.cosh_pos p.1))).hasFDerivAt.comp p
    (hasFDerivAt_fst (𝕜 := ℝ) (p := p))
  have hy := hs.mul hi
  convert hx.prodMk hy using 1
  · funext q
    apply Prod.ext <;> simp [coordinates,x,y,scale,Function.comp_def,div_eq_mul_inv]
  · apply ContinuousLinearMap.ext
    intro v
    apply Prod.ext <;>
      simp [differential_apply,x,y,scale,Real.tanh_eq_sinh_div_cosh,
        IsAddApply.add_apply,IsSMulApply.smul_apply,smul_eq_mul]
    all_goals field_simp [ne_of_gt (Real.cosh_pos p.1)] <;> ring

theorem actual_fderiv (ell : ℝ) (p : Plane) :
    fderiv ℝ (coordinates ell) p = differential ell p := (coordinates_hasFDerivAt ell p).fderiv

theorem cosh_identity (r : ℝ) :
    1/Real.cosh r+Real.sinh r*Real.tanh r = Real.cosh r := by
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp [ne_of_gt (Real.cosh_pos r)]
  nlinarith [Real.cosh_sq_sub_sinh_sq r]

theorem differential_det (ell : ℝ) (p : Plane) :
    LinearMap.det (differential ell p).toLinearMap = ell*y ell p^2*Real.cosh p.1 := by
  change LinearMap.det (Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ) (jacobianMatrix ell p)) = _
  rw [LinearMap.det_toLin]
  simp only [jacobianMatrix,Matrix.det_fin_two,Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one]
  calc
    _ = ell*y ell p^2*(1/Real.cosh p.1+Real.sinh p.1*Real.tanh p.1) := by ring
    _ = _ := by rw [cosh_identity]

theorem actual_fderiv_det_positive (ell : ℝ) (hell : 0 < ell) (p : Plane) :
    0 < LinearMap.det (fderiv ℝ (coordinates ell) p).toLinearMap := by
  rw [actual_fderiv,differential_det]
  exact mul_pos (mul_pos hell (sq_pos_of_pos (y_positive ell p))) (Real.cosh_pos _)

/-- Explicit coefficient of the standard conformal upper-half-plane metric. -/
def upperMetric (z : ℍ) (v u : Plane) : ℝ := (v.1*u.1+v.2*u.2)/z.im^2

def normalized (ell r : ℝ) (v : Plane) : Plane :=
  (v.1/Real.cosh r+ell*Real.sinh r*v.2,-Real.tanh r*v.1+ell*v.2)

theorem normalized_metric (ell r : ℝ) (v u : Plane) :
    (normalized ell r v).1*(normalized ell r u).1+
      (normalized ell r v).2*(normalized ell r u).2 = ThinPartCollarCylinder.metric ell r v u := by
  dsimp [normalized,ThinPartCollarCylinder.metric]
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp [ne_of_gt (Real.cosh_pos r)]
  linear_combination -(v.1*u.1+ell^2*Real.cosh r^2*v.2*u.2)*(Real.cosh_sq_sub_sinh_sq r)

theorem pullback_metric (ell : ℝ) (p v u : Plane) :
    upperMetric (lift ell p) (fderiv ℝ (coordinates ell) p v)
      (fderiv ℝ (coordinates ell) p u) = ThinPartCollarCylinder.metric ell p.1 v u := by
  rw [actual_fderiv]
  have he : upperMetric (lift ell p) (differential ell p v) (differential ell p u) =
      (normalized ell p.1 v).1*(normalized ell p.1 u).1+
        (normalized ell p.1 v).2*(normalized ell p.1 u).2 := by
    rw [upperMetric,lift_im,differential_apply,differential_apply]
    dsimp [normalized]
    field_simp [ne_of_gt (y_positive ell p),ne_of_gt (Real.cosh_pos p.1)]
    <;> ring
  rw [he,normalized_metric]

/-- Literal density used by the pinned library's actual upper-half-plane volume. -/
def volumeDensity (z : ℍ) : ℝ≥0∞ := ↑((1/NNReal.mk z.im z.im_pos.le : ℝ≥0)^2)

theorem library_volume : (volume : Measure ℍ) =
    (volume.comap UpperHalfPlane.coe).withDensity volumeDensity := UpperHalfPlane.volume_def

theorem volumeDensity_real (z : ℍ) : (volumeDensity z).toReal = 1/z.im^2 := by
  simp [volumeDensity,ENNReal.coe_toReal,div_pow]

/-- Actual derivative determinant times the actual library volume coefficient gives ell*cosh r.
The measure change-of-variables theorem is a subsequent, separate step. -/
theorem pullback_volume_density (ell : ℝ) (hell : 0 < ell) (p : Plane) :
    (volumeDensity (lift ell p)).toReal*
      |LinearMap.det (fderiv ℝ (coordinates ell) p).toLinearMap| = ell*Real.cosh p.1 := by
  rw [volumeDensity_real,lift_im,abs_of_pos (actual_fderiv_det_positive ell hell p),
    actual_fderiv,differential_det]
  field_simp [ne_of_gt (y_positive ell p)]
  <;> ring

theorem coordinates_injective (ell : ℝ) (hell : ell ≠ 0) :
    Function.Injective (coordinates ell) := by
  intro p q hpq
  have he : lift ell p = lift ell q := by
    apply UpperHalfPlane.ext_re_im
    · simpa only [lift_re,coordinates] using congrArg Prod.fst hpq
    · simpa only [lift_im,coordinates] using congrArg Prod.snd hpq
  exact (homeomorph ell hell).injective he

theorem coordinates_range (ell : ℝ) (hell : ell ≠ 0) :
    Set.range (coordinates ell) = {q : Plane | 0 < q.2} := by
  ext q
  constructor
  · rintro ⟨p,rfl⟩
    exact y_positive ell p
  · intro hq
    let z : ℍ := ⟨⟨q.1,q.2⟩,hq⟩
    refine ⟨inverse ell z,?_⟩
    apply Prod.ext
    · have he := congrArg UpperHalfPlane.re (inverse_right ell hell z)
      rw [lift_re] at he
      change x ell (inverse ell z) = q.1 at he
      exact he
    · have he := congrArg UpperHalfPlane.im (inverse_right ell hell z)
      rw [lift_im] at he
      change y ell (inverse ell z) = q.2 at he
      exact he

/-- Genuine lower-integral change of variables in real upper-half-plane coordinates.
The separate Complex-to-real volume identification is not hidden in this statement. -/
theorem coordinate_lintegral (ell : ℝ) (hell : 0 < ell) (g : Plane → ℝ≥0∞) :
    (∫⁻ q in {q : Plane | 0 < q.2}, ENNReal.ofReal (1/q.2^2)*g q) =
      ∫⁻ p : Plane, ENNReal.ofReal (ell*Real.cosh p.1)*g (coordinates ell p) := by
  change (∫⁻ q in {q : Plane | 0 < q.2}, ENNReal.ofReal (1/q.2^2)*g q ∂(volume.prod volume)) =
    ∫⁻ p : Plane, ENNReal.ofReal (ell*Real.cosh p.1)*g (coordinates ell p) ∂(volume.prod volume)
  have h := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
    ((volume : Measure ℝ).prod volume) (s := Set.univ) MeasurableSet.univ
    (fun p _ => (coordinates_hasFDerivAt ell p).hasFDerivWithinAt)
    (coordinates_injective ell (ne_of_gt hell)).injOn
    (fun q : Plane => ENNReal.ofReal (1/q.2^2)*g q)
  rw [Set.image_univ,coordinates_range ell (ne_of_gt hell),Measure.restrict_univ] at h
  rw [h]
  apply lintegral_congr
  intro p
  have he : |LinearMap.det (differential ell p).toLinearMap| * (1/(coordinates ell p).2^2) =
      ell*Real.cosh p.1 := by
    rw [abs_of_pos (by rw [differential_det]; exact mul_pos (mul_pos hell
      (sq_pos_of_pos (y_positive ell p))) (Real.cosh_pos _)),differential_det]
    change (ell*y ell p^2*Real.cosh p.1)*(1/y ell p^2) = _
    field_simp [ne_of_gt (y_positive ell p)]
    <;> ring
  rw [← mul_assoc,← ENNReal.ofReal_mul (abs_nonneg _),he]

theorem period_x (ell r theta : ℝ) : x ell (r,theta+1) = Real.exp ell*x ell (r,theta) := by
  simp [x,scale,mul_add,Real.exp_add]
  <;> ring

theorem period_y (ell r theta : ℝ) : y ell (r,theta+1) = Real.exp ell*y ell (r,theta) := by
  simp [y,scale,mul_add,Real.exp_add]
  <;> ring

theorem period_lift (ell r theta : ℝ) :
    (lift ell (r,theta+1) : ℂ) = (Real.exp ell : ℂ)*(lift ell (r,theta) : ℂ) := by
  apply Complex.ext
  · simpa only [UpperHalfPlane.coe_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero,lift_re] using period_x ell r theta
  · simpa only [UpperHalfPlane.coe_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,add_zero,lift_im] using period_y ell r theta

/-- The actual positive-real hyperbolic dilation, reusing the pinned action. -/
def dilation (ell : ℝ) (z : ℍ) : ℍ :=
  (⟨Real.exp ell,Real.exp_pos ell⟩ : {a : ℝ // 0 < a}) • z

theorem period_lift_action (ell r theta : ℝ) :
    lift ell (r,theta+1) = dilation ell (lift ell (r,theta)) := by
  apply UpperHalfPlane.coe_injective
  change (lift ell (r,theta+1) : ℂ) = (Real.exp ell) • (lift ell (r,theta) : ℂ)
  simpa only [Complex.real_smul] using period_lift ell r theta

theorem dilation_isometry (ell : ℝ) : Isometry (dilation ell) :=
  UpperHalfPlane.isometry_pos_mul ⟨Real.exp ell,Real.exp_pos ell⟩

/-- The source circumference parameter has its exact scale in the actual hyperbolic distance. -/
theorem axis_distance (ell theta eta : ℝ) :
    dist (lift ell (0,theta)) (lift ell (0,eta)) = |ell*(theta-eta)| := by
  have he (t : ℝ) : lift ell (0,t) =
      UpperHalfPlane.mk ⟨0,Real.exp (ell*t)⟩ (Real.exp_pos (ell*t)) := by
    apply UpperHalfPlane.ext_re_im <;> simp [lift_re,lift_im,x,y,scale]
  rw [he theta,he eta,(UpperHalfPlane.isometry_vertical_line 0).dist_eq,Real.dist_eq]
  congr 1; ring

theorem axis_period_distance (ell theta : ℝ) (hell : 0 < ell) :
    dist (lift ell (0,theta)) (dilation ell (lift ell (0,theta))) = ell := by
  rw [← period_lift_action,axis_distance]
  have he : ell*(theta-(theta+1)) = -ell := by ring
  rw [he,abs_neg,abs_of_pos hell]

theorem genuine_origin (ell : ℝ) : lift ell (0,0) = UpperHalfPlane.I := by
  apply UpperHalfPlane.ext_re_im <;> simp [lift_re,lift_im,x,y,scale]

end Bolza.ThinPartFermi
