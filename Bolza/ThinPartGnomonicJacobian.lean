/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartGnomonicChamber
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartGnomonicJacobian
open Set Topology Filter MeasureTheory
open scoped ContDiff Matrix ENNReal
open ThinPartGnomonicChamber
open ThinPartFermi (Plane)
local notation "Φ" => ThinPartRealModel.coordinates
local notation "D" => ThinPartChamberTopology.domain
local notation "T" => Φ '' D

def H (w : Plane) : ℝ := Real.sqrt (1+(w.1*w.1+w.2*w.2))
def projectPlane (w : Plane) : Plane := (w.1/(H w+1),w.2/(H w+1))
def polarPlane (p : Plane) : Plane := (p.1,p.1*Real.tan p.2)
def point (p : Plane) : Plane := Φ (chamberPoint p)

theorem H_eq (w : Plane) : H w=height ((Φ).symm w) := by
  simp [H,height,ThinPartRealModel.coordinates,Complex.normSq_apply]
theorem H_pos (w : Plane) : 0<H w := by rw [H_eq]; exact height_pos _
theorem H_sq (w : Plane) : H w^2=1+w.1^2+w.2^2 := by
  rw [H,Real.sq_sqrt (by nlinarith [sq_nonneg w.1,sq_nonneg w.2])]
  ring

def projectMatrix (w : Plane) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1/(H w+1)-w.1^2/(H w*(H w+1)^2),-w.1*w.2/(H w*(H w+1)^2);
    -w.1*w.2/(H w*(H w+1)^2),1/(H w+1)-w.2^2/(H w*(H w+1)^2)]
def projectDifferential (w : Plane) : Plane →L[ℝ] Plane :=
  (Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ) (projectMatrix w)).toContinuousLinearMap

theorem project_hasFDerivAt (w : Plane) : HasFDerivAt projectPlane (projectDifferential w) w := by
  have hx := hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := w)
  have hy := hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := w)
  have hh := (((hx.mul hx).add (hy.mul hy)).const_add 1).sqrt
    (by nlinarith [sq_nonneg w.1,sq_nonneg w.2] : 1+(w.1*w.1+w.2*w.2)≠0)
  have hh' : HasFDerivAt H _ w := hh
  have hd := hh'.add_const 1
  have hn : H w+1≠0 := ne_of_gt (by linarith [H_pos w])
  have hi := (hasDerivAt_inv hn).comp_hasFDerivAt w hd
  convert (hx.mul hi).prodMk (hy.mul hi) using 1
  · funext v; simp [projectPlane,div_eq_mul_inv]
  · apply ContinuousLinearMap.ext
    intro v
    change (Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ) (projectMatrix w)) v=_
    rw [projectMatrix,Matrix.toLin_finTwoProd_apply]
    apply Prod.ext <;>
      simp [H,
        IsAddApply.add_apply,IsSMulApply.smul_apply,smul_eq_mul] <;>
      field_simp [ne_of_gt (H_pos w),hn] <;> ring

theorem project_determinant (w : Plane) :
    LinearMap.det (projectDifferential w).toLinearMap=1/(H w*(H w+1)^2) := by
  change LinearMap.det (Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ) (projectMatrix w))=_
  rw [LinearMap.det_toLin,Matrix.det_fin_two]
  simp only [projectMatrix,Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one]
  have hh := (H_pos w).ne'
  have hd : H w+1≠0 := ne_of_gt (by linarith [H_pos w])
  field_simp
  nlinarith [H_sq w]

theorem cos_pos (p : Plane) (hp : p∈rectangle) : 0<Real.cos p.2 :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [hp.2.1,Real.pi_pos],by linarith [hp.2.2,Real.pi_pos]⟩

def polarMatrix (p : Plane) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1,0;Real.tan p.2,p.1/Real.cos p.2^2]
def polarDifferential (p : Plane) : Plane →L[ℝ] Plane :=
  (Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ) (polarMatrix p)).toContinuousLinearMap

theorem polar_hasFDerivAt (p : Plane) (hp : p∈rectangle) :
    HasFDerivAt polarPlane (polarDifferential p) p := by
  have hs := hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)
  have ht := hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)
  have htan := (Real.hasDerivAt_tan (cos_pos p hp).ne').comp_hasFDerivAt p ht
  convert hs.prodMk (hs.mul htan) using 1
  · rfl
  · apply ContinuousLinearMap.ext
    intro v
    change (Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ) (polarMatrix p)) v=_
    rw [polarMatrix,Matrix.toLin_finTwoProd_apply]
    apply Prod.ext <;> simp [IsAddApply.add_apply,
      IsSMulApply.smul_apply,smul_eq_mul] <;> ring

theorem polar_determinant (p : Plane) :
    LinearMap.det (polarDifferential p).toLinearMap=p.1/Real.cos p.2^2 := by
  change LinearMap.det (Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ) (polarMatrix p))=_
  rw [LinearMap.det_toLin]
  simp [polarMatrix,Matrix.det_fin_two]

theorem rectangle_open : IsOpen rectangle := isOpen_Ioo.prod isOpen_Ioo

theorem point_eq (p : Plane) (hp : p∈rectangle) : point p=projectPlane (polarPlane p) := by
  rw [point,chamberPoint_eq p hp]
  obtain ⟨hx,hy⟩ := project_components (polar p)
  change ((project (polar p)).re,(project (polar p)).im)=_
  rw [projectPlane,H_eq]
  exact Prod.ext hx hy

def differential (p : Plane) : Plane →L[ℝ] Plane :=
  (projectDifferential (polarPlane p)).comp (polarDifferential p)
def jacobian (p : Plane) : ℝ :=
  p.1/(Real.cos p.2^2*H (polarPlane p)*(H (polarPlane p)+1)^2)

theorem point_hasFDerivAt (p : Plane) (hp : p∈rectangle) :
    HasFDerivAt point (differential p) p := by
  apply ((project_hasFDerivAt (polarPlane p)).comp p (polar_hasFDerivAt p hp)).congr_of_eventuallyEq
  filter_upwards [rectangle_open.mem_nhds hp] with q hq
  exact point_eq q hq

theorem determinant (p : Plane) : LinearMap.det (differential p).toLinearMap=jacobian p := by
  change LinearMap.det ((projectDifferential (polarPlane p)).toLinearMap.comp (polarDifferential p).toLinearMap)=_
  rw [LinearMap.det_comp,project_determinant,polar_determinant]
  unfold jacobian
  simp [div_eq_mul_inv,mul_inv_rev,mul_comm,mul_left_comm,mul_assoc]

theorem jacobian_pos (p : Plane) (hp : p∈rectangle) : 0<jacobian p := by
  exact div_pos hp.1.1 (mul_pos (mul_pos (sq_pos_of_pos (cos_pos p hp)) (H_pos _))
    (sq_pos_of_pos (by linarith [H_pos (polarPlane p)])))

theorem point_image : point '' rectangle=T := by
  change (Φ ∘ chamberPoint) '' rectangle=T
  rw [Set.image_comp,chamberPoint_bijOn.image_eq]

theorem point_injOn : Set.InjOn point rectangle := by
  intro p hp q hq he
  exact chamberPoint_bijOn.injOn hp hq ((Φ).injective he)

/-- Actual planar Bochner substitution; no Jacobian or integral law is supplied. -/
theorem coordinate_integral (f : Plane → ℝ) :
    (∫ z in T,f z)=(∫ p in rectangle,jacobian p*f (point p)) := by
  rw [←point_image]
  have hc := integral_image_eq_integral_abs_det_fderiv_smul ((volume : Measure ℝ).prod volume)
    rectangle_open.measurableSet
    (fun p hp => (point_hasFDerivAt p hp).hasFDerivWithinAt) point_injOn f
  refine hc.trans (setIntegral_congr_fun rectangle_open.measurableSet ?_)
  intro p hp
  change |LinearMap.det (differential p).toLinearMap| * f (point p)=_
  rw [determinant,abs_of_pos (jacobian_pos p hp)]

theorem coordinate_integrable_iff (f : Plane → ℝ) :
    IntegrableOn f T ↔ IntegrableOn (fun p => jacobian p*f (point p)) rectangle := by
  rw [←point_image]
  have hc := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul ((volume : Measure ℝ).prod volume)
    rectangle_open.measurableSet
    (fun p hp => (point_hasFDerivAt p hp).hasFDerivWithinAt) point_injOn f
  refine hc.trans (integrableOn_congr_fun ?_ rectangle_open.measurableSet)
  intro p hp
  change |LinearMap.det (differential p).toLinearMap| * f (point p)=_
  rw [determinant,abs_of_pos (jacobian_pos p hp)]

/-- The same actual change of variables for arbitrary nonnegative densities. -/
theorem coordinate_lintegral (f : Plane → ℝ≥0∞) :
    (∫⁻ z in T,f z)=(∫⁻ p in rectangle,ENNReal.ofReal (jacobian p)*f (point p)) := by
  rw [←point_image]
  have hc := lintegral_image_eq_lintegral_abs_det_fderiv_mul ((volume : Measure ℝ).prod volume)
    rectangle_open.measurableSet
    (fun p hp => (point_hasFDerivAt p hp).hasFDerivWithinAt) point_injOn f
  refine hc.trans (setLIntegral_congr_fun rectangle_open.measurableSet ?_)
  intro p hp
  change ENNReal.ofReal |LinearMap.det (differential p).toLinearMap| * f (point p)=_
  rw [determinant,abs_of_pos (jacobian_pos p hp)]

theorem H_polar (p : Plane) (hp : p∈rectangle) :
    H (polarPlane p)=Real.sqrt (1+(p.1/Real.cos p.2)^2) := by
  unfold H polarPlane
  congr 1
  rw [Real.tan_eq_sin_div_cos]
  field_simp [(cos_pos p hp).ne']
  nlinarith [Real.sin_sq_add_cos_sq p.2]

/-- Round sphere METRIC/area coefficient in the actual stereographic plane. -/
def roundDensity (z : Plane) : ℝ := 4/(1+Complex.normSq ((Φ).symm z))^2
/-- The literal real area weight documented by chamber_point's certificate code. -/
def roundWeight (p : Plane) : ℝ :=
  (p.1/Real.cos p.2)/(Real.sqrt (1+(p.1/Real.cos p.2)^2)^3*Real.cos p.2)

theorem round_density_jacobian (p : Plane) (hp : p∈rectangle) :
    roundDensity (point p)*jacobian p=roundWeight p := by
  have hh : H (polarPlane p)=height (polar p) := by rw [H_eq]; rfl
  have hs : 1+Complex.normSq (chamberPoint p)=
      2*H (polarPlane p)/(H (polarPlane p)+1) := by
    rw [chamberPoint_eq p hp,hh]
    exact project_sum _
  change 4/(1+Complex.normSq (chamberPoint p))^2*jacobian p=_
  rw [hs,roundWeight,←H_polar p hp]
  unfold jacobian
  have hc := (cos_pos p hp).ne'
  have hn := (H_pos (polarPlane p)).ne'
  have hd : H (polarPlane p)+1≠0 := ne_of_gt (by linarith [H_pos (polarPlane p)])
  field_simp
  ring

theorem roundWeight_pos (p : Plane) (hp : p∈rectangle) : 0<roundWeight p := by
  rw [←round_density_jacobian p hp]
  exact mul_pos (div_pos (by norm_num) (sq_pos_of_pos (by
    linarith [Complex.normSq_nonneg ((Φ).symm (point p))]))) (jacobian_pos p hp)

/-- The code's round-area weight follows from the actual planar Jacobian. -/
theorem round_integral (f : Plane → ℝ) :
    (∫ z in T,roundDensity z*f z)=(∫ p in rectangle,roundWeight p*f (point p)) := by
  rw [coordinate_integral]
  apply setIntegral_congr_fun rectangle_open.measurableSet
  intro p hp
  dsimp only
  rw [←mul_assoc,mul_comm (jacobian p),round_density_jacobian p hp]

/-- All three existing stereographic Temple integrands admit the actual substitution.
The derivatives here remain stereographic derivatives evaluated at point(p); the
polar parameters are not asserted to be conformal coordinates. -/
theorem finite_temple_integrals {ι : Type*} [Fintype ι]
    (q : Plane → ℝ) (f : ι → Plane → ℝ) (sigma : ℝ) :
    (∑ i,∫ z in T,q z*(f i z)^2)=
      (∑ i,∫ p in rectangle,jacobian p*(q (point p)*(f i (point p))^2)) ∧
    (∑ i,∫ z in T,(fderiv ℝ (f i) z (1,0))^2+(fderiv ℝ (f i) z (0,1))^2)=
      (∑ i,∫ p in rectangle,jacobian p*((fderiv ℝ (f i) (point p) (1,0))^2+
        (fderiv ℝ (f i) (point p) (0,1))^2)) ∧
    (∑ i,∫ z in T,q z*(ThinPartConformalLaplacian.flatLaplacian (f i) z/q z-sigma*f i z)^2)=
      (∑ i,∫ p in rectangle,jacobian p*(q (point p)*
        (ThinPartConformalLaplacian.flatLaplacian (f i) (point p)/q (point p)-sigma*f i (point p))^2)) := by
  constructor
  · exact Finset.sum_congr rfl (fun i _ => coordinate_integral _)
  · constructor <;> exact Finset.sum_congr rfl (fun i _ => coordinate_integral _)

/-- A genuine nonzero rectangle point tests derivative determinant, its sign and
round density cancellation together with the already proved inverse parameters. -/
theorem interior_model :
    let p := unpolar (unproject (⟨1/4,1/8⟩ : ℂ))
    0<jacobian p ∧ LinearMap.det (fderiv ℝ point p).toLinearMap=jacobian p ∧
      roundDensity (point p)*jacobian p=roundWeight p := by
  dsimp only
  have hp := ThinPartGnomonicChamber.interior_model.1
  refine ⟨jacobian_pos _ hp,?_,round_density_jacobian _ hp⟩
  rw [(point_hasFDerivAt _ hp).fderiv,determinant]

end Bolza.ThinPartGnomonicJacobian
