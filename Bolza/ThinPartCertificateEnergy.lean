/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartGnomonicJacobian

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartCertificateEnergy
open Set Topology Filter MeasureTheory
open scoped ContDiff
open ThinPartFermi (Plane)
open ThinPartGnomonicChamber ThinPartGnomonicJacobian
local notation "Φ" => ThinPartRealModel.coordinates
local notation "T" => Φ '' ThinPartChamberTopology.domain

/-- The exact complex determinant used by stiffness_integrand. -/
def complexJacobian (a b : ℂ) : ℂ := a*star b-star a*b
def cross (a b : ℂ) : ℝ := a.re*b.im-b.re*a.im
/-- The actual code expression, with scalar real parameter derivatives. -/
def expression (a b : ℂ) (fs ft : ℝ) : ℂ :=
  2*Complex.I*((fs : ℂ)*star b-(ft : ℂ)*star a)*(a*(ft : ℂ)-b*(fs : ℂ))/complexJacobian a b

theorem complexJacobian_eq (a b : ℂ) :
    complexJacobian a b=(-2 : ℂ)*Complex.I*(cross a b : ℝ) := by
  apply Complex.ext <;>
    simp [complexJacobian,cross,Complex.mul_re,Complex.mul_im,Complex.star_def] <;> ring

theorem complexJacobian_ne (a b : ℂ) (hc : cross a b≠0) : complexJacobian a b≠0 := by
  rw [complexJacobian_eq]
  exact mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hc)

/-- A genuine real chain-rule gradient makes the literal complex code expression
exactly the oriented Jacobian times its squared Euclidean norm. -/
theorem expression_gradient (a b : ℂ) (gx gy : ℝ) (hc : cross a b≠0) :
    expression a b (a.re*gx+a.im*gy) (b.re*gx+b.im*gy)=
      (cross a b*(gx^2+gy^2) : ℝ) := by
  unfold expression
  apply (div_eq_iff (complexJacobian_ne a b hc)).mpr
  apply Complex.ext <;>
    simp [complexJacobian,cross,Complex.mul_re,Complex.mul_im,Complex.star_def,pow_two] <;> ring

/-- Actual Frechet derivatives of the literal certificate coordinate point. -/
theorem chamberPoint_hasFDerivAt (p : Plane) (hp : p∈rectangle) :
    HasFDerivAt chamberPoint ((Φ).symm.toContinuousLinearMap.comp (differential p)) p := by
  have hh := (Φ).symm.toContinuousLinearMap.hasFDerivAt.comp p (point_hasFDerivAt p hp)
  convert hh using 1
  funext q
  simp [point]

def coordinatePartial (p v : Plane) : ℂ := fderiv ℝ chamberPoint p v

theorem coordinatePartial_eq (p : Plane) (hp : p∈rectangle) (v : Plane) :
    coordinatePartial p v=(Φ).symm (differential p v) := by
  rw [coordinatePartial,(chamberPoint_hasFDerivAt p hp).fderiv]
  rfl

theorem coordinate_cross (p : Plane) (hp : p∈rectangle) :
    cross (coordinatePartial p (1,0)) (coordinatePartial p (0,1))=jacobian p := by
  rw [coordinatePartial_eq p hp,coordinatePartial_eq p hp]
  change (differential p (1,0)).1*(differential p (0,1)).2-
    (differential p (0,1)).1*(differential p (1,0)).2=jacobian p
  rw [←ThinPartAmbientVolume.determinant_columns,determinant]

theorem actual_complexJacobian (p : Plane) (hp : p∈rectangle) :
    complexJacobian (coordinatePartial p (1,0)) (coordinatePartial p (0,1))=
      (-2 : ℂ)*Complex.I*(jacobian p : ℝ) := by
  rw [complexJacobian_eq,coordinate_cross p hp]

theorem actual_complexJacobian_ne (p : Plane) (hp : p∈rectangle) :
    complexJacobian (coordinatePartial p (1,0)) (coordinatePartial p (0,1))≠0 := by
  apply complexJacobian_ne
  rw [coordinate_cross p hp]
  exact (jacobian_pos p hp).ne'

/-- No parameter-derivative correctness premise is supplied: the actual chain
rule gives both scalar Jet partials for any differentiable stereographic function. -/
theorem scalar_chain (f : Plane → ℝ) (p : Plane) (hp : p∈rectangle)
    (hf : DifferentiableAt ℝ f (point p)) (v : Plane) :
    fderiv ℝ (f ∘ point) p v=
      (coordinatePartial p v).re*fderiv ℝ f (point p) (1,0)+
      (coordinatePartial p v).im*fderiv ℝ f (point p) (0,1) := by
  rw [(hf.hasFDerivAt.comp p (point_hasFDerivAt p hp)).fderiv,coordinatePartial_eq p hp]
  simpa [ThinPartRealModel.coordinates,Complex.equivRealProdCLM_symm_apply] using
    ThinPartWeightedDivergence.linear_components (fderiv ℝ f (point p)) (differential p v)

def stiffness (f : Plane → ℝ) (p : Plane) : ℂ :=
  expression (coordinatePartial p (1,0)) (coordinatePartial p (0,1))
    (fderiv ℝ (f ∘ point) p (1,0)) (fderiv ℝ (f ∘ point) p (0,1))

theorem stiffness_eq (f : Plane → ℝ) (p : Plane) (hp : p∈rectangle)
    (hf : DifferentiableAt ℝ f (point p)) :
    stiffness f p=(jacobian p*((fderiv ℝ f (point p) (1,0))^2+
      (fderiv ℝ f (point p) (0,1))^2) : ℝ) := by
  rw [stiffness,scalar_chain f p hp hf,scalar_chain f p hp hf,expression_gradient]
  · rw [coordinate_cross p hp]
  · rw [coordinate_cross p hp]; exact (jacobian_pos p hp).ne'

theorem stiffness_nonnegative (f : Plane → ℝ) (p : Plane) (hp : p∈rectangle)
    (hf : DifferentiableAt ℝ f (point p)) :
    0≤(stiffness f p).re ∧ (stiffness f p).im=0 := by
  rw [stiffness_eq f p hp hf]
  simp only [Complex.ofReal_re,Complex.ofReal_im,and_true]
  exact mul_nonneg (jacobian_pos p hp).le (add_nonneg (sq_nonneg _) (sq_nonneg _))

/-- The literal code stiffness formula integrates to the existing actual planar
Dirichlet energy, without a supplied Jet chain rule or integral correctness law. -/
theorem stiffness_integral (f : Plane → ℝ) (hf : ∀ z∈T,DifferentiableAt ℝ f z) :
    (∫ z in T,(fderiv ℝ f z (1,0))^2+(fderiv ℝ f z (0,1))^2)=
      ∫ p in rectangle,(stiffness f p).re := by
  rw [coordinate_integral]
  apply setIntegral_congr_fun rectangle_open.measurableSet
  intro p hp
  have hm : point p∈T := by rw [←point_image]; exact mem_image_of_mem _ hp
  dsimp only
  rw [stiffness_eq f p hp (hf _ hm)]
  rfl

theorem finite_stiffness_integral {ι : Type*} [Fintype ι] (f : ι → Plane → ℝ)
    (hf : ∀ i z,z∈T → DifferentiableAt ℝ (f i) z) :
    (∑ i,∫ z in T,(fderiv ℝ (f i) z (1,0))^2+(fderiv ℝ (f i) z (0,1))^2)=
      ∑ i,∫ p in rectangle,(stiffness (f i) p).re := by
  exact Finset.sum_congr rfl (fun i _ => stiffness_integral (f i) (hf i))

/-- Literal height relation in the certificate variables. -/
theorem height_relation (p : Plane) :
    H (polarPlane p)^2=1+p.1^2+p.1^2*Real.tan p.2^2 := by
  simpa [polarPlane,mul_pow] using H_sq (polarPlane p)

theorem sec_relation (p : Plane) (hp : p∈rectangle) :
    Real.cos p.2^2*(1+Real.tan p.2^2)=1 := by
  rw [Real.tan_eq_sin_div_cos]
  field_simp [(cos_pos p hp).ne']
  nlinarith [Real.sin_sq_add_cos_sq p.2]

/-- The actual real derivative columns in the certificate variables. -/
theorem real_columns (p : Plane) (hp : p∈rectangle) :
    differential p (1,0)=(1/(H (polarPlane p)*(H (polarPlane p)+1)),
      Real.tan p.2/(H (polarPlane p)*(H (polarPlane p)+1))) ∧
    differential p (0,1)=(-p.1*Real.tan p.2*(H (polarPlane p)-1)/(H (polarPlane p)*(H (polarPlane p)+1)),
      p.1*(H (polarPlane p)+Real.tan p.2^2)/(H (polarPlane p)*(H (polarPlane p)+1))) := by
  have hh := (H_pos (polarPlane p)).ne'
  have hd : H (polarPlane p)+1≠0 := ne_of_gt (by linarith [H_pos (polarPlane p)])
  have hc := (cos_pos p hp).ne'
  have h1 : (polarPlane p).1=p.1 := rfl
  have h2 : (polarPlane p).2=p.1*Real.tan p.2 := rfl
  have hcs : Real.cos p.2^2*(H (polarPlane p)^2-1)=p.1^2 := by
    calc
      _ = p.1^2*(Real.cos p.2^2*(1+Real.tan p.2^2)) := by rw [height_relation]; ring
      _ = _ := by rw [sec_relation p hp]; ring
  constructor <;> apply Prod.ext <;>
    simp [differential,projectDifferential,polarDifferential,projectMatrix,polarMatrix,
      Matrix.toLin_finTwoProd_apply,h1,h2] <;>
    field_simp [hh,hd,hc]
  · nlinarith [height_relation p]
  · linear_combination Real.tan p.2*(height_relation p)
  · linear_combination p.1*Real.tan p.2*hcs
  · linear_combination p.1*Real.tan p.2^2*hcs-
      p.1*(H (polarPlane p)^2+H (polarPlane p))*(sec_relation p hp)

/-- Actual coordinate derivatives, including the code's logarithmic theta factor.
These follow from the proved Frechet matrices, not supplied Jet laws. -/
theorem coordinate_columns (p : Plane) (hp : p∈rectangle) :
    coordinatePartial p (1,0)=chamberPoint p/(p.1*H (polarPlane p) : ℝ) ∧
    coordinatePartial p (0,1)=chamberPoint p*((Real.tan p.2/H (polarPlane p) : ℝ)+Complex.I) := by
  have hz : chamberPoint p=(Φ).symm (projectPlane (polarPlane p)) := by
    have hh := congrArg (Φ).symm (point_eq p hp)
    simpa [point] using hh
  simp only [coordinatePartial_eq p hp]
  rw [(real_columns p hp).1,(real_columns p hp).2,hz]
  have hh := (H_pos (polarPlane p)).ne'
  have hd : H (polarPlane p)+1≠0 := ne_of_gt (by linarith [H_pos (polarPlane p)])
  have hs := hp.1.1.ne'
  have h1 : (polarPlane p).1=p.1 := rfl
  have h2 : (polarPlane p).2=p.1*Real.tan p.2 := rfl
  constructor <;> apply Complex.ext <;>
    simp only [Complex.div_ofReal_re,Complex.div_ofReal_im,projectPlane,h1,h2,
      ThinPartRealModel.coordinates,Complex.equivRealProdCLM_symm_apply,Complex.add_re,
      Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,mul_zero,mul_one,zero_mul,zero_add,add_zero,sub_zero] <;>
    field_simp [hh,hd,hs] <;> ring

/-- The code's literal radial logarithmic derivative coefficient. -/
def ell (p : Plane) : ℝ :=
  1-(p.1/Real.cos p.2)^2/(H (polarPlane p)*(H (polarPlane p)+1))

theorem ell_eq (p : Plane) (hp : p∈rectangle) : ell p=1/H (polarPlane p) := by
  have hh := (H_pos (polarPlane p)).ne'
  have hd : H (polarPlane p)+1≠0 := ne_of_gt (by linarith [H_pos (polarPlane p)])
  have hs : H (polarPlane p)^2=1+(p.1/Real.cos p.2)^2 := by
    rw [H_polar p hp]
    exact Real.sq_sqrt (by positivity)
  rw [div_pow] at hs
  unfold ell
  field_simp [hh,hd]
  nlinarith [hs]

theorem ell_pos (p : Plane) (hp : p∈rectangle) : 0<ell p := by
  rw [ell_eq p hp]; exact one_div_pos.mpr (H_pos _)

def thetaFactor (p : Plane) : ℂ := (ell p*Real.tan p.2 : ℝ)+Complex.I

theorem thetaFactor_code (p : Plane) :
    thetaFactor p=(Real.tan p.2 : ℂ)+Complex.I-
      ((p.1/Real.cos p.2)^2*Real.tan p.2/(H (polarPlane p)*(H (polarPlane p)+1)) : ℝ) := by
  unfold thetaFactor ell
  push_cast
  ring

theorem coordinate_scaled (p : Plane) (hp : p∈rectangle) :
    coordinatePartial p (1,0)=chamberPoint p*(ell p : ℝ)/(p.1 : ℂ) ∧
    coordinatePartial p (0,1)=chamberPoint p*thetaFactor p := by
  rw [(coordinate_columns p hp).1,(coordinate_columns p hp).2,thetaFactor,ell_eq p hp]
  constructor
  · push_cast; ring
  · congr 1; push_cast; ring

def scaledExpression (s e t fs ft : ℝ) : ℂ :=
  -(s/e : ℝ)*((fs : ℂ)*star ((e*t : ℝ)+Complex.I)-(e*(ft/s) : ℝ))*
    ((e*(ft/s) : ℝ)-((e*t : ℝ)+Complex.I)*(fs : ℂ))

theorem scaled_complexJacobian (z : ℂ) (s e t : ℝ) (hs : s≠0) :
    complexJacobian (z*(e : ℂ)/(s : ℂ)) (z*((e*t : ℝ)+Complex.I))=
      (-2 : ℂ)*Complex.I*(e : ℂ)*z*star z/(s : ℂ) := by
  unfold complexJacobian
  simp only [map_div,map_mul,map_add,Complex.star_def,Complex.conj_ofReal,Complex.conj_I]
  have hs' : (s : ℂ)≠0 := by exact_mod_cast hs
  push_cast
  try simp only [map_div,map_mul,map_add,map_inv₀,Complex.conj_ofReal,Complex.conj_I]
  field_simp [hs']
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,Complex.star_def] <;>
    field_simp [hs] <;> ring

/-- Algebraic equality with the exact vertex-scaled stiffness expression. -/
theorem expression_scaled (z : ℂ) (s e t fs ft : ℝ) (hs : s≠0) (he : e≠0) (hz : z≠0) :
    expression (z*(e : ℂ)/(s : ℂ)) (z*((e*t : ℝ)+Complex.I)) fs ft=
      scaledExpression s e t fs ft := by
  unfold expression
  rw [scaled_complexJacobian z s e t hs]
  have hs' : (s : ℂ)≠0 := by exact_mod_cast hs
  have he' : (e : ℂ)≠0 := by exact_mod_cast he
  have hz' : star z≠0 := by simpa using hz
  unfold scaledExpression
  simp only [map_div,map_mul,map_add,Complex.star_def,Complex.conj_ofReal,Complex.conj_I]
  push_cast
  try simp only [map_div,map_mul,map_add,map_inv₀,Complex.conj_ofReal,Complex.conj_I]
  field_simp [hs',he',hz,hz',Complex.I_ne_zero]
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,Complex.star_def] <;>
    field_simp [hs] <;> ring

def regularStiffness (f : Plane → ℝ) (p : Plane) : ℂ :=
  scaledExpression p.1 (ell p) (Real.tan p.2)
    (fderiv ℝ (f ∘ point) p (1,0)) (fderiv ℝ (f ∘ point) p (0,1))

theorem regularStiffness_eq (f : Plane → ℝ) (p : Plane) (hp : p∈rectangle) :
    regularStiffness f p=stiffness f p := by
  have hz : chamberPoint p≠0 := by
    intro he
    have hh := (chamberPoint_bijOn.mapsTo hp).1
    simpa [he] using hh
  rw [stiffness,(coordinate_scaled p hp).1,(coordinate_scaled p hp).2,thetaFactor]
  exact (expression_scaled _ _ _ _ _ _ hp.1.1.ne' (ell_pos p hp).ne' hz).symm

theorem regularStiffness_gradient (f : Plane → ℝ) (p : Plane) (hp : p∈rectangle)
    (hf : DifferentiableAt ℝ f (point p)) :
    regularStiffness f p=(jacobian p*((fderiv ℝ f (point p) (1,0))^2+
      (fderiv ℝ f (point p) (0,1))^2) : ℝ) := by
  rw [regularStiffness_eq f p hp,stiffness_eq f p hp hf]

theorem regularStiffness_integral (f : Plane → ℝ) (hf : ∀ z∈T,DifferentiableAt ℝ f z) :
    (∫ z in T,(fderiv ℝ f z (1,0))^2+(fderiv ℝ f z (0,1))^2)=
      ∫ p in rectangle,(regularStiffness f p).re := by
  rw [stiffness_integral f hf]
  apply setIntegral_congr_fun rectangle_open.measurableSet
  intro p hp
  dsimp only
  rw [regularStiffness_eq f p hp]

theorem finite_regularStiffness_integral {ι : Type*} [Fintype ι] (f : ι → Plane → ℝ)
    (hf : ∀ i z,z∈T → DifferentiableAt ℝ (f i) z) :
    (∑ i,∫ z in T,(fderiv ℝ (f i) z (1,0))^2+(fderiv ℝ (f i) z (0,1))^2)=
      ∑ i,∫ p in rectangle,(regularStiffness (f i) p).re :=
  Finset.sum_congr rfl (fun i _ => regularStiffness_integral (f i) (hf i))

/-- A genuine nonconstant coordinate trial has positive actual certificate energy
at the already proved nonzero inverse parameter of1/4+i/8. -/
theorem interior_model :
    let p := unpolar (unproject (⟨1/4,1/8⟩ : ℂ))
    regularStiffness (fun z : Plane => z.1) p=(jacobian p : ℝ) ∧
      0<(regularStiffness (fun z : Plane => z.1) p).re := by
  dsimp only
  let p := unpolar (unproject (⟨1/4,1/8⟩ : ℂ))
  change regularStiffness (fun z : Plane => z.1) p=(jacobian p : ℝ) ∧
    0<(regularStiffness (fun z : Plane => z.1) p).re
  have hp : p∈rectangle := ThinPartGnomonicChamber.interior_model.1
  have hh := regularStiffness_gradient (fun z : Plane => z.1) _ hp differentiable_fst.differentiableAt
  simp [fderiv_fst] at hh
  exact ⟨hh,by rw [hh]; exact jacobian_pos _ hp⟩

end Bolza.ThinPartCertificateEnergy
