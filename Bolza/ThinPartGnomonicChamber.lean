/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartCoverAtlasCompatibility
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Bolza.ThinPartGnomonicChamber
open Set Topology Complex
open scoped ContDiff
local notation "D" => ThinPartChamberTopology.domain

/-- Cartesian gnomonic triangle, before the certificate's polar substitution. -/
def triangle : Set ℂ := {w | 0<w.im ∧ w.im<w.re ∧ w.re<1}
def height (w : ℂ) : ℝ := Real.sqrt (1+normSq w)
def project (w : ℂ) : ℂ := w / (height w+1 : ℝ)
def unproject (z : ℂ) : ℂ := 2*z / (1-normSq z : ℝ)

theorem height_pos (w : ℂ) : 0<height w :=
  Real.sqrt_pos.mpr (by linarith [normSq_nonneg w])
theorem height_sq (w : ℂ) : height w^2=1+normSq w :=
  Real.sq_sqrt (by linarith [normSq_nonneg w])
theorem project_components (w : ℂ) :
    (project w).re=w.re/(height w+1) ∧ (project w).im=w.im/(height w+1) := by
  simp only [project,Complex.div_ofReal_re,Complex.div_ofReal_im]
  exact ⟨trivial,trivial⟩
theorem project_norm (w : ℂ) : normSq (project w)=normSq w/(height w+1)^2 := by
  rw [normSq_apply]
  obtain ⟨hr,hi⟩ := project_components w
  rw [hr,hi,normSq_apply]
  have hd : height w+1≠0 := ne_of_gt (by linarith [height_pos w])
  field_simp

theorem project_defect (w : ℂ) : 1-normSq (project w)=2/(height w+1) := by
  rw [project_norm]
  have hd : height w+1≠0 := ne_of_gt (by linarith [height_pos w])
  field_simp
  nlinarith [height_sq w]

theorem project_mem (w : ℂ) (hw : w∈triangle) : project w∈D := by
  obtain ⟨hr,hi⟩ := project_components w
  have hd : 0<height w+1 := by linarith [height_pos w]
  change 0<(project w).im ∧ (project w).im<(project w).re ∧ _
  refine ⟨by rw [hi]; exact div_pos hw.1 hd,?_,?_⟩
  · rw [hi,hr]; exact (div_lt_div_iff_of_pos_right hd).mpr hw.2.1
  · have hb : 2*(project w).re<1-normSq (project w) := by
      rw [hr,project_defect,←mul_div_assoc]
      apply (div_lt_div_iff_of_pos_right hd).mpr
      linarith [hw.2.2]
    linarith

theorem unproject_project (w : ℂ) : unproject (project w)=w := by
  rw [unproject,project_defect,project]
  have hd : (height w+1 : ℂ)≠0 := by exact_mod_cast (ne_of_gt (by linarith [height_pos w]) : height w+1≠0)
  push_cast
  field_simp

theorem chamber_defect (z : ℂ) (hz : z∈D) : 0<1-normSq z := by
  have hx : 0<z.re := lt_trans hz.1 hz.2.1
  linarith [hz.2.2]

theorem unproject_components (z : ℂ) :
    (unproject z).re=2*z.re/(1-normSq z) ∧ (unproject z).im=2*z.im/(1-normSq z) := by
  simp only [unproject,Complex.div_ofReal_re,Complex.div_ofReal_im]
  norm_num

theorem unproject_mem (z : ℂ) (hz : z∈D) : unproject z∈triangle := by
  obtain ⟨hr,hi⟩ := unproject_components z
  have hd := chamber_defect z hz
  refine ⟨?_,?_,?_⟩
  · rw [hi]; exact div_pos (mul_pos (by norm_num) hz.1) hd
  · rw [hi,hr]; exact (div_lt_div_iff_of_pos_right hd).mpr (by linarith [hz.2.1])
  · rw [hr]; exact (div_lt_one hd).mpr (by linarith [hz.2.2])

theorem unproject_height (z : ℂ) (hz : z∈D) :
    height (unproject z)=(1+normSq z)/(1-normSq z) := by
  have hd := chamber_defect z hz
  obtain ⟨hr,hi⟩ := unproject_components z
  apply (Real.sqrt_eq_iff_eq_sq (by linarith [normSq_nonneg (unproject z)])
    (div_nonneg (by linarith [normSq_nonneg z]) hd.le)).mpr
  rw [normSq_apply,hr,hi]
  field_simp
  simp only [normSq_apply]
  ring

theorem project_unproject (z : ℂ) (hz : z∈D) : project (unproject z)=z := by
  rw [project,unproject_height z hz,unproject]
  have hd : (1-(normSq z : ℂ))≠0 := by exact_mod_cast (chamber_defect z hz).ne'
  push_cast
  field_simp
  ring

theorem project_bijOn : Set.BijOn project triangle D := by
  refine ⟨project_mem,?_,?_⟩
  · intro w hw v hv he
    simpa only [unproject_project] using congrArg unproject he
  · intro z hz
    exact ⟨unproject z,unproject_mem z hz,project_unproject z hz⟩

/-- The open rectangle actually used by chamber_point(s,theta). -/
def rectangle : Set (ℝ × ℝ) := Set.Ioo 0 1 ×ˢ Set.Ioo 0 (Real.pi/4)
def polar (p : ℝ × ℝ) : ℂ := ⟨p.1,p.1*Real.tan p.2⟩
def unpolar (w : ℂ) : ℝ × ℝ := (w.re,Real.arctan (w.im/w.re))

theorem polar_mem (p : ℝ × ℝ) (hp : p∈rectangle) : polar p∈triangle := by
  have ht : 0<Real.tan p.2 := Real.tan_pos_of_pos_of_lt_pi_div_two hp.2.1 (by linarith [hp.2.2,Real.pi_pos])
  have hu : Real.tan p.2<1 := by
    rw [←Real.tan_pi_div_four]
    exact Real.tan_lt_tan_of_nonneg_of_lt_pi_div_two hp.2.1.le (by linarith [Real.pi_pos]) hp.2.2
  exact ⟨mul_pos hp.1.1 ht,by change p.1*Real.tan p.2<p.1; nlinarith [hp.1.1],hp.1.2⟩

theorem unpolar_mem (w : ℂ) (hw : w∈triangle) : unpolar w∈rectangle := by
  have hx : 0<w.re := lt_trans hw.1 hw.2.1
  refine ⟨⟨hx,hw.2.2⟩,?_,?_⟩
  · exact Real.arctan_pos.mpr (div_pos hw.1 hx)
  · change Real.arctan (w.im/w.re)<Real.pi/4
    rw [←Real.arctan_one,Real.arctan_lt_arctan_iff]
    exact (div_lt_one hx).mpr hw.2.1

theorem polar_unpolar (w : ℂ) (hw : w∈triangle) : polar (unpolar w)=w := by
  have hx : w.re≠0 := (lt_trans hw.1 hw.2.1).ne'
  apply Complex.ext
  · rfl
  · simp [polar,unpolar,Real.tan_arctan,mul_div_cancel₀, hx]

theorem unpolar_polar (p : ℝ × ℝ) (hp : p∈rectangle) : unpolar (polar p)=p := by
  apply Prod.ext
  · rfl
  · change Real.arctan (p.1*Real.tan p.2/p.1)=p.2
    rw [mul_div_cancel_left₀ _ hp.1.1.ne']
    exact Real.arctan_tan (by linarith [hp.2.1,Real.pi_pos]) (by linarith [hp.2.2,Real.pi_pos])

/-- The exact real gnomonic formula underlying the ball-arithmetic code. -/
def chamberPoint (p : ℝ × ℝ) : ℂ :=
  let r := p.1/Real.cos p.2
  ⟨r*Real.cos p.2/(Real.sqrt (1+r^2)+1),
    r*Real.sin p.2/(Real.sqrt (1+r^2)+1)⟩

theorem chamberPoint_eq (p : ℝ × ℝ) (hp : p∈rectangle) :
    chamberPoint p=project (polar p) := by
  have hc : 0<Real.cos p.2 := Real.cos_pos_of_mem_Ioo ⟨by linarith [hp.2.1,Real.pi_pos],by linarith [hp.2.2,Real.pi_pos]⟩
  have hn : normSq (polar p)=(p.1/Real.cos p.2)^2 := by
    simp only [polar,normSq_apply,Real.tan_eq_sin_div_cos]
    field_simp
    nlinarith [Real.sin_sq_add_cos_sq p.2]
  obtain ⟨hr,hi⟩ := project_components (polar p)
  apply Complex.ext
  · rw [hr]
    dsimp [chamberPoint,height]
    rw [hn]
    congr 1
    exact div_mul_cancel₀ _ hc.ne'
  · rw [hi]
    dsimp only [chamberPoint,height]
    rw [hn]
    change _=p.1*Real.tan p.2/_
    rw [Real.tan_eq_sin_div_cos]
    ring

theorem chamberPoint_bijOn : Set.BijOn chamberPoint rectangle D := by
  have hb : Set.BijOn polar rectangle triangle :=
    ⟨polar_mem,fun p hp q hq he => by simpa only [unpolar_polar _ hp,unpolar_polar _ hq] using congrArg unpolar he,
      fun w hw => ⟨unpolar w,unpolar_mem w hw,polar_unpolar w hw⟩⟩
  exact (project_bijOn.comp hb).congr (fun p hp => (chamberPoint_eq p hp).symm)

/-- Equality with the literal complex exponential expression in chamber_point. -/
theorem chamberPoint_exp (p : ℝ × ℝ) :
    chamberPoint p=(p.1/Real.cos p.2 : ℝ)*Complex.exp ((p.2 : ℂ)*I)/
      (Real.sqrt (1+(p.1/Real.cos p.2)^2)+1 : ℝ) := by
  apply Complex.ext <;>
    simp only [Complex.div_ofReal_re,Complex.div_ofReal_im,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,sub_zero,
      Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]
  · rfl
  · rfl

theorem project_sum (w : ℂ) :
    1+normSq (project w)=2*height w/(height w+1) := by
  rw [project_norm]
  have hd : height w+1≠0 := ne_of_gt (by linarith [height_pos w])
  field_simp
  nlinarith [height_sq w]

/-- Literal spherical coordinates agree with gnomonic normalization on the nose. -/
theorem stereo_project (w : ℂ) :
    ThinPartStereographicWalls.stereo (project w) 0=w.re/height w ∧
    ThinPartStereographicWalls.stereo (project w) 1=w.im/height w ∧
    ThinPartStereographicWalls.stereo (project w) 2=1/height w := by
  obtain ⟨hr,hi⟩ := project_components w
  change 2*(project w).re/(1+normSq (project w))=_ ∧
    2*(project w).im/(1+normSq (project w))=_ ∧
    (1-normSq (project w))/(1+normSq (project w))=_
  rw [hr,hi,project_sum,project_defect]
  have hh := (height_pos w).ne'
  have hd : height w+1≠0 := ne_of_gt (by linarith [height_pos w])
  constructor
  · field_simp
  · constructor <;> field_simp

/-- The conjugated second argument in the code is actual complex conjugation
on real parameters; this does not assert complexified ellipse holomorphy. -/
theorem chamberPoint_conjugate (p : ℝ × ℝ) :
    star (chamberPoint p)=(p.1/Real.cos p.2 : ℝ)/Complex.exp ((p.2 : ℂ)*I)/
      (Real.sqrt (1+(p.1/Real.cos p.2)^2)+1 : ℝ) := by
  change (starRingEnd ℂ) (chamberPoint p)=_
  rw [chamberPoint_exp]
  simp only [map_div,map_mul,Complex.conj_ofReal,←Complex.exp_conj,map_add,map_one,
    Complex.conj_I,mul_neg,Complex.exp_neg,div_eq_mul_inv]
  congr 2
  apply Complex.ext <;> simp



/-- A nonzero, non-real exact point with an actual parameter in the certificate rectangle. -/
theorem interior_model :
    unpolar (unproject (⟨1/4,1/8⟩ : ℂ))∈rectangle ∧
    chamberPoint (unpolar (unproject (⟨1/4,1/8⟩ : ℂ)))=⟨1/4,1/8⟩ := by
  have hz := ThinPartChamberTopology.interior_model
  have hw := unproject_mem _ hz
  have hp := unpolar_mem _ hw
  exact ⟨hp,by rw [chamberPoint_eq _ hp,polar_unpolar _ hw,project_unproject _ hz]⟩

end Bolza.ThinPartGnomonicChamber
