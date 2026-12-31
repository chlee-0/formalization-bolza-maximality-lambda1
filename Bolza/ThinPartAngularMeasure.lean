/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartAngularFan

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartAngularMeasure
open Topology Set Metric MeasureTheory
open scoped UpperHalfPlane
open ThinPartFermi (Plane)
open ThinPartTangentFan ThinPartAngularFan ThinPartTriangleDirections ThinPartTriangleAngles

/-- Actual angle-circle norm is the absolute principal real representative. -/
theorem angle_norm (θ : Real.Angle) : ‖θ‖=|θ.toReal| := by
  conv_lhs => rw [← Real.Angle.coe_toReal θ]
  change ‖(θ.toReal : AddCircle (2*Real.pi))‖=|θ.toReal|
  apply (AddCircle.norm_coe_eq_abs_iff (p := 2*Real.pi) (ne_of_gt Real.two_pi_pos)).mpr
  rw [abs_of_pos Real.two_pi_pos,abs_le]
  obtain ⟨hl,hu⟩ := Real.Angle.toReal_mem_Ioc θ
  constructor <;> linarith

/-- Short angle-circle balls have a literal cosine inequality. -/
theorem closedBall_cos (θ μ : Real.Angle) (r : ℝ) (hr : 0≤r) (hr' : r≤Real.pi) :
    θ∈closedBall μ r ↔ Real.cos r≤(θ-μ).cos := by
  rw [mem_closedBall,dist_eq_norm,angle_norm,← Real.Angle.cos_toReal]
  rw [← Real.cos_abs ((θ-μ).toReal)]
  obtain ⟨hl,hu⟩ := Real.Angle.toReal_mem_Ioc (θ-μ)
  have hp : |(θ-μ).toReal|≤Real.pi := by rw [abs_le]; constructor <;> linarith
  exact (Real.strictAntiOn_cos.le_iff_ge ⟨hr,hr'⟩ ⟨abs_nonneg _,hp⟩).symm

/-- Exact real trigonometry identifying a short wedge about its angular midpoint. -/
theorem wedge_half (t h : ℝ) (hh : 0<h) (hh' : h<Real.pi/2) :
    (0≤Real.sin (t+h) ∧ 0≤Real.sin (h-t)) ↔ Real.cos h≤Real.cos t := by
  have hs : 0<Real.sin h := Real.sin_pos_of_pos_of_lt_pi hh (by linarith [Real.pi_pos])
  have hc : 0<Real.cos h := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],hh'⟩
  let A := Real.sin h*Real.cos t
  let B := Real.cos h*Real.sin t
  have he : A^2-B^2=(Real.cos t)^2-(Real.cos h)^2 := by
    dsimp [A,B]
    linear_combination (Real.cos t)^2*(Real.cos_sq_add_sin_sq h) -
      (Real.cos h)^2*(Real.cos_sq_add_sin_sq t)
  have hrewrite : Real.sin (t+h)=B+A ∧ Real.sin (h-t)=A-B := by
    rw [Real.sin_add,Real.sin_sub]
    dsimp [A,B]
    constructor <;> ring
  rw [hrewrite.1,hrewrite.2]
  constructor
  · rintro ⟨h1,h2⟩
    have hA : 0≤A := by linarith
    have hct : 0≤Real.cos t := by
      by_contra hn
      have hn' := mul_neg_of_pos_of_neg hs (lt_of_not_ge hn)
      exact (not_lt_of_ge hA) hn'
    have hp := mul_nonneg h1 h2
    exact (sq_le_sq₀ hc.le hct).mp (by nlinarith)
  · intro ht
    have hA : 0≤A := mul_nonneg hs.le (le_trans hc.le ht)
    have hp : B^2≤A^2 := by nlinarith
    have hab : |B|≤A := (sq_le_sq₀ (abs_nonneg B) hA).mp (by simpa only [sq_abs] using hp)
    obtain ⟨hl,hu⟩ := abs_le.mp hab
    constructor <;> linarith

/-- Positive scaled coefficient quotients retain exactly the scalar sign. -/
theorem positive_quotient_nonneg (a b z : ℝ) (ha : 0<a) (hb : 0<b) :
    0≤a*z/b ↔ 0≤z := by
  constructor
  · intro hh
    by_contra hn
    have hz := div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg ha (lt_of_not_ge hn)) hb
    linarith
  · intro hz
    exact div_nonneg (mul_nonneg ha.le hz) hb.le

/-- A positive original triangle corner rotates its first outgoing direction to its second. -/
theorem corner_rotation (x p q : ℍ) (hd : 0<ThinPartTriangleSquare.determinant x p q) :
    Real.cos (angle x p 0+corner x p q)=Real.cos (angle x q 0) ∧
      Real.sin (angle x p 0+corner x p q)=Real.sin (angle x q 0) := by
  have hcorner := corner_strict x p q hd
  have hs1 := Real.sin_pos_of_pos_of_lt_pi hcorner.1 hcorner.2
  have hs2 := outgoing_sin_pos x p q hd
  have hc : Real.cos (corner x p q)=Real.cos (angle x q 0-angle x p 0) := by
    rw [corner_cos,outgoing_pairing,Real.cos_sub,Real.cos_sub]
    ring
  have hs : Real.sin (corner x p q)=Real.sin (angle x q 0-angle x p 0) := by
    have hsq1 := Real.sin_sq_add_cos_sq (corner x p q)
    rw [hc] at hsq1
    nlinarith [Real.sin_sq_add_cos_sq (angle x q 0-angle x p 0)]
  constructor
  · calc
      _ = Real.cos (angle x p 0+(angle x q 0-angle x p 0)) := by rw [Real.cos_add,Real.cos_add,hc,hs]
      _ = _ := by congr 1; ring
  · calc
      _ = Real.sin (angle x p 0+(angle x q 0-angle x p 0)) := by rw [Real.sin_add,Real.sin_add,hc,hs]
      _ = _ := by congr 1; ring

/-- Actual original-tangent cone membership on the circle is its two determinant sine inequalities. -/
theorem angularCone_sines (x p q : ℍ) (hd : 0<ThinPartTriangleSquare.determinant x p q) (θ : Real.Angle) :
    θ∈angularCone x p q ↔
      0≤Real.sin (θ.toReal-angle x p 0) ∧ 0≤Real.sin (angle x p 0+corner x p q-θ.toReal) := by
  have hv := determinant_vertices x p q (ne_of_gt hd)
  have hp := scale_pos x p hv.1 0 (by constructor <;> norm_num)
  have hq := scale_pos x q hv.2.1 0 (by constructor <;> norm_num)
  have hD : 0<cross (velocity x p 0) (velocity x q 0) := by
    rw [cross,endpoint_determinant]
    exact div_pos hd (mul_pos (by norm_num) x.im_pos)
  have h1 : cross (circleDirection θ) (velocity x q 0)=
      scale x q 0*Real.sin (angle x q 0-θ.toReal) := by
    rw [velocity_direction x q 0 (by constructor <;> norm_num)]
    dsimp [cross,circleDirection,direction]
    rw [← Real.Angle.cos_toReal,← Real.Angle.sin_toReal,Real.sin_sub]
    ring
  have h2 : cross (velocity x p 0) (circleDirection θ)=
      scale x p 0*Real.sin (θ.toReal-angle x p 0) := by
    rw [velocity_direction x p 0 (by constructor <;> norm_num)]
    dsimp [cross,circleDirection,direction]
    rw [← Real.Angle.cos_toReal,← Real.Angle.sin_toReal,Real.sin_sub]
    ring
  change circleDirection θ∈cone x p q ↔ _
  rw [cone_cramer x p q (ne_of_gt hd),h1,h2,positive_quotient_nonneg _ _ _ hq hD,
    positive_quotient_nonneg _ _ _ hp hD]
  have he : Real.sin (angle x q 0-θ.toReal)=Real.sin (angle x p 0+corner x p q-θ.toReal) := by
    rw [Real.sin_sub,Real.sin_sub,(corner_rotation x p q hd).1,(corner_rotation x p q hd).2]
  rw [he,and_comm]

/-- The actual short tangent sector is exactly a closed additive-circle metric ball. -/
theorem angularCone_ball (x p q : ℍ) (hd : 0<ThinPartTriangleSquare.determinant x p q) :
    angularCone x p q=closedBall ((angle x p 0+corner x p q/2 : ℝ) : Real.Angle) (corner x p q/2) := by
  ext θ
  have hc := corner_strict x p q hd
  rw [angularCone_sines x p q hd θ,closedBall_cos _ _ _ (by linarith) (by linarith [Real.pi_pos])]
  have he : (θ-((angle x p 0+corner x p q/2 : ℝ) : Real.Angle)).cos=
      Real.cos (θ.toReal-(angle x p 0+corner x p q/2)) := by
    rw [sub_eq_add_neg,Real.Angle.cos_add,Real.Angle.cos_neg,Real.Angle.sin_neg,
      Real.Angle.cos_coe,Real.Angle.sin_coe,Real.cos_sub,Real.Angle.cos_toReal,Real.Angle.sin_toReal]
    ring
  rw [he]
  convert wedge_half (θ.toReal-(angle x p 0+corner x p q/2)) (corner x p q/2)
    (by linarith) (by linarith) using 1 <;> congr 1 <;> ring

/-- The Haar measure of each actual angular cone equals its actual original-metric corner angle. -/
theorem angularCone_measure_positive (x p q : ℍ) (hd : 0<ThinPartTriangleSquare.determinant x p q) :
    (volume : Measure Real.Angle) (angularCone x p q)=ENNReal.ofReal (corner x p q) := by
  rw [angularCone_ball x p q hd]
  letI : Fact (0 < 2*Real.pi) := ⟨Real.two_pi_pos⟩
  change (volume : Measure (AddCircle (2*Real.pi)))
    (closedBall ((angle x p 0+corner x p q/2 : ℝ) : AddCircle (2*Real.pi)) (corner x p q/2)) = _
  have hh := AddCircle.volume_closedBall (T := 2*Real.pi)
    (x := ((angle x p 0+corner x p q/2 : ℝ) : AddCircle (2*Real.pi))) (corner x p q/2)
  have hc := corner_strict x p q hd
  simpa only [mul_div_cancel₀ _ (by norm_num : (2:ℝ)≠0),min_eq_right (by linarith [Real.pi_pos] : corner x p q≤2*Real.pi)] using hh

/-- Reversing the two actual generators preserves their positive tangent cone. -/
theorem cone_swap (x p q : ℍ) : cone x p q=cone x q p := by
  ext v
  constructor <;> rintro ⟨a,b,ha,hb,he⟩ <;> refine ⟨b,a,hb,ha,?_⟩ <;> simpa only [add_comm] using he

theorem angularCone_swap (x p q : ℍ) : angularCone x p q=angularCone x q p := by
  unfold angularCone
  rw [cone_swap]

/-- Sector mass is the actual metric corner for either choice of endpoint orientation. -/
theorem angularCone_measure (x p q : ℍ) (hd : ThinPartTriangleSquare.determinant x p q≠0) :
    (volume : Measure Real.Angle) (angularCone x p q)=ENNReal.ofReal (corner x p q) := by
  rcases lt_or_gt_of_ne hd with hn|hp
  · rw [angularCone_swap x p q,corner_comm x p q]
    apply angularCone_measure_positive
    rw [determinant_swap]
    linarith
  · exact angularCone_measure_positive x p q hp

open ThinPartCellSides ThinPartFanTriangles ThinPartBisectorIntersections
open ThinPartEmbeddedCollar ThinPartAmbientCharts

/-- The actual finite native fan has total original-metric center angle exactly 2*pi. -/
theorem center_angle_sum (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) :
    (∑' g : sides Γ x,corner x (sideStart Γ h x g) (sideEnd Γ h x g))=2*Real.pi := by
  letI : Finite (sides Γ x) := (sides_finite Γ h x).to_subtype
  letI : Fintype (sides Γ x) := Fintype.ofFinite _
  have he := angular_fan_measure Γ h x
  simp_rw [angularCone_measure x _ _ (ThinPartTriangleSquareArea.side_determinant_ne Γ h x _)] at he
  rw [tsum_fintype] at he ⊢
  have ht := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_ofReal Real.two_pi_pos.le,ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top)] at ht
  calc
    _ = ∑ g : sides Γ x, (ENNReal.ofReal (corner x (sideStart Γ h x g) (sideEnd Γ h x g))).toReal := by
      apply Finset.sum_congr rfl
      intro g hg
      exact (ENNReal.toReal_ofReal (show 0≤corner x (sideStart Γ h x g) (sideEnd Γ h x g) from Real.arccos_nonneg _)).symm
    _ = _ := ht.symm

end Bolza.ThinPartAngularMeasure
