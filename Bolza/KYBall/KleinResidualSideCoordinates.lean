/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.OctagonTrialColumns
import Bolza.KYBall.KleinTrialLaplacian

/-! The side-normal wedge and the vertex-axis triangle use the same
trial, after reversing the sign of the second side coordinate. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

namespace Bolza.KYBall.KleinResidualSideCoordinates

open Filter Set MeasureTheory
open scoped ContDiff Topology
open KleinTrialLaplacian (euler)
open ThinPartConformalLaplacian (flatLaplacian)
open ThinPartFermi (Plane)
open KleinOctagonSquare (chi)
open OctagonTrialColumns (upsilon)
open OctagonTrialCoordinates (inradiusSq sideCoordinates)

local notation "c" => Real.cos (Real.pi / 8)
local notation "s" => Real.sin (Real.pi / 8)
local notation "r" => Real.sqrt inradiusSq

private theorem r_pos : 0 < r :=
  Real.sqrt_pos.mpr OctagonTrialCoordinates.inradiusSq_pos

private theorem upsilon_pos : 0 < upsilon := by
  have h := OctagonTrialCoordinates.octant_vertices_on_side.1
  change (c * upsilon + s * 0) / r = 1 at h
  by_contra! hυ
  rw [le_antisymm hυ (Real.sqrt_nonneg _)] at h
  simpa using h

private theorem c_mul_upsilon : c * upsilon = r := by
  have h := OctagonTrialCoordinates.octant_vertices_on_side.1
  change (c * upsilon + s * 0) / r = 1 at h
  rw [mul_zero, add_zero, div_eq_iff r_pos.ne', one_mul] at h
  exact h

private theorem sin_eq : s = chi * c := by
  let q := Real.sqrt 2
  have hq : 0 < q := Real.sqrt_pos.mpr (by norm_num)
  have h := OctagonTrialCoordinates.octant_vertices_on_side.2
  change (c * (upsilon / q) + s * (upsilon / q)) / r = 1 at h
  have he := (div_eq_iff r_pos.ne').mp h
  rw [one_mul, ← c_mul_upsilon] at he
  have h' : (c + s) * upsilon / q = c * upsilon := by
    calc
      _ = c * (upsilon / q) + s * (upsilon / q) := by ring
      _ = _ := he
  have h' := (div_eq_iff hq.ne').mp h'
  have h₁ : upsilon * (s - (q - 1) * c) = 0 := by linear_combination h'
  exact sub_eq_zero.mp ((mul_eq_zero.mp h₁).resolve_left upsilon_pos.ne')

/-- Use the side normal as the first axis, with the positive second
axis directed toward the vertex ray. -/
def sideReadout (p : Plane) : Plane :=
  ((sideCoordinates p.1 p.2).1, -(sideCoordinates p.1 p.2).2)

theorem sideReadout_formula (p : Plane) :
    sideReadout p = ((p.1 + chi * p.2) / upsilon, (chi * p.1 - p.2) / upsilon) := by
  change ((c * p.1 + s * p.2) / r, -((c * p.2 - s * p.1) / r)) = _
  rw [sin_eq, ← c_mul_upsilon]
  have hc : 0 < c := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  apply Prod.ext <;> dsimp <;> field_simp [hc.ne', upsilon_pos.ne'] <;> ring

/-- The image inequalities of the vertex triangle are the three
inequalities of the open side-normal wedge. -/
theorem mem_iff (p : Plane) :
    (0 < (sideReadout p).2 ∧ (sideReadout p).2 < chi * (sideReadout p).1 ∧
      (sideReadout p).1 < 1) ↔
    (0 < p.2 ∧ p.2 < chi * p.1 ∧ p.1 + chi * p.2 < upsilon) := by
  rw [sideReadout_formula]
  dsimp only
  rw [lt_div_iff₀ upsilon_pos, zero_mul, sub_pos, ← mul_div_assoc,
    div_lt_div_iff_of_pos_right upsilon_pos, div_lt_iff₀ upsilon_pos, one_mul]
  have h : chi * p.1 - p.2 < chi * (p.1 + chi * p.2) ↔ 0 < p.2 := by
    rw [← sub_pos, show chi * (p.1 + chi * p.2) - (chi * p.1 - p.2) =
      (1 + chi ^ 2) * p.2 by ring, mul_pos_iff_of_pos_left (by positivity)]
  rw [h, and_left_comm]

private def sideMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  !![c / r, s / r; s / r, -c / r]

private def readoutD : Plane →L[ℝ] Plane :=
  (Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ)
    sideMatrix).toContinuousLinearMap

private theorem readoutD_apply (p : Plane) : readoutD p = sideReadout p := by
  change Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ) sideMatrix p = _
  rw [sideMatrix, Matrix.toLin_finTwoProd_apply]
  apply Prod.ext <;> simp [sideReadout, sideCoordinates, div_eq_mul_inv] <;> ring

private theorem readout_det : LinearMap.det readoutD.toLinearMap = -inradiusSq⁻¹ := by
  change LinearMap.det (Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ)
    sideMatrix) = _
  rw [LinearMap.det_toLin]
  rw [Matrix.det_fin_two]
  change (c / r) * (-c / r) - (s / r) * (s / r) = _
  have hsum := Real.sin_sq_add_cos_sq (Real.pi / 8)
  have hr := Real.sq_sqrt OctagonTrialCoordinates.inradiusSq_pos.le
  calc
    _ = -(s ^ 2 + c ^ 2) / r ^ 2 := by ring
    _ = _ := by rw [hsum, hr, neg_div, one_div]

private theorem involutive_scaled (p : Plane) :
    sideReadout (sideReadout p) = (p.1 / inradiusSq, p.2 / inradiusSq) := by
  have hsum := Real.sin_sq_add_cos_sq (Real.pi / 8)
  have hr : r ^ 2 = inradiusSq := Real.sq_sqrt OctagonTrialCoordinates.inradiusSq_pos.le
  unfold sideReadout sideCoordinates
  dsimp only
  apply Prod.ext
  · calc
      _ = (s ^ 2 + c ^ 2) * p.1 / r ^ 2 := by dsimp; ring
      _ = _ := by rw [hsum, hr, one_mul]
  · calc
      _ = (s ^ 2 + c ^ 2) * p.2 / r ^ 2 := by dsimp; ring
      _ = _ := by rw [hsum, hr, one_mul]

theorem image_wedge :
    sideReadout '' {p : Plane | 0 < p.2 ∧ p.2 < chi * p.1 ∧ p.1 + chi * p.2 < upsilon} =
      {p : Plane | 0 < p.2 ∧ p.2 < chi * p.1 ∧ p.1 < 1} := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact (mem_iff q).mpr hq
  · intro hp
    let q := sideReadout (inradiusSq • p)
    have hq : sideReadout q = p := by
      rw [show q = sideReadout (inradiusSq • p) from rfl, involutive_scaled]
      apply Prod.ext <;> simp [Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        OctagonTrialCoordinates.inradiusSq_pos.ne']
    refine ⟨q, (mem_iff q).mp ?_, hq⟩
    rw [hq]
    exact hp

/-- Both unweighted squared moments acquire the same factor when
moving from the normalized side coordinates to the vertex triangle. -/
theorem integral_sideReadout {T : Set Plane} (hT : MeasurableSet T)
    (f : Plane → ℝ) :
    (∫ p in T, f (sideReadout p)) = inradiusSq * ∫ q in sideReadout '' T, f q := by
  have hD (p : Plane) : HasFDerivAt sideReadout readoutD p :=
    (funext readoutD_apply) ▸ readoutD.hasFDerivAt
  have hinj : Function.Injective sideReadout := by
    intro p q h
    have h' := congrArg sideReadout h
    rw [involutive_scaled, involutive_scaled] at h'
    apply Prod.ext
    · have h₁ := congrArg Prod.fst h'
      exact (div_left_inj' OctagonTrialCoordinates.inradiusSq_pos.ne').mp h₁
    · have h₂ := congrArg Prod.snd h'
      exact (div_left_inj' OctagonTrialCoordinates.inradiusSq_pos.ne').mp h₂
  have h := integral_image_eq_integral_abs_det_fderiv_smul
    ((volume : Measure ℝ).prod volume) hT (fun p _ => (hD p).hasFDerivWithinAt)
    hinj.injOn f
  have ha : |LinearMap.det readoutD.toLinearMap| = inradiusSq⁻¹ := by
    rw [readout_det, abs_neg, abs_of_pos (inv_pos.mpr OctagonTrialCoordinates.inradiusSq_pos)]
  simp only [ha] at h
  simp only [smul_eq_mul, integral_const_mul] at h
  change (∫ p in T, f (sideReadout p) ∂((volume : Measure ℝ).prod volume)) =
    inradiusSq * (∫ q in sideReadout '' T, f q ∂((volume : Measure ℝ).prod volume))
  rw [h, ← mul_assoc, mul_inv_cancel₀ OctagonTrialCoordinates.inradiusSq_pos.ne', one_mul]

private theorem derivative_readout {f : Plane → ℝ} {p : Plane}
    (hf : DifferentiableAt ℝ f (sideReadout p)) (v : Plane) :
    fderiv ℝ (f ∘ sideReadout) p v = fderiv ℝ f (sideReadout p) (sideReadout v) := by
  rw [← funext readoutD_apply] at hf ⊢
  rw [fderiv_comp p hf readoutD.differentiableAt, readoutD.hasFDerivAt.fderiv]
  rfl

theorem euler_readout {f : Plane → ℝ} {p : Plane}
    (hf : DifferentiableAt ℝ f (sideReadout p)) :
    euler (f ∘ sideReadout) p = euler f (sideReadout p) :=
  derivative_readout hf p

theorem euler_second_readout {f : Plane → ℝ} {p : Plane}
    (hf : ContDiffAt ℝ 2 f (sideReadout p)) :
    euler (euler (f ∘ sideReadout)) p = euler (euler f) (sideReadout p) := by
  have hcont : Continuous sideReadout := (funext readoutD_apply) ▸ readoutD.continuous
  have he : euler (f ∘ sideReadout) =ᶠ[𝓝 p] euler f ∘ sideReadout := by
    filter_upwards [hcont.continuousAt.eventually (hf.eventually (by norm_num))] with q hq
    exact euler_readout (hq.differentiableAt (by norm_num))
  have hE : DifferentiableAt ℝ (euler f) (sideReadout p) :=
    ((hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_id).differentiableAt one_ne_zero
  change fderiv ℝ (euler (f ∘ sideReadout)) p p = _
  rw [he.fderiv_eq]
  exact derivative_readout hE p

private theorem second_readout {f : Plane → ℝ} {p : Plane}
    (hf : ContDiffAt ℝ 2 f (sideReadout p)) (v : Plane) :
    fderiv ℝ (fun q => fderiv ℝ (f ∘ sideReadout) q v) p v =
      fderiv ℝ (fderiv ℝ f) (sideReadout p) (sideReadout v) (sideReadout v) := by
  have hcont : Continuous sideReadout := (funext readoutD_apply) ▸ readoutD.continuous
  have he : (fun q => fderiv ℝ (f ∘ sideReadout) q v) =ᶠ[𝓝 p]
      (fun q => fderiv ℝ f q (sideReadout v)) ∘ sideReadout := by
    filter_upwards [hcont.continuousAt.eventually (hf.eventually (by norm_num))] with q hq
    exact derivative_readout (hq.differentiableAt (by norm_num)) v
  have hD := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hq : DifferentiableAt ℝ (fun q => fderiv ℝ f q (sideReadout v)) (sideReadout p) :=
    hD.clm_apply (differentiableAt_const (sideReadout v))
  rw [he.fderiv_eq, derivative_readout hq, fderiv_clm_apply hD (differentiableAt_const (sideReadout v))]
  simp

/-- The Euclidean second derivative sum scales by the inverse squared
inradius under the side-normal readout. -/
theorem flat_readout {f : Plane → ℝ} {p : Plane}
    (hf : ContDiffAt ℝ 2 f (sideReadout p)) :
    flatLaplacian (f ∘ sideReadout) p = inradiusSq⁻¹ * flatLaplacian f (sideReadout p) := by
  let x : Plane := (1, 0)
  let y : Plane := (0, 1)
  let a := c / r
  let b := s / r
  have hx : sideReadout x = a • x + b • y := by
    apply Prod.ext <;> simp [sideReadout, sideCoordinates, x, y, a, b, smul_eq_mul, neg_div]
  have hy : sideReadout y = b • x - a • y := by
    apply Prod.ext <;> simp [sideReadout, sideCoordinates, x, y, a, b, smul_eq_mul, neg_div]
  have hscale : a ^ 2 + b ^ 2 = inradiusSq⁻¹ := by
    dsimp only [a, b]
    rw [div_pow, div_pow, ← add_div, add_comm (c ^ 2), Real.sin_sq_add_cos_sq,
      Real.sq_sqrt OctagonTrialCoordinates.inradiusSq_pos.le, one_div]
  let B := fderiv ℝ (fderiv ℝ f) (sideReadout p)
  have hD := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hsecond (v : Plane) : fderiv ℝ (fun z => fderiv ℝ f z v) (sideReadout p) v = B v v := by
    rw [fderiv_clm_apply hD (differentiableAt_const v)]
    simp [B]
  change -(fderiv ℝ (fun q => fderiv ℝ (f ∘ sideReadout) q x) p x +
      fderiv ℝ (fun q => fderiv ℝ (f ∘ sideReadout) q y) p y) =
    inradiusSq⁻¹ * -(fderiv ℝ (fun q => fderiv ℝ f q x) (sideReadout p) x +
      fderiv ℝ (fun q => fderiv ℝ f q y) (sideReadout p) y)
  rw [second_readout hf, second_readout hf, hsecond, hsecond, ← hscale, hx, hy]
  change -(B (a • x + b • y) (a • x + b • y) + B (b • x - a • y) (b • x - a • y)) = _
  simp only [map_add, map_sub, map_smul, IsAddApply.add_apply,
    IsSubApply.sub_apply, IsSMulApply.smul_apply, smul_eq_mul]
  ring

end Bolza.KYBall.KleinResidualSideCoordinates

#print axioms Bolza.KYBall.KleinResidualSideCoordinates.sideReadout_formula
#print axioms Bolza.KYBall.KleinResidualSideCoordinates.mem_iff
#print axioms Bolza.KYBall.KleinResidualSideCoordinates.image_wedge
#print axioms Bolza.KYBall.KleinResidualSideCoordinates.integral_sideReadout

#print axioms Bolza.KYBall.KleinResidualSideCoordinates.euler_readout
#print axioms Bolza.KYBall.KleinResidualSideCoordinates.euler_second_readout
#print axioms Bolza.KYBall.KleinResidualSideCoordinates.flat_readout
