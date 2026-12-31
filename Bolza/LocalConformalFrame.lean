/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TrialDifferential
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section
noncomputable section
namespace Bolza.LocalConformalFrame
open Complex Topology
open scoped ContDiff Manifold
open GluedCurve CurveAtlas

local notation "Ic" => 𝓘(ℝ, ℂ)
local notation "R" => 𝓘(ℝ, ℝ)

/-- The actual differential of a curve chart, with its inverse derivative. -/
def coordinates (i : Bool) (k : Kind) (p : Space) (hp : p ∈ (chart i k).source) :
    TangentSpace Ic p ≃L[ℝ] ℂ :=
  (mdifferentiable_of_mem_atlas (I := Ic) (chart_mem i k)).mfderiv hp

variable (i : Bool) (k : Kind) (p : Space) (hp : p ∈ (chart i k).source)

/-- Local conformal metric with convention g = rho |dz|². This is specified
local data, not an identification with the physical Bolza metric. -/
def metric (rho : ℝ) : TangentSpace Ic p →ₗ[ℝ] TangentSpace Ic p →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun v w => rho * inner ℝ (coordinates i k p hp v) (coordinates i k p hp w))
    (by intros; simp [inner_add_left, mul_add])
    (by intros; simp [real_inner_smul_left, mul_assoc, mul_left_comm])
    (by intros; simp [inner_add_right, mul_add])
    (by intros; simp [real_inner_smul_right, mul_assoc, mul_left_comm])

theorem metric_apply (rho : ℝ) (v w : TangentSpace Ic p) :
    metric i k p hp rho v w =
      rho * inner ℝ (coordinates i k p hp v) (coordinates i k p hp w) := rfl

theorem metric_symmetric (rho : ℝ) (v w : TangentSpace Ic p) :
    metric i k p hp rho v w = metric i k p hp rho w v := by
  simp only [metric_apply, real_inner_comm]

theorem metric_positive (rho : ℝ) (hrho : 0 < rho) (v : TangentSpace Ic p)
    (hv : v ≠ 0) : 0 < metric i k p hp rho v v := by
  rw [metric_apply]
  apply mul_pos hrho
  exact real_inner_self_pos.mpr (fun h => hv ((coordinates i k p hp).injective (by simpa using h)))

/-- The pulled-back (1,i) frame scales by the reciprocal square root of the
metric density. No global continuous frame is asserted. -/
def frame (rho : ℝ) (j : Fin 2) : TangentSpace Ic p :=
  (coordinates i k p hp).symm ((1 / Real.sqrt rho : ℝ) • Complex.orthonormalBasisOneI j)

theorem coordinates_frame (rho : ℝ) (j : Fin 2) :
    coordinates i k p hp (frame i k p hp rho j) =
      (1 / Real.sqrt rho : ℝ) • Complex.orthonormalBasisOneI j :=
  (coordinates i k p hp).apply_symm_apply _

theorem orthonormal (rho : ℝ) (hrho : 0 < rho) (j l : Fin 2) :
    metric i k p hp rho (frame i k p hp rho j) (frame i k p hp rho l) =
      if j = l then 1 else 0 := by
  rw [metric_apply, coordinates_frame, coordinates_frame,
    real_inner_smul_left, real_inner_smul_right,
    Complex.orthonormalBasisOneI.inner_eq_ite]
  have hs : Real.sqrt rho ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hrho)
  have hsq := Real.sq_sqrt hrho.le
  split_ifs <;> field_simp <;> nlinarith

/-- The coordinate derivative chain rule uses the actual chart inverse. -/
theorem differential_in_coordinates {J : Type*} (s : Finset J) (a b : J → ℕ)
    (c : J → Fin 2) (coef : J → ℝ) (v : ℂ) :
    TrialDifferential.differential s a b c coef p ((coordinates i k p hp).symm v) =
      fderiv ℝ (fun z => TrialDifferential.values s a b c coef ((chart i k).symm z))
        (chart i k p) v := by
  have he := mdifferentiable_of_mem_atlas (I := Ic) (chart_mem i k)
  have h := mfderiv_comp_apply_of_eq (chart i k p)
    (TrialDifferential.has_differential s a b c coef p).mdifferentiableAt
    (he.mdifferentiableAt_symm ((chart i k).map_source hp)) ((chart i k).left_inv hp) v
  rw [mfderiv_eq_fderiv] at h
  change fderiv ℝ (fun z => TrialDifferential.values s a b c coef ((chart i k).symm z))
    (chart i k p) v =
    TrialDifferential.differential s a b c coef p ((coordinates i k p hp).symm v) at h
  exact h.symm

/-- Actual directional derivatives in the local orthonormal frame. -/
theorem differential_frame {J : Type*} (s : Finset J) (a b : J → ℕ)
    (c : J → Fin 2) (coef : J → ℝ) (rho : ℝ) (j : Fin 2) :
    TrialDifferential.differential s a b c coef p (frame i k p hp rho j) =
      (1 / Real.sqrt rho) *
        fderiv ℝ (fun z => TrialDifferential.values s a b c coef ((chart i k).symm z))
          (chart i k p) (Complex.orthonormalBasisOneI j) := by
  rw [frame, differential_in_coordinates]
  simp only [map_smul, smul_eq_mul]

/-- The actual complex gradient coefficient in the constructed local frame. -/
def coefficient {J : Type*} (s : Finset J) (a b : J → ℕ) (c : J → Fin 2)
    (coef : J → ℝ) (rho : ℝ) : ℂ :=
  (1 / 2 : ℂ) *
    ((TrialDifferential.differential s a b c coef p (frame i k p hp rho 0) : ℂ) -
      Complex.I * (TrialDifferential.differential s a b c coef p (frame i k p hp rho 1) : ℂ))

/-- Wirtinger coefficient of the actual chart pullback, before metric scaling. -/
def coordinateCoefficient {J : Type*} (s : Finset J) (a b : J → ℕ) (c : J → Fin 2)
    (coef : J → ℝ) : ℂ :=
  let D := fderiv ℝ (fun z => TrialDifferential.values s a b c coef ((chart i k).symm z))
    (chart i k p)
  (1 / 2 : ℂ) * ((D 1 : ℂ) - Complex.I * (D Complex.I : ℂ))

theorem coefficient_formula {J : Type*} (s : Finset J) (a b : J → ℕ)
    (c : J → Fin 2) (coef : J → ℝ) (rho : ℝ) :
    coefficient i k p hp s a b c coef rho =
      ((1 / Real.sqrt rho : ℝ) : ℂ) * coordinateCoefficient i k p s a b c coef := by
  simp only [coefficient, differential_frame, coordinateCoefficient,
    Complex.coe_orthonormalBasisOneI, Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.ofReal_mul]
  ring

theorem coefficient_norm_sq {J : Type*} (s : Finset J) (a b : J → ℕ)
    (c : J → Fin 2) (coef : J → ℝ) (rho : ℝ) :
    4 * ‖coefficient i k p hp s a b c coef rho‖ ^ 2 =
      (TrialDifferential.differential s a b c coef p (frame i k p hp rho 0)) ^ 2 +
      (TrialDifferential.differential s a b c coef p (frame i k p hp rho 1)) ^ 2 := by
  unfold coefficient
  rw [norm_mul, mul_pow, Complex.sq_norm
    ((TrialDifferential.differential s a b c coef p (frame i k p hp rho 0) : ℂ) -
      Complex.I * (TrialDifferential.differential s a b c coef p (frame i k p hp rho 1) : ℂ)),
    Complex.normSq_apply]
  norm_num [Complex.mul_re, Complex.mul_im]
  <;> ring

/-- The metric density cancels the normalized gradient's reciprocal density.
Identifying rho dz with physical volume is a separate geometric input. -/
theorem density_cancellation {J : Type*} (s : Finset J) (a b : J → ℕ)
    (c : J → Fin 2) (coef : J → ℝ) (rho : ℝ) (hrho : 0 < rho) :
    rho * (4 * ‖coefficient i k p hp s a b c coef rho‖ ^ 2) =
      (fderiv ℝ (fun z => TrialDifferential.values s a b c coef ((chart i k).symm z))
        (chart i k p) 1) ^ 2 +
      (fderiv ℝ (fun z => TrialDifferential.values s a b c coef ((chart i k).symm z))
        (chart i k p) Complex.I) ^ 2 := by
  rw [coefficient_norm_sq, differential_frame, differential_frame]
  simp only [Complex.coe_orthonormalBasisOneI, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hs : Real.sqrt rho ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hrho)
  have hscale : rho * (1 / Real.sqrt rho) ^ 2 = 1 := by
    field_simp
    exact (Real.sq_sqrt hrho.le).symm
  calc
    _ = (rho * (1 / Real.sqrt rho) ^ 2) *
        ((fderiv ℝ (fun z => TrialDifferential.values s a b c coef ((chart i k).symm z))
          (chart i k p) 1) ^ 2 +
         (fderiv ℝ (fun z => TrialDifferential.values s a b c coef ((chart i k).symm z))
          (chart i k p) Complex.I) ^ 2) := by ring
    _ = _ := by rw [hscale, one_mul]

/-- The local metric gradient of the actual trial, constructed by the inverse
chart derivative. The displayed 1/rho is distinct from the frame scaling. -/
def gradient {J : Type*} (s : Finset J) (a b : J → ℕ) (c : J → Fin 2)
    (coef : J → ℝ) (rho : ℝ) : TangentSpace Ic p :=
  let D := fderiv ℝ (fun z => TrialDifferential.values s a b c coef ((chart i k).symm z))
    (chart i k p)
  (coordinates i k p hp).symm
    ((1 / rho : ℝ) • ((D 1 : ℂ) + Complex.I * (D Complex.I : ℂ)))

/-- The constructed gradient represents the actual manifold differential. -/
theorem gradient_pairing {J : Type*} (s : Finset J) (a b : J → ℕ)
    (c : J → Fin 2) (coef : J → ℝ) (rho : ℝ) (hrho : 0 < rho)
    (v : TangentSpace Ic p) :
    metric i k p hp rho (gradient i k p hp s a b c coef rho) v =
      TrialDifferential.differential s a b c coef p v := by
  have hd := differential_in_coordinates i k p hp s a b c coef (coordinates i k p hp v)
  rw [(coordinates i k p hp).symm_apply_apply] at hd
  rw [hd, metric_apply, gradient, ContinuousLinearEquiv.apply_symm_apply,
    real_inner_smul_left]
  have hz : coordinates i k p hp v =
      (coordinates i k p hp v).re • (1 : ℂ) +
      (coordinates i k p hp v).im • Complex.I := by
    apply Complex.ext <;> simp [Complex.real_smul]
  conv_rhs => rw [hz, map_add, map_smul, map_smul]
  simp [Complex.inner, Complex.mul_re, Complex.mul_im, smul_eq_mul]
  field_simp [ne_of_gt hrho]
  <;> ring

/-- The actual local metric gradient has the normalization consumed by the
nonlinear energy library. -/
theorem gradient_norm_sq {J : Type*} (s : Finset J) (a b : J → ℕ)
    (c : J → Fin 2) (coef : J → ℝ) (rho : ℝ) (hrho : 0 < rho) :
    metric i k p hp rho (gradient i k p hp s a b c coef rho)
      (gradient i k p hp s a b c coef rho) =
      4 * ‖coefficient i k p hp s a b c coef rho‖ ^ 2 := by
  have hc := density_cancellation i k p hp s a b c coef rho hrho
  apply (mul_left_cancel₀ (ne_of_gt hrho))
  rw [hc]
  simp [metric_apply, gradient, real_inner_smul_left, real_inner_smul_right,
    Complex.inner, Complex.mul_re, Complex.mul_im]
  field_simp [ne_of_gt hrho]
  <;> ring

theorem gradient_unique {J : Type*} (s : Finset J) (a b : J → ℕ)
    (c : J → Fin 2) (coef : J → ℝ) (rho : ℝ) (hrho : 0 < rho)
    (v : TangentSpace Ic p)
    (hv : ∀ w, metric i k p hp rho v w = TrialDifferential.differential s a b c coef p w) :
    v = gradient i k p hp s a b c coef rho := by
  by_contra hne
  have hpos := metric_positive i k p hp rho hrho
    (v - gradient i k p hp s a b c coef rho) (sub_ne_zero.mpr hne)
  have hz : metric i k p hp rho
      (v - gradient i k p hp s a b c coef rho)
      (v - gradient i k p hp s a b c coef rho) = 0 := by
    simp only [map_sub, LinearMap.sub_apply, hv,
      gradient_pairing i k p hp s a b c coef rho hrho, sub_self]
  linarith

/-- A genuine curve tangent-space example detects rho versus rho squared. -/
theorem infinity_density_four :
    coordinates true .zero infinity infinity_chart
        (frame true .zero infinity infinity_chart 4 0) = (1 / 2 : ℂ) ∧
    coordinates true .zero infinity infinity_chart
        (frame true .zero infinity infinity_chart 4 1) = (1 / 2 : ℂ) * Complex.I ∧
    metric true .zero infinity infinity_chart 4
        (frame true .zero infinity infinity_chart 4 0)
        (frame true .zero infinity infinity_chart 4 0) = 1 := by
  have hs4 : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  constructor
  · rw [coordinates_frame]
    norm_num [hs4, Complex.coe_orthonormalBasisOneI, Complex.real_smul]
  constructor
  · rw [coordinates_frame]
    norm_num [hs4, Complex.coe_orthonormalBasisOneI, Complex.real_smul]
  · simpa using orthonormal true .zero infinity infinity_chart 4 (by norm_num) 0 0

end Bolza.LocalConformalFrame
