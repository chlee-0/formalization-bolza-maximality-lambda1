/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.ThinPartGnomonicJacobian

/-! The Lebesgue change of variables for the unit-square chart.
It uses the existing Cartesian gnomonic differential on the same open
stereographic chamber as the native first-sheet energy identity.
-/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.TrialCertificate.SquareChart

open Set MeasureTheory
open ThinPartGnomonicJacobian (H H_pos projectPlane projectDifferential)

local notation "Plane" => ThinPartFermi.Plane
local notation "Φ" => ThinPartRealModel.coordinates
local notation "T" => Φ '' ThinPartChamberTopology.domain

/-- The square before assigning the two gnomonic coordinates. -/
def square : Set Plane := Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1

/-- Cartesian gnomonic coordinates `(p,q) = (r,r*t)`. -/
def gnomonic (x : Plane) : Plane := (x.1, x.1 * x.2)

private def complexGnomonic (x : Plane) : ℂ := ⟨x.1, x.1 * x.2⟩

/-- First-sheet stereographic coordinates over the square. -/
def point (x : Plane) : Plane := projectPlane (gnomonic x)

/-- Euclidean area Jacobian in the stereographic coordinate. -/
def jacobian (x : Plane) : ℝ := x.1 / (H (gnomonic x) * (H (gnomonic x) + 1) ^ 2)

private theorem square_open : IsOpen square := isOpen_Ioo.prod isOpen_Ioo

private theorem gnomonic_bijOn :
    BijOn complexGnomonic square ThinPartGnomonicChamber.triangle := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    change 0 < x.1 * x.2 ∧ x.1 * x.2 < x.1 ∧ x.1 < 1
    exact ⟨mul_pos hx.1.1 hx.2.1,
      by simpa only [mul_one] using mul_lt_mul_of_pos_left hx.2.2 hx.1.1, hx.1.2⟩
  · intro x hx y _ hxy
    have h₁ : x.1 = y.1 := congrArg Complex.re hxy
    have h₂ : x.1 * x.2 = y.1 * y.2 := congrArg Complex.im hxy
    rw [← h₁] at h₂
    exact Prod.ext h₁ (mul_left_cancel₀ hx.1.1.ne' h₂)
  · intro w hw
    have hr : 0 < w.re := hw.1.trans hw.2.1
    have ht : w.im / w.re < 1 :=
      (div_lt_iff₀ hr).2 (by simpa only [one_mul] using hw.2.1)
    refine ⟨(w.re, w.im / w.re), ⟨⟨hr, hw.2.2⟩, ⟨div_pos hw.1 hr, ht⟩⟩, ?_⟩
    apply Complex.ext
    · rfl
    · change w.re * (w.im / w.re) = w.im
      rw [mul_comm w.re, div_mul_cancel₀ _ hr.ne']

theorem point_eq (x : Plane) :
    point x = Φ (ThinPartGnomonicChamber.project (⟨x.1, x.1 * x.2⟩ : ℂ)) := by
  obtain ⟨hr, hi⟩ := ThinPartGnomonicChamber.project_components (complexGnomonic x)
  change projectPlane (gnomonic x) =
    ((ThinPartGnomonicChamber.project (complexGnomonic x)).re,
      (ThinPartGnomonicChamber.project (complexGnomonic x)).im)
  rw [projectPlane, ThinPartGnomonicJacobian.H_eq]
  exact (Prod.ext hr hi).symm

private theorem point_image : point '' square = T := by
  have hpoint : point = Φ ∘ ThinPartGnomonicChamber.project ∘ complexGnomonic :=
    funext point_eq
  rw [hpoint, Set.image_comp, Set.image_comp, gnomonic_bijOn.image_eq,
    ThinPartGnomonicChamber.project_bijOn.image_eq]

private theorem point_injOn : InjOn point square := by
  intro x hx y hy hxy
  rw [point_eq x, point_eq y] at hxy
  exact gnomonic_bijOn.injOn hx hy
    (ThinPartGnomonicChamber.project_bijOn.injOn (gnomonic_bijOn.mapsTo hx)
      (gnomonic_bijOn.mapsTo hy) (ThinPartRealModel.coordinates.injective hxy))

private def gnomonicMatrix (x : Plane) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 0; x.2, x.1]

private def gnomonicDifferential (x : Plane) : Plane →L[ℝ] Plane :=
  (Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ)
    (gnomonicMatrix x)).toContinuousLinearMap

private theorem gnomonic_hasFDerivAt (x : Plane) :
    HasFDerivAt gnomonic (gnomonicDifferential x) x := by
  have hr := hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := x)
  have ht := hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := x)
  have h := hr.prodMk (hr.mul ht)
  change HasFDerivAt gnomonic _ x at h
  convert h using 1
  apply ContinuousLinearMap.ext
  intro v
  change (Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ)
    (gnomonicMatrix x)) v = _
  rw [gnomonicMatrix, Matrix.toLin_finTwoProd_apply]
  apply Prod.ext <;> simp [smul_eq_mul, mul_comm, add_comm]

private theorem gnomonic_determinant (x : Plane) :
    LinearMap.det (gnomonicDifferential x).toLinearMap = x.1 := by
  change LinearMap.det (Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ)
    (gnomonicMatrix x)) = _
  rw [LinearMap.det_toLin]
  simp [gnomonicMatrix, Matrix.det_fin_two]

private def differential (x : Plane) : Plane →L[ℝ] Plane :=
  (projectDifferential (gnomonic x)).comp (gnomonicDifferential x)

private theorem point_hasFDerivAt (x : Plane) : HasFDerivAt point (differential x) x :=
  (ThinPartGnomonicJacobian.project_hasFDerivAt (gnomonic x)).comp x (gnomonic_hasFDerivAt x)

private theorem determinant (x : Plane) :
    LinearMap.det (differential x).toLinearMap = jacobian x := by
  change LinearMap.det ((projectDifferential (gnomonic x)).toLinearMap.comp
    (gnomonicDifferential x).toLinearMap) = _
  rw [LinearMap.det_comp, ThinPartGnomonicJacobian.project_determinant, gnomonic_determinant]
  simp [jacobian, div_eq_mul_inv, mul_comm]

private theorem jacobian_pos (x : Plane) (hx : x ∈ square) : 0 < jacobian x :=
  div_pos hx.1.1 (mul_pos (H_pos _) (sq_pos_of_pos (by linarith [H_pos (gnomonic x)])))

/-- The actual area substitution from the square to the open first-sheet
stereographic chamber. -/
theorem integral_substitution (f : Plane → ℝ) :
    (∫ z in T, f z) = ∫ x in square, jacobian x * f (point x) := by
  rw [← point_image]
  have h := integral_image_eq_integral_abs_det_fderiv_smul ((volume : Measure ℝ).prod volume)
    square_open.measurableSet
    (fun x _ => (point_hasFDerivAt x).hasFDerivWithinAt) point_injOn f
  refine h.trans (setIntegral_congr_fun square_open.measurableSet ?_)
  intro x hx
  change |LinearMap.det (differential x).toLinearMap| * f (point x) = _
  rw [determinant, abs_of_pos (jacobian_pos x hx)]

/-- The same change of variables transfers integrability for Fubini. -/
theorem integrable_substitution (f : Plane → ℝ) :
    IntegrableOn f T ↔ IntegrableOn (fun x => jacobian x * f (point x)) square := by
  rw [← point_image]
  have h := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul ((volume : Measure ℝ).prod volume)
    square_open.measurableSet
    (fun x _ => (point_hasFDerivAt x).hasFDerivWithinAt) point_injOn f
  refine h.trans (integrableOn_congr_fun ?_ square_open.measurableSet)
  intro x hx
  change |LinearMap.det (differential x).toLinearMap| * f (point x) = _
  rw [determinant, abs_of_pos (jacobian_pos x hx)]

end Bolza.KYBall.TrialCertificate.SquareChart
