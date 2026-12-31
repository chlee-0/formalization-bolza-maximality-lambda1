/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.PlaneTestMargins
import Bolza.SpectralTrace.LineTestSpline
import Bolza.SpectralTrace.OrientedTriangleDomain
import Bolza.SpectralTrace.RhoCapOrbital
import Bolza.SpectralTrace.ShortDisplacement
import Bolza.SpectralTrace.SigmaCapFormulaIdentity
import Bolza.SpectralTrace.SigmaCapFormulaKernel
import Bolza.SpectralTrace.SigmaCapFormulaOrbital
import Bolza.SpectralTrace.SigmaCapNumerics

/-! The trace test in degree two: a unitary representation of the oriented triangle group with the traces `w2Trace` has no
smooth mode at or below four. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.PlaneCap

open MeasureTheory Set
open scoped UpperHalfPlane BigOperators Matrix
open PlaneTestMargins (w2Trace w2_sum w2Kernel w2_cap)
open BolzaTriangleGeometry (orientedFundamentalPolygon)
open BolzaTriangleGeometryNormalizer (orientedGroup)
open ConvolutionLineTest (lineTest)
open EigenfunctionMultiplierDisk (upperCoordinates)
open LineExclusion (kα)
open SigmaCapClassesElliptic (coneOrder coneRotation)
open SigmaCapClassesProfile (halfProfile k₂)
open SigmaModeDomainBase (DomainL2)
open ThinPartAmbientCharts (action)
open TwistedKernel (kernel)

local notation "F" => orientedFundamentalPolygon
local instance : MulAction orientedGroup ℍ := action orientedGroup

private theorem integral_w2Kernel : (∫ x in Ioi (0 : ℝ), lineTest x * w2Kernel x) =
    1 / 2 * (∫ x in Ioi (0 : ℝ), lineTest x * kα 0 x) + 1 / 4 * (∫ x in Ioi (0 : ℝ), lineTest x * kα (-1) x) -
      2 / 3 * ∫ x in Ioi (0 : ℝ), lineTest x * kα (-(1 / 2)) x := by
  have h {α : ℝ} (hα : α < 1) : IntegrableOn (fun x => lineTest x * kα α x) (Ioi 0) :=
    SigmaCapFormulaKernel.integrableOn_lineTest_mul_cosh_div hα
  have h0 := (h (by norm_num : (0 : ℝ) < 1)).const_mul (1 / 2)
  have h1 := (h (by norm_num : (-1 : ℝ) < 1)).const_mul (1 / 4)
  have h2 := (h (by norm_num : (-(1 / 2) : ℝ) < 1)).const_mul (2 / 3)
  have h3 : IntegrableOn (fun x => 1 / 2 * (lineTest x * kα 0 x) + 1 / 4 * (lineTest x * kα (-1) x)) (Ioi 0) := h0.add h1
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_add h0 h1, ← integral_sub h3 h2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [w2Kernel]
  ring

/-- The cap of the triangle in degree two, from the traces on the cone classes. -/
theorem cap_formula (χ : orientedGroup →* Matrix.unitaryGroup (Fin 2) ℂ)
    (hTrace : ∀ (i : Fin 3) (n : ℕ), n ∈ Finset.Ico 1 (coneOrder i) → Matrix.trace (χ (coneRotation i ^ n)).val = w2Trace i n) :
    (∫ z in F, ∫ w in F, ∑ i, ∑ j, ‖kernel χ halfProfile z w i j‖ ^ 2) =
      2 / 3 * (-(1 / 8) * (∫ x in Ioi (0 : ℝ), deriv lineTest x / Real.sinh (x / 2))) +
        (∫ x in Ioi (0 : ℝ), lineTest x * w2Kernel x) := by
  let J (α : ℝ) : ℂ := ((∫ x in Ioi (0 : ℝ), lineTest x * kα α x : ℝ) : ℂ)
  have hcone : (∑ i : Fin 3, ∑ n ∈ Finset.Ico 1 (coneOrder i),
      Matrix.trace (χ (coneRotation i ^ n)).val / (coneOrder i : ℂ) * ∫ z : ℍ, k₂ (dist z ((coneRotation i ^ n) • z))) =
      ∑ i : Fin 3, ∑ n ∈ Finset.Ico 1 (LineExclusion.coneOrder i),
        w2Trace i n / (LineExclusion.coneOrder i : ℂ) * J (Real.cos (2 * Real.pi * (n : ℝ) / (LineExclusion.coneOrder i : ℝ))) := by
    change _ = ∑ i : Fin 3, ∑ n ∈ Finset.Ico 1 (coneOrder i), _
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun n hn => ?_
    obtain ⟨hn₁, hn₂⟩ := Finset.mem_Ico.mp hn
    rw [hTrace i n hn, SigmaCapFormulaOrbital.cone_integral i n hn₁ hn₂]
    rfl
  have hid : (Fintype.card (Fin 2) : ℂ) * k₂ 0 * ((Real.pi / 12 : ℝ) : ℂ) =
      ((2 / 3 * (-(1 / 8) * (∫ x in Ioi (0 : ℝ), deriv lineTest x / Real.sinh (x / 2))) : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, ← SigmaCapFormulaIdentity.identity_term, Fintype.card_fin]
    push_cast
    ring
  apply Complex.ofReal_injective
  rw [RhoCapOrbital.cap_orbital_finite χ ShortDisplacement.short_displacement_fixed, hid, hcone, w2_sum J, integral_w2Kernel]
  simp only [J]
  push_cast
  ring

theorem cap_lt (χ : orientedGroup →* Matrix.unitaryGroup (Fin 2) ℂ)
    (hTrace : ∀ (i : Fin 3) (n : ℕ), n ∈ Finset.Ico 1 (coneOrder i) → Matrix.trace (χ (coneRotation i ^ n)).val = w2Trace i n) :
    (∫ z in F, ∫ w in F, ∑ i, ∑ j, ‖kernel χ halfProfile z w i j‖ ^ 2) < 911 / 1152 := by
  rw [cap_formula χ hTrace, LineTestSpline.lineTest_eq_spline]
  exact w2_cap SigmaCapNumerics.spline _ SigmaCapNumerics.spline_contDiff.continuous SigmaCapNumerics.spline_nonneg
    (fun _ h => SigmaCapNumerics.spline_eq_zero h) SigmaCapNumerics.integral_spline_Ioi SigmaCapNumerics.identity_bound

/-- A unit smooth mode in degree two with these traces has an eigenvalue above four. -/
theorem four_lt_of_plane_mode (χ : orientedGroup →* Matrix.unitaryGroup (Fin 2) ℂ)
    (hTrace : ∀ (i : Fin 3) (n : ℕ), n ∈ Finset.Ico 1 (coneOrder i) → Matrix.trace (χ (coneRotation i ^ n)).val = w2Trace i n)
    (e : ℝ) (v : DomainL2 F (Fin 2)) (u : ℍ → Fin 2 → ℂ) (hv : ‖v‖ = 1)
    (hχ : ∀ (γ : orientedGroup) (w : ℍ), u (γ • w) = (χ γ).val *ᵥ u w)
    (hu : ∀ i, ContDiffOn ℝ 2 (upperCoordinates (fun w => u w i)) UpperHalfPlane.upperHalfPlaneSet)
    (he : ∀ i w, TauCeti.UpperHalfPlane.hyperbolicLaplacian (fun a => u a i) w = (e : ℂ) * u w i)
    (hvu : (v : ℍ → EuclideanSpace ℂ (Fin 2)) =ᵐ[volume.restrict F] fun w => WithLp.toLp 2 (u w)) : 4 < e :=
  OrientedTriangleDomain.four_lt_of_smooth_triangle_mode χ e v u hv hχ hu he hvu (cap_lt χ hTrace).le

end Bolza.SpectralTrace.PlaneCap

#print axioms Bolza.SpectralTrace.PlaneCap.cap_formula
#print axioms Bolza.SpectralTrace.PlaneCap.cap_lt
#print axioms Bolza.SpectralTrace.PlaneCap.four_lt_of_plane_mode
