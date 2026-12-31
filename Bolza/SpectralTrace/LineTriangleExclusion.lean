/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.LineScalarTwist
import Bolza.SpectralTrace.LineCapFormula
import Bolza.SpectralTrace.LineSplineCap
import Bolza.SpectralTrace.LineExclusionModes
import Bolza.SpectralTrace.OrientedTriangleDomain
import Bolza.SpectralTrace.RhoModeRows
import Bolza.SpectralTrace.SigmaEllipticUnfoldIdentityMeasure
import Bolza.SpectralTrace.LineTestSpline

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.LineTriangleExclusion

open MeasureTheory Set
open scoped UpperHalfPlane Matrix ContDiff BigOperators InnerProductSpace
open BolzaTriangleGeometry (orientedFundamentalPolygon)
open BolzaTriangleGeometryNormalizer (orientedGroup)
open SigmaCapClassesElliptic (coneRotation coneOrder)
open SigmaModeDomainBase (DomainL2 halfKernel)
open ThinPartAmbientCharts (action)
open OrientedTriangleDomainAction OrientedTriangleDomainPolygon
open EigenfunctionMultiplierDisk (upperCoordinates)
open TauCeti.UpperHalfPlane (hyperbolicLaplacian hyperbolicLaplacian_apply)
open TheoryFirst.SigmaTriangularMode (transform transform_lower)
open SectorCountingBase (spectralParameter)
open ConvolutionLineTest (lineTest)
open LineScalarTwist (twist)
open LineExclusionModes (exists_orthonormal_coordinates exists_six_modes not_six_low)

local notation "F" => orientedFundamentalPolygon
local notation "μ" => (volume.restrict F : Measure ℍ)
local instance : MulAction orientedGroup ℍ := action orientedGroup

private theorem single_smooth (u : ℍ → ℂ) (i j : Fin 3)
    (hu : ContDiffOn ℝ 2 (upperCoordinates u) UpperHalfPlane.upperHalfPlaneSet) :
    ContDiffOn ℝ 2 (upperCoordinates (fun z => Pi.single (M := fun _ : Fin 3 => ℂ) i (u z) j)) UpperHalfPlane.upperHalfPlaneSet := by
  by_cases hij : j = i
  · subst j
    simpa only [Pi.single_eq_same] using hu
  · have hZero : ContDiffOn ℝ 2 (upperCoordinates (fun _ : ℍ => (0 : ℂ))) UpperHalfPlane.upperHalfPlaneSet :=
      contDiffOn_const
    simpa only [Pi.single_eq_of_ne hij] using hZero

private theorem laplacian_constant (c : ℂ) (z : ℍ) :
    hyperbolicLaplacian (fun _ => c) z = 0 := by
  simp [hyperbolicLaplacian_apply, Function.comp_def]

private theorem single_eigen (u : ℍ → ℂ) (e : ℝ) (i j : Fin 3) (z : ℍ)
    (he : ∀ z, hyperbolicLaplacian u z = (e : ℂ) * u z) :
    hyperbolicLaplacian (fun w => Pi.single (M := fun _ : Fin 3 => ℂ) i (u w) j) z = (e : ℂ) * Pi.single (M := fun _ : Fin 3 => ℂ) i (u z) j := by
  by_cases hij : j = i
  · subst j
    simpa only [Pi.single_eq_same] using he z
  · simp only [Pi.single_eq_of_ne hij, laplacian_constant, mul_zero]

private theorem sign_exclusion (χ : orientedGroup →* ℝ) (hχ : ∀ γ, ‖χ γ‖ = 1)
    (hSign : χ (coneRotation 0) = -1) (e : ℝ) (he : e ≤ 4)
    (V : Lp ℂ 2 μ) (U : ℍ → ℂ) (hNorm : ‖V‖ = 1)
    (hRep : (V : ℍ → ℂ) =ᵐ[μ] U)
    (hSmooth : ContDiffOn ℝ 2 (upperCoordinates U) UpperHalfPlane.upperHalfPlaneSet)
    (hEigen : ∀ z, hyperbolicLaplacian U z = (e : ℂ) * U z)
    (hEquiv : ∀ γ : orientedGroup, ∀ z, U (γ • z) = (χ γ : ℂ) * U z) : False := by
  let X := twist χ hχ
  have hTrace (i : Fin 3) (n : ℕ) (_ : n ∈ Finset.Ico 1 (coneOrder i)) :
      Matrix.trace (X (coneRotation i ^ n)).val = 3 * (![-1, 1, -1] i : ℂ) ^ n := by
    simpa [X, hSign] using LineScalarTwist.trace_cone χ hχ i n
  have hCap := LineCapFormula.cap_formula X (-1) (by norm_num) hTrace
  have hBound : (∫ z in F, ∫ w in F, ∑ i, ∑ j, ‖halfKernel X z w i j‖ ^ 2) ≤ 911 / 1152 := by
    exact hCap.le.trans LineSplineCap.sign_cap_lineTest.le
  have hOn : Orthonormal ℂ (fun _ : Unit => V) := by
    rw [orthonormal_iff_ite]
    intro j k
    cases j
    cases k
    rw [if_pos rfl]
    change inner ℂ V V = 1
    rw [inner_self_eq_norm_sq_to_K, hNorm]
    norm_num
  obtain ⟨W, hW, hWRep⟩ := exists_orthonormal_coordinates (ι := Fin 3) μ _ hOn
  let u (z : ℍ) := Pi.single (M := fun _ : Fin 3 => ℂ) (0 : Fin 3) (U z)
  have hvu : (W ((), 0) : ℍ → EuclideanSpace ℂ (Fin 3)) =ᵐ[μ] fun w => WithLp.toLp 2 (u w) := by
    exact (hWRep ((), 0)).trans (hRep.mono fun x hx =>
      congrArg (fun a : ℂ => WithLp.toLp 2 (Pi.single (M := fun _ : Fin 3 => ℂ) 0 a)) hx)
  have hXu (γ : orientedGroup) (z : ℍ) : u (γ • z) = (X γ).val *ᵥ u z := by
    change Pi.single (M := fun _ : Fin 3 => ℂ) (0 : Fin 3) (U (γ • z)) =
      ((χ γ : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) *ᵥ Pi.single (M := fun _ : Fin 3 => ℂ) 0 (U z)
    rw [hEquiv, Matrix.smul_mulVec, Matrix.one_mulVec]
    funext j
    by_cases h : j = 0 <;> simp [Pi.single_apply, h, smul_eq_mul]
  exact (not_lt_of_ge he) (OrientedTriangleDomain.four_lt_of_smooth_triangle_mode X e
    (W ((), 0)) u (hW.1 _) hXu (fun i => single_smooth U 0 i hSmooth)
    (fun i z => single_eigen U e 0 i z hEigen) hvu hBound)

private theorem trivial_exclusion (e : ℝ) (he : e ≤ 4)
    (V : Lp ℂ 2 μ) (U : ℍ → ℂ) (hNorm : ‖V‖ = 1)
    (hRep : (V : ℍ → ℂ) =ᵐ[μ] U)
    (hSmooth : ContDiffOn ℝ 2 (upperCoordinates U) UpperHalfPlane.upperHalfPlaneSet)
    (hEigen : ∀ z, hyperbolicLaplacian U z = (e : ℂ) * U z)
    (hEquiv : ∀ γ : orientedGroup, ∀ z, U (γ • z) = U z)
    (hMean : ∫ x, V x ∂μ = 0) : False := by
  letI := oriented_isometricSMul
  letI := oriented_properlyDiscontinuous
  letI := oriented_volume_invariant
  letI := oriented_countable
  have hμ : μ univ = ENNReal.ofReal (Real.pi / 12) := by
    rw [Measure.restrict_apply_univ, SigmaEllipticUnfoldIdentityMeasure.polygon_volume]
  letI : IsFiniteMeasure μ := ⟨by rw [hμ]; exact ENNReal.ofReal_lt_top⟩
  let c : ℂ := ((Real.sqrt (Real.pi / 12))⁻¹ : ℝ)
  have hConst : ‖c‖ ^ 2 * Measure.real μ univ = 1 := by
    dsimp only [c]
    unfold Measure.real
    rw [hμ, ENNReal.toReal_ofReal (by positivity), Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_pow, Real.sq_sqrt (by positivity)]
    exact inv_mul_cancel₀ (by positivity)
  obtain ⟨W, hW, hWRep⟩ := exists_six_modes μ c hConst V hNorm hMean
  let p (i : Fin 2 × Fin 3) : ℝ := ![0,e] i.1
  let w (i : Fin 2) : ℍ → ℂ := ![fun _ => c,U] i
  let u (i : Fin 2 × Fin 3) (z : ℍ) := Pi.single (M := fun _ : Fin 3 => ℂ) i.2 (w i.1 z)
  let X : orientedGroup →* Matrix.unitaryGroup (Fin 3) ℂ := 1
  have hTrace (i : Fin 3) (n : ℕ) (_ : n ∈ Finset.Ico 1 (coneOrder i)) :
      Matrix.trace (X (coneRotation i ^ n)).val = 3 * (![1, 1, 1] i : ℂ) ^ n := by
    fin_cases i <;> norm_num [X, Matrix.trace_one]
  have hCap := LineCapFormula.cap_formula X 1 (by norm_num) hTrace
  have hvu (j : Fin 2 × Fin 3) :
      (W j : ℍ → EuclideanSpace ℂ (Fin 3)) =ᵐ[μ] fun z => WithLp.toLp 2 (u j z) := by
    refine (hWRep j).trans ?_
    filter_upwards [hRep] with z hz
    rcases j with ⟨i, j⟩
    fin_cases i
    · rfl
    · change WithLp.toLp 2 (Pi.single (M := fun _ : Fin 3 => ℂ) j (V z)) = WithLp.toLp 2 (Pi.single (M := fun _ : Fin 3 => ℂ) j (U z))
      rw [hz]
  have hXu (j : Fin 2 × Fin 3) (γ : orientedGroup) (z : ℍ) :
      u j (γ • z) = (X γ).val *ᵥ u j z := by
    rcases j with ⟨i, j⟩
    rw [show (X γ).val = (1 : Matrix (Fin 3) (Fin 3) ℂ) from rfl, Matrix.one_mulVec]
    fin_cases i
    · rfl
    · exact congrArg (Pi.single (M := fun _ : Fin 3 => ℂ) j) (hEquiv γ z)
  have hReg (j : Fin 2 × Fin 3) (i : Fin 3) :
      ContDiffOn ℝ 2 (upperCoordinates (fun z => u j z i)) UpperHalfPlane.upperHalfPlaneSet := by
    rcases j with ⟨j, k⟩
    fin_cases j
    · exact single_smooth (fun _ => c) k i contDiffOn_const
    · exact single_smooth U k i hSmooth
  have hEig (j : Fin 2 × Fin 3) (i : Fin 3) (z : ℍ) :
      hyperbolicLaplacian (fun a => u j a i) z = (p j : ℂ) * u j z i := by
    rcases j with ⟨j, k⟩
    fin_cases j
    · exact single_eigen (fun _ => c) 0 k i z (fun x => by simp [laplacian_constant])
    · exact single_eigen U e k i z hEigen
  obtain ⟨R, hR⟩ := oriented_bounded UpperHalfPlane.I
  have hRows := RhoModeRows.finite_transform_sum_le X F oriented_measurableSet UpperHalfPlane.I R hR
    oriented_isFundamentalDomain p W u hW hXu hReg hEig hvu
  rw [show (∫ z in F, ∫ w in F, ∑ i, ∑ j, ‖halfKernel X z w i j‖ ^ 2) =
     -(1 / 8) * (∫ x in Ioi (0 : ℝ), deriv lineTest x / Real.sinh (x / 2)) +
        (∫ x in Ioi (0 : ℝ), lineTest x * LineExclusion.lineKernel 1 x) from hCap] at hRows
  rw [LineTestSpline.lineTest_eq_spline] at hRows
  apply not_six_low SigmaCapNumerics.spline _ SigmaCapNumerics.spline_contDiff.continuous
    SigmaCapNumerics.spline_nonneg (fun _ h => SigmaCapNumerics.spline_eq_zero h)
    SigmaCapNumerics.integral_spline_Ioi SigmaCapNumerics.identity_bound _ ?_ hRows
  intro j
  apply transform_lower
  rcases j with ⟨j, i⟩
  fin_cases j
  · norm_num [p]
  · exact he

/-- A unit scalar mode for a real sign-valued character at or below four
cannot occur on the oriented triangle. For the trivial character the mode
is required to have zero mean. -/
theorem not_low_scalar_mode (χ : orientedGroup →* ℝ) (hχ : ∀ γ, ‖χ γ‖ = 1)
    (e : ℝ) (he : e ≤ 4) (V : Lp ℂ 2 μ) (U : ℍ → ℂ) (hNorm : ‖V‖ = 1)
    (hRep : (V : ℍ → ℂ) =ᵐ[μ] U)
    (hSmooth : ContDiffOn ℝ 2 (upperCoordinates U) UpperHalfPlane.upperHalfPlaneSet)
    (hEigen : ∀ z, hyperbolicLaplacian U z = (e : ℂ) * U z)
    (hEquiv : ∀ γ : orientedGroup, ∀ z, U (γ • z) = (χ γ : ℂ) * U z)
    (hMean : (∀ γ, χ γ = 1) → ∫ x, V x ∂μ = 0) : False := by
  have hs := hχ (coneRotation 0)
  rw [Real.norm_eq_abs] at hs
  by_cases h : 0 ≤ χ (coneRotation 0)
  · rw [abs_of_nonneg h] at hs
    have hOne := LineScalarTwist.trivial_of_cone_value χ hχ hs
    exact trivial_exclusion e he V U hNorm hRep hSmooth hEigen
      (fun γ z => by simpa [hOne γ] using hEquiv γ z) (hMean hOne)
  · rw [abs_of_neg (lt_of_not_ge h)] at hs
    exact sign_exclusion χ hχ (by linarith) e he V U hNorm hRep hSmooth hEigen hEquiv

set_option pp.fullNames true in
#print axioms not_low_scalar_mode

end Bolza.SpectralTrace.LineTriangleExclusion
