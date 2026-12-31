/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.ThinPartCayleySchwarz
import Bolza.ThinPartNativeClassification
import Bolza.WPNativeQuadraticPullback

noncomputable section
set_option autoImplicit false

namespace Bolza.HolomorphicCoverAction

open Filter ThinPartUniformizingAction ThinPartNativeClassification
open WPNativeQuadraticPullback (upperExpression upper_expression_analytic)
open scoped Topology UpperHalfPlane MatrixGroups Manifold ContDiff ComplexConjugate

local notation "C" => 𝓘(ℂ, ℂ)

/-- The imaginary-axis reflection has no complex differential at the
upper-half-plane point I. -/
private theorem reflection_not_holomorphic : ¬ ContMDiff C C ω reflect := by
  intro h
  let z := (UpperHalfPlane.I : ℂ)
  have hEq : (fun w : ℂ => -conj w) =ᶠ[𝓝 z] upperExpression reflect := by
    have hOpen : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
    have hz : z ∈ {w : ℂ | 0 < w.im} := UpperHalfPlane.I.im_pos
    filter_upwards [hOpen.mem_nhds hz] with w hw
    let point : ℍ := ⟨w, hw⟩
    have hpoint : UpperHalfPlane.ofComplex w = point :=
      UpperHalfPlane.ofComplex_apply point
    rw [upperExpression, hpoint]
    apply Complex.ext <;> simp [reflect, point]
  let R := -(Complex.conjCLE : ℂ →L[ℝ] ℂ)
  have hR : HasFDerivAt (upperExpression reflect) R z :=
    ((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.neg).congr_of_eventuallyEq hEq.symm
  obtain ⟨L, hL⟩ := (upper_expression_analytic reflect h UpperHalfPlane.I).differentiableAt
    (by simp)
  have hSame := (hL.restrictScalars ℝ).unique hR
  have hOne : L 1 = -1 := by
    simpa [R] using congrArg (fun T : ℂ →L[ℝ] ℂ => T 1) hSame
  have hI : L Complex.I = Complex.I := by
    simpa [R] using congrArg (fun T : ℂ →L[ℝ] ℂ => T Complex.I) hSame
  have hLinear : L Complex.I = Complex.I * L 1 := by
    simpa [smul_eq_mul] using L.map_smul Complex.I (1 : ℂ)
  have hImpossible : Complex.I = -Complex.I := by
    simpa [hI, hOne] using hLinear
  have hImaginary := congrArg Complex.im hImpossible
  norm_num at hImaginary

/-- A biholomorphic equivalence of the actual upper half-plane is the
positive native action of an SL2 matrix. -/
theorem exists_nativeSL2 (F : Diffeomorph C C ℍ ℍ ω) :
    ∃ a : SL(2, ℝ), ∀ z : ℍ, F z = nativeSL2 a z := by
  obtain ⟨a, ha | ha⟩ := classification (ThinPartCayleySchwarz.nativeIsometry F)
  · exact ⟨a, ha⟩
  · exfalso
    apply reflection_not_holomorphic
    let H := (ThinPartCayleySchwarz.sl2Diffeomorph a).symm
    have hcomp : ContMDiff C C ω (fun z : ℍ => H (F z)) :=
      H.contMDiff.comp F.contMDiff
    have he : (fun z : ℍ => H (F z)) = reflect := by
      funext z
      change (nativeSL2 a).symm (F z) = reflect z
      have hz : F z = nativeSL2 a (reflect z) := ha z
      rw [hz, (nativeSL2 a).symm_apply_apply]
    rwa [he] at hcomp

set_option pp.fullNames true in
#print axioms exists_nativeSL2

end Bolza.HolomorphicCoverAction
