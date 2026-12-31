/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYFrobeniusWronskian

/-! The derivative of the squared KY inverse coordinate from the
normalized Wronskian. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.KYFrobeniusInverseDerivative

open Complex Filter Topology KYInverseSchwarzRows
open KYFrobeniusWronskian
open NativeChamberSchwarzGaussBasis (wronskian)

open private lower_analytic upper_analytic from Bolza.KYBall.KYFrobeniusWronskian

set_option maxHeartbeats 1000000 in
/-- The Wronskian cancels the regular-row derivatives in the squared
coordinate, including at the centre. -/
theorem squareInverse_hasDerivAt {C : ℝ} (hC : C ≠ 0) {z : ℂ} (hz : (z ^ 4).re < 1) :
    HasDerivAt (squareInverse C)
      (upperRow (z ^ 4) / ((C : ℂ) * lowerRow (z ^ 4) ^ 3)) z := by
  let w := z ^ 4
  let f := lowerRow
  let g := upperRow
  have hCc : (C : ℂ) ≠ 0 := ofReal_ne_zero.mpr hC
  have hf : f w ≠ 0 := lower_ne hz
  have hW : f w * g w + 8 * w * wronskian f g w = 1 := by
    have hB : (1 / 8 : ℂ) * f w * g w + w * wronskian f g w = 1 / 8 := regularFactor_eq hz
    linear_combination 8 * hB
  have hRatio : HasDerivAt (fun u => g u / f u) (wronskian f g w / f w ^ 2) w := by
    convert ((upper_analytic hz).differentiableAt.hasDerivAt.div
      (lower_analytic hz).differentiableAt.hasDerivAt hf) using 1
    unfold wronskian
    ring
  have hFourth : HasDerivAt (fun u : ℂ => u ^ 4) (4 * z ^ 3) z := by
    convert (hasDerivAt_id z).pow 4 using 1 <;> first | rfl | norm_num
  have hLeft : HasDerivAt (fun u : ℂ => u / (C : ℂ)) (1 / (C : ℂ)) z :=
    (hasDerivAt_id z).div_const _
  let R := fun u : ℂ => g (u ^ 4) / f (u ^ 4)
  let d := wronskian f g w / f w ^ 2 * (4 * z ^ 3)
  have hR : HasDerivAt R d z := by
    have hComp := hRatio.comp_of_eq z hFourth (show w = z ^ 4 from rfl)
    simpa only [R, d, Function.comp_def] using hComp
  have hRSq : HasDerivAt (fun u => R u ^ 2) (2 * R z * d) z := by
    convert hR.pow 2 using 1 <;> first | rfl | norm_num
  have hProd : HasDerivAt (fun u : ℂ => u / (C : ℂ) * (g (u ^ 4) / f (u ^ 4)) ^ 2)
      (1 / (C : ℂ) * (g w / f w) ^ 2 +
        z / (C : ℂ) * (2 * (g w / f w) * (wronskian f g w / f w ^ 2 * (4 * z ^ 3)))) z :=
    hLeft.mul hRSq
  have hEq : 1 / (C : ℂ) * (g w / f w) ^ 2 +
      z / (C : ℂ) * (2 * (g w / f w) * (wronskian f g w / f w ^ 2 * (4 * z ^ 3))) =
      g w / ((C : ℂ) * f w ^ 3) := by
    calc
      _ = g w / ((C : ℂ) * f w ^ 3) * (f w * g w + 8 * w * wronskian f g w) := by
        field_simp [hCc, hf] <;> ring
      _ = _ := by rw [hW, mul_one]
  rw [hEq] at hProd
  apply hProd.congr_of_eventuallyEq
  have hNear : ∀ᶠ u : ℂ in 𝓝 z, (u ^ 4).re < 1 :=
    ((isOpen_lt (continuous_re.comp (continuous_id.pow 4)) continuous_const).mem_nhds hz)
  filter_upwards [hNear] with u hu
  exact squareInverse_eq_rows C hu

/-- The marked branch germ determines the square of its derivative by a
formula regular in the original coordinate. -/
theorem inverseBranch_derivative_sq {C : ℝ} (hC : C ≠ 0) {zOfDisk : ℂ → ℂ} {ζ : ℂ}
    (hz : DifferentiableAt ℂ zOfDisk ζ) (hw : ((zOfDisk ζ) ^ 4).re < 1)
    (he : squareInverse C ∘ zOfDisk =ᶠ[𝓝 ζ] (fun u : ℂ => u ^ 2)) :
    deriv zOfDisk ζ ^ 2 =
      4 * (C : ℂ) * zOfDisk ζ * lowerRow ((zOfDisk ζ) ^ 4) ^ 4 := by
  let z := zOfDisk ζ
  let f := lowerRow (z ^ 4)
  let g := upperRow (z ^ 4)
  have hf : f ≠ 0 := lower_ne hw
  have hg : g ≠ 0 := upper_ne hw
  have hCc : (C : ℂ) ≠ 0 := ofReal_ne_zero.mpr hC
  have hSquare := squareInverse_hasDerivAt hC hw
  have hDenom : g / ((C : ℂ) * f ^ 3) ≠ 0 :=
    div_ne_zero hg (mul_ne_zero hCc (pow_ne_zero _ hf))
  have hComp : HasDerivAt (fun u : ℂ => u ^ 2)
      (g / ((C : ℂ) * f ^ 3) * deriv zOfDisk ζ) ζ :=
    (hSquare.comp ζ hz.hasDerivAt).congr_of_eventuallyEq he.symm
  have hPow : HasDerivAt (fun u : ℂ => u ^ 2) (2 * ζ) ζ := by
    convert (hasDerivAt_id ζ).pow 2 using 1 <;> first | rfl | norm_num
  have hD : deriv zOfDisk ζ = 2 * ζ / (g / ((C : ℂ) * f ^ 3)) := by
    apply (eq_div_iff hDenom).mpr
    rw [mul_comm]
    exact hComp.unique hPow
  have hζSq : ζ ^ 2 = z / (C : ℂ) * (g / f) ^ 2 :=
    he.self_of_nhds.symm.trans (squareInverse_eq_rows C hw)
  change deriv zOfDisk ζ ^ 2 = 4 * (C : ℂ) * z * f ^ 4
  rw [hD]
  calc
    _ = 4 * ((C : ℂ) * f ^ 3 / g) ^ 2 * ζ ^ 2 := by
      field_simp [hCc, hf, hg] <;> ring
    _ = _ := by
      rw [hζSq]
      field_simp [hCc, hf, hg] <;> ring

/-- The germ forces the marked centre to lie at the ramification point.
The graph coordinate has zero first derivative there. -/
theorem inverseBranch_center {C : ℝ} (hC : C ≠ 0) {zOfDisk : ℂ → ℂ}
    (hz : DifferentiableAt ℂ zOfDisk 0) (hw : ((zOfDisk 0) ^ 4).re < 1)
    (he : squareInverse C ∘ zOfDisk =ᶠ[𝓝 (0 : ℂ)] (fun u : ℂ => u ^ 2)) :
    zOfDisk 0 = 0 ∧ deriv zOfDisk 0 = 0 := by
  have hAt : squareInverse C (zOfDisk 0) = 0 := by
    simpa only [Function.comp_apply, zero_pow (by decide : (2 : ℕ) ≠ 0)] using he.self_of_nhds
  rw [squareInverse_eq_rows C hw] at hAt
  have hRatio := div_ne_zero (upper_ne hw) (lower_ne hw)
  have hZ : zOfDisk 0 = 0 := by
    have hDiv := (mul_eq_zero.mp hAt).resolve_right (pow_ne_zero _ hRatio)
    exact (div_eq_zero_iff.mp hDiv).resolve_right (ofReal_ne_zero.mpr hC)
  have hD := inverseBranch_derivative_sq hC hz hw he
  simp only [hZ, mul_zero, zero_mul] at hD
  rw [pow_two] at hD
  exact ⟨hZ, (mul_eq_zero.mp hD).elim id id⟩

end Bolza.KYBall.KYFrobeniusInverseDerivative

#print axioms Bolza.KYBall.KYFrobeniusInverseDerivative.squareInverse_hasDerivAt
#print axioms Bolza.KYBall.KYFrobeniusInverseDerivative.inverseBranch_derivative_sq
#print axioms Bolza.KYBall.KYFrobeniusInverseDerivative.inverseBranch_center
