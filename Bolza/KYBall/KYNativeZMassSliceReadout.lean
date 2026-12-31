/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZMassComplex

/-! Turn the column caps into the bound for the mass integrand.
The cap on the polynomial is obtained separately from its recentered coefficients. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZMassSliceReadout

open KYNativeZMassComplexTrial (radial angle polynomialC squareTrial)
open KYNativeZMassComplex (massC turnPartner)
open KYNativeZEllipseDisk (diskC)
open KYNativeZEllipseDensity (densityC)
open private translate turn from Bolza.KYBall.KYNativeZMassSum

theorem squareTrial_le {z w : ℂ} {D R P F : ℝ}
    (hR : 0 ≤ R) (hRP : R * P ≤ F)
    (hRadial : ‖radial z w‖ ^ 2 ≤ D) (hPower : D ^ 3 ≤ R ^ 4)
    (hPolynomial : ‖polynomialC ((Real.sqrt 2 : ℂ) * (1 - radial z w ^ 2))
        (angle z w ^ 2 / 4)‖ ≤ P) :
    ‖squareTrial z w‖ ≤ F ^ 2 := by
  have hP : 0 ≤ P := (norm_nonneg _).trans hPolynomial
  have hCubed := pow_le_pow_left₀ (sq_nonneg ‖radial z w‖) hRadial 3
  have hPow : (‖radial z w‖ ^ 3) ^ 2 ≤ (R ^ 2) ^ 2 := by
    rw [← pow_mul, ← pow_mul]
    rw [← pow_mul] at hCubed
    norm_num at hCubed ⊢
    exact hCubed.trans hPower
  have hRad := (sq_le_sq₀ (by positivity : 0 ≤ ‖radial z w‖ ^ 3) (sq_nonneg R)).mp hPow
  have h := mul_le_mul hRad (pow_le_pow_left₀ (norm_nonneg _) hPolynomial 2)
    (by positivity) (sq_nonneg R)
  have hF := pow_le_pow_left₀ (mul_nonneg hR hP) hRP 2
  rw [squareTrial, norm_mul, norm_pow, norm_pow]
  exact h.trans ((by rw [mul_pow] : R ^ 2 * P ^ 2 = (R * P) ^ 2).le.trans hF)

private theorem norm_three_le {X Y Z : ℂ} {F G : ℝ}
    (hX : ‖X‖ ≤ F ^ 2) (hY : ‖Y‖ ≤ F ^ 2) (hZ : ‖Z‖ ≤ G ^ 2) :
    ‖X + Y + Z‖ ≤ 2 * F ^ 2 + G ^ 2 := by
  have hXY := (norm_add_le X Y).trans (add_le_add hX hY)
  exact (norm_add_le (X + Y) Z).trans (by linarith only [hXY, hZ])

set_option maxHeartbeats 800000 in
-- The three terms are identified with the literal complex trial columns.
theorem mass_le {c : ℝ} {q t : ℂ} {J F G : ℝ}
    (hDensity : ‖densityC c q t‖ ≤ J)
    (hX : ‖squareTrial (translate (diskC c q t)) (translate (diskC c q (-t)))‖ ≤ F ^ 2)
    (hY : ‖squareTrial (translate (turn (diskC c q t)))
      (translate (turnPartner (diskC c q (-t))))‖ ≤ F ^ 2)
    (hZ : ‖squareTrial (diskC c q t) (diskC c q (-t))‖ ≤ G ^ 2) :
    ‖massC c q t‖ ≤ J * (2 * F ^ 2 + G ^ 2) / 3 := by
  let X := squareTrial (translate (diskC c q t)) (translate (diskC c q (-t)))
  let Y := squareTrial (translate (turn (diskC c q t))) (translate (turnPartner (diskC c q (-t))))
  let Z := squareTrial (diskC c q t) (diskC c q (-t))
  have hSum : ‖X + Y + Z‖ ≤ 2 * F ^ 2 + G ^ 2 := norm_three_le hX hY hZ
  change ‖densityC c q t * (X + Y + Z) / 3‖ ≤ _
  rw [norm_div, norm_mul, Complex.norm_ofNat]
  exact div_le_div_of_nonneg_right
    (mul_le_mul hDensity hSum (norm_nonneg _) ((norm_nonneg _).trans hDensity)) (by norm_num)

end Bolza.KYBall.KYNativeZMassSliceReadout

#print axioms Bolza.KYBall.KYNativeZMassSliceReadout.squareTrial_le
#print axioms Bolza.KYBall.KYNativeZMassSliceReadout.mass_le
