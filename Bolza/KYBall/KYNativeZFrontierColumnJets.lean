/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Batteries.Tactic.OpenPrivate
import Bolza.KYBall.KYNativeZFrontierAxisSound

/-! The middle column and the two rotations in the checked frontier evaluator. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZFrontierColumnJets

open S33PsiRoundedComplex (ComplexBox point contains_point contains_div)
open S33PsiCenteredFrontierJet (Jet Valid)
open S33PsiCenteredFrontierJetInputs (constant valid_constant)
open S33PsiCenteredFrontierJetAlgebra (add mul valid_add valid_mul)
open S33PsiCenteredFrontierJetPowers (sub valid_sub)
open KYNativeZEllipseInvJet (inv)
open KYNativeZEllipseLinearJet (contains_turnBox contains_turnPartnerBox valid_linear)
open KYNativeZFrontierJetCheck (ColumnLimits)
open KYNativeZFrontierAxisSound (columnOK_sound)
open private columnOK nonzero linear scaleBy square sqrtTwo invSqrtTwo turn turnPartner
  from Bolza.KYBall.KYNativeZFrontierJetCheck
open private valid_scaleBy contains_sqrtTwo valid_one valid_inv_of_nonzero value_ne_zero
  from Bolza.KYBall.KYNativeZFrontierAxisSound

private theorem contains_halfSqrtTwo : invSqrtTwo.Contains (Real.sqrt 2 / 2) := by
  have hTwo : (point 2).Contains (2 : ℝ) := by
    simpa only [Rat.cast_ofNat] using contains_point 2
  have hPos : 0 < (point 2).lo := by decide +kernel
  exact contains_div contains_sqrtTwo hTwo hPos

theorem valid_turn {S T : ComplexBox} {f : ℂ → ℂ → ℂ} {A : Jet} (hA : Valid S T f A) :
    Valid S T (fun s t => ((Real.sqrt 2 / 2 : ℝ) : ℂ) * (1 - Complex.I) * f s t)
      (turn A) := by
  have turnBox_scaled {B : ComplexBox} {z : ℂ} (hz : B.Contains z) :
      ((KYNativeZEllipseLinearJet.turnBox B).scaleBy invSqrtTwo).Contains
        (z * (((Real.sqrt 2 / 2 : ℝ) : ℂ) * (1 - Complex.I))) := by
    rw [mul_comm (((Real.sqrt 2 / 2 : ℝ) : ℂ)) (1 - Complex.I), ← mul_assoc]
    exact ComplexBox.contains_scaleBy (contains_turnBox hz) contains_halfSqrtTwo
  simpa only [turn, KYNativeZEllipseLinearJet.turnBox, linear, KYNativeZEllipseLinearJet.linear,
    mul_comm (_ * (1 - Complex.I)) (f _ _)] using valid_linear (fun hz => turnBox_scaled hz) hA

theorem valid_turnPartner {S T : ComplexBox} {f : ℂ → ℂ → ℂ} {A : Jet} (hA : Valid S T f A) :
    Valid S T (fun s t => ((Real.sqrt 2 / 2 : ℝ) : ℂ) * (1 + Complex.I) * f s t)
      (turnPartner A) := by
  have turnBox_scaled {B : ComplexBox} {z : ℂ} (hz : B.Contains z) :
      ((KYNativeZEllipseLinearJet.turnPartnerBox B).scaleBy invSqrtTwo).Contains
        (z * (((Real.sqrt 2 / 2 : ℝ) : ℂ) * (1 + Complex.I))) := by
    rw [mul_comm (((Real.sqrt 2 / 2 : ℝ) : ℂ)) (1 + Complex.I), ← mul_assoc]
    exact ComplexBox.contains_scaleBy (contains_turnPartnerBox hz) contains_halfSqrtTwo
  simpa only [turnPartner, KYNativeZEllipseLinearJet.turnPartnerBox, linear,
    KYNativeZEllipseLinearJet.linear, mul_comm (_ * (1 + Complex.I)) (f _ _)] using
    valid_linear (fun hz => turnBox_scaled hz) hA

def plusJet (S T : ComplexBox) (A B : Jet) := add S T (mul S T A B) (constant 1)

def minusJet (S T : ComplexBox) (A B : Jet) := sub S T (constant 1) (mul S T A B)

theorem valid_plus {S T : ComplexBox} {f g : ℂ → ℂ → ℂ} {A B : Jet}
    (hf : Valid S T f A) (hg : Valid S T g B) :
    Valid S T (fun s t => 1 + f s t * g s t) (plusJet S T A B) := by
  simpa only [plusJet, add_comm (f _ _ * g _ _) (1 : ℂ)] using
    valid_add (valid_mul hf hg) (valid_one S T)

theorem valid_minus {S T : ComplexBox} {f g : ℂ → ℂ → ℂ} {A B : Jet}
    (hf : Valid S T f A) (hg : Valid S T g B) :
    Valid S T (fun s t => 1 - f s t * g s t) (minusJet S T A B) :=
  valid_sub (valid_one S T) (valid_mul hf hg)

def zBaseJet (S T : ComplexBox) (A B : Jet) : Jet :=
  linear (fun z => z.add z) (inv S T (plusJet S T A B))

def zRadialJet (S T : ComplexBox) (A B : Jet) :=
  sub S T (scaleBy sqrtTwo (mul S T (mul S T A B) (square S T (zBaseJet S T A B)))) (constant (2 / 5))

private theorem valid_zBase {S T : ComplexBox} {f g : ℂ → ℂ → ℂ} {A B : Jet}
    (hf : Valid S T f A) (hg : Valid S T g B) (hNonzero : nonzero (plusJet S T A B) = true) :
    Valid S T (fun s t => 2 / (1 + f s t * g s t)) (zBaseJet S T A B) := by
  have double {C : ComplexBox} {z : ℂ} (hz : C.Contains z) : (C.add C).Contains (z * 2) := by
    simpa only [mul_two] using ComplexBox.contains_add hz hz
  have hFun : (fun s t => (1 + f s t * g s t)⁻¹ * (2 : ℂ)) =
      (fun s t => 2 / (1 + f s t * g s t)) := by
    funext s t
    rw [div_eq_mul_inv, mul_comm]
  rw [← hFun]
  exact valid_linear (fun hz => double hz) (valid_inv_of_nonzero (valid_plus hf hg) hNonzero)

theorem zColumn_sound {S T : ComplexBox} {L : ColumnLimits} {f g : ℂ → ℂ → ℂ} {A B : Jet}
    (hf : Valid S T f A) (hg : Valid S T g B)
    (hNonzero : nonzero (plusJet S T A B) = true)
    (hOK : columnOK S T L (zRadialJet S T A B)
      (mul S T A (zBaseJet S T A B)) (mul S T B (zBaseJet S T A B)) = true)
    (hR : 0 ≤ L.radial) (hF : 0 ≤ L.first) (hP : 0 ≤ L.partner)
    {s t : ℂ} (hs : S.Contains s) (ht : T.Contains t) :
    let x := f s t * g s t
    let r := (1 - x) / (1 + x)
    let k := 2 * f s t / (1 + x)
    let ks := 2 * g s t / (1 + x)
    ‖(Real.sqrt 2 : ℂ) * (1 - r ^ 2) - 2 / 5‖ ≤ (L.radial : ℝ) ∧
      (‖k‖ ^ 4 + ‖ks‖ ^ 4) / 2 ≤ (L.quartic : ℝ) ∧
      ‖k‖ ≤ (L.first : ℝ) ∧ ‖ks‖ ≤ (L.partner : ℝ) := by
  have hBase := valid_zBase hf hg hNonzero
  have hBaseSq : Valid S T (fun s t => (2 / (1 + f s t * g s t)) ^ 2)
      (square S T (zBaseJet S T A B)) := by
    simpa only [square, pow_two] using valid_mul hBase hBase
  have hConst : Valid S T (fun _ _ => (2 / 5 : ℂ)) (constant (2 / 5)) := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using valid_constant S T (2 / 5)
  have hRad := valid_sub (valid_scaleBy contains_sqrtTwo (valid_mul (valid_mul hf hg) hBaseSq)) hConst
  obtain ⟨hr, hq, hk, hks⟩ := columnOK_sound hRad (valid_mul hf hBase) (valid_mul hg hBase)
    hR hF hP hOK hs ht
  let x := f s t * g s t
  have hDen : 1 + x ≠ 0 := value_ne_zero (valid_plus hf hg) hNonzero hs ht
  have hIdent : 1 - ((1 - x) / (1 + x)) ^ 2 = x * (2 / (1 + x)) ^ 2 := by
    field_simp [hDen] <;> ring
  have hK {z : ℂ} : z * (2 / (1 + x)) = 2 * z / (1 + x) := by
    simp only [div_eq_mul_inv]
    ring
  dsimp only
  rw [show 1 - ((1 - f s t * g s t) / (1 + f s t * g s t)) ^ 2 =
    f s t * g s t * (2 / (1 + f s t * g s t)) ^ 2 from hIdent]
  rw [← hK (z := f s t), ← hK (z := g s t)]
  exact ⟨hr, hq, hk, hks⟩

end Bolza.KYBall.KYNativeZFrontierColumnJets

#print axioms Bolza.KYBall.KYNativeZFrontierColumnJets.valid_turn
#print axioms Bolza.KYBall.KYNativeZFrontierColumnJets.valid_turnPartner
#print axioms Bolza.KYBall.KYNativeZFrontierColumnJets.zColumn_sound
