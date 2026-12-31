/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.S33PsiCenteredFrontierJet
import Bolza.S33PsiRoundedComplex

/-! Read the norm and the paired quartic bounds from a centered frontier box. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZFrontierCaps

open S33PsiCenteredFrontierJet (Jet Valid)
open S33PsiCenteredCartesian (centeredBox contains_centeredBox norm_le_of_box_cap)
open S33PsiRoundedComplex (ComplexBox)

def cap (S T : ComplexBox) (A : Jet) : ℚ :=
  (centeredBox S T A.center A.first A.second).normSq.hi

private theorem contains_centered {S T : ComplexBox} {f : ℂ → ℂ → ℂ} {A : Jet}
    (hA : Valid S T f A) {s t : ℂ} (hs : S.Contains s) (ht : T.Contains t) :
    (centeredBox S T A.center A.first A.second).Contains (f s t) := by
  apply contains_centeredBox f hs ht hA.center
    (fun x y => deriv (fun z => f z y) x) (fun x y => deriv (f x) y)
  · intro x y hx hy
    obtain ⟨_, hd, hBox⟩ := hA.first x y hx hy
    rw [hd.deriv]
    exact ⟨hd, hBox⟩
  · intro x y hx hy
    obtain ⟨_, hd, hBox⟩ := hA.second x y hx hy
    rw [hd.deriv]
    exact ⟨hd, hBox⟩

theorem norm_le {S T : ComplexBox} {f : ℂ → ℂ → ℂ} {A : Jet}
    (hA : Valid S T f A) {s t : ℂ} (hs : S.Contains s) (ht : T.Contains t)
    {r : ℚ} (hr : 0 ≤ r) (hCap : cap S T A ≤ r ^ 2) : ‖f s t‖ ≤ (r : ℝ) :=
  norm_le_of_box_cap (contains_centered hA hs ht) r hr hCap

theorem quartic_le {S T : ComplexBox} {f g : ℂ → ℂ → ℂ} {A B : Jet}
    (hA : Valid S T f A) (hB : Valid S T g B)
    {s t : ℂ} (hs : S.Contains s) (ht : T.Contains t)
    {r : ℚ} (hCap : cap S T A ^ 2 + cap S T B ^ 2 ≤ 2 * r) :
    (‖f s t‖ ^ 4 + ‖g s t‖ ^ 4) / 2 ≤ (r : ℝ) := by
  have hF : ‖f s t‖ ^ 2 ≤ (cap S T A : ℝ) := by
    simpa only [cap, Complex.normSq_eq_norm_sq]
      using (ComplexBox.contains_normSq (contains_centered hA hs ht)).2
  have hG : ‖g s t‖ ^ 2 ≤ (cap S T B : ℝ) := by
    simpa only [cap, Complex.normSq_eq_norm_sq]
      using (ComplexBox.contains_normSq (contains_centered hB hs ht)).2
  have hF4 := pow_le_pow_left₀ (sq_nonneg _) hF 2
  have hG4 := pow_le_pow_left₀ (sq_nonneg _) hG 2
  rw [← pow_mul, show (2 : ℕ) * 2 = 4 by decide] at hF4 hG4
  have hSum : (cap S T A : ℝ) ^ 2 + (cap S T B : ℝ) ^ 2 ≤ 2 * (r : ℝ) := by
    exact_mod_cast hCap
  linarith only [hF4, hG4, hSum]

end Bolza.KYBall.KYNativeZFrontierCaps

#print axioms Bolza.KYBall.KYNativeZFrontierCaps.norm_le
#print axioms Bolza.KYBall.KYNativeZFrontierCaps.quartic_le
