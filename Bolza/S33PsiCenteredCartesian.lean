/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.S33PsiCenteredFrontierBox
public import Bolza.S33PsiCenteredFrontierMeanValue
import Mathlib.Tactic.Abel

/-! Cartesian first-order enclosures from a midpoint and partial derivative boxes. -/

@[expose] public section
set_option autoImplicit false

namespace Bolza.S33PsiCenteredCartesian

open S33PsiCenteredFrontierBox (centerPoint centerPoint_mem contains_offset offsetBox)
open S33PsiCenteredFrontierMeanValue (contains_segmentIncrement)
open S33PsiRoundedComplex (ComplexBox)

def centeredBox (S T C DS DT : ComplexBox) : ComplexBox :=
  C.add ((DS.mul (offsetBox S)).add (DT.mul (offsetBox T)))

/-- Uniform Cartesian partial derivative boxes enclose the change from the midpoint. -/
theorem contains_centeredBox {S T C DS DT : ComplexBox} {s t : ℂ}
    (F : ℂ → ℂ → ℂ) (hs : S.Contains s) (ht : T.Contains t)
    (hC : C.Contains (F (centerPoint S) (centerPoint T)))
    (ds dt : ℂ → ℂ → ℂ)
    (hds : ∀ x y, S.Contains x → T.Contains y →
      HasDerivAt (fun z => F z y) (ds x y) x ∧ DS.Contains (ds x y))
    (hdt : ∀ x y, S.Contains x → T.Contains y →
      HasDerivAt (fun z => F x z) (dt x y) y ∧ DT.Contains (dt x y)) :
    (centeredBox S T C DS DT).Contains (F s t) := by
  let sc := centerPoint S
  let tc := centerPoint T
  have hsc : S.Contains sc := centerPoint_mem hs
  have htc : T.Contains tc := centerPoint_mem ht
  have hS : (DS.mul (offsetBox S)).Contains (F s tc - F sc tc) :=
    contains_segmentIncrement (f := fun x => F x tc) (df := fun x => ds x tc)
      hsc hs (contains_offset hs) (fun x hx => (hds x tc hx htc).1)
      (fun x hx => (hds x tc hx htc).2)
  have hT : (DT.mul (offsetBox T)).Contains (F s t - F s tc) :=
    contains_segmentIncrement (f := F s) (df := dt s)
      htc ht (contains_offset ht) (fun y hy => (hdt s y hs hy).1)
      (fun y hy => (hdt s y hs hy).2)
  have h := ComplexBox.contains_add hC (ComplexBox.contains_add hS hT)
  change (centeredBox S T C DS DT).Contains (F s t)
  rw [show F s t = F sc tc + ((F s tc - F sc tc) + (F s t - F s tc)) by abel]
  exact h

theorem norm_le_of_box_cap {B : ComplexBox} {z : ℂ} (h : B.Contains z)
    (r : ℚ) (hR : 0 ≤ r) (hCap : B.normSq.hi ≤ r ^ 2) : ‖z‖ ≤ (r : ℝ) := by
  have hUpper := (ComplexBox.contains_normSq h).2
  rw [Complex.normSq_eq_norm_sq] at hUpper
  have hr : (0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hR
  have hBound : (B.normSq.hi : ℝ) ≤ (r : ℝ) ^ 2 := by exact_mod_cast hCap
  exact (sq_le_sq₀ (norm_nonneg _) hr).mp (hUpper.trans hBound)

end Bolza.S33PsiCenteredCartesian

#print axioms Bolza.S33PsiCenteredCartesian.contains_centeredBox
#print axioms Bolza.S33PsiCenteredCartesian.norm_le_of_box_cap
