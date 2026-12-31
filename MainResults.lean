/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.NativeEigenvalueBounds
import Bolza.PaperSkeleton.KYGlobal.AllGenusMaximality

noncomputable section
set_option autoImplicit false
namespace Bolza

open Bolza.PaperSkeleton
open Model Reference
/-- The Bolza surface with the metric transported from the marked octagon model. -/
def bolza : Model.Surface := Reference.surface KYGlobal.MarkedWitness.witness

/-- Among closed genus-two hyperbolic surfaces in the quotient model, the
Bolza surface maximizes the first positive Laplace eigenvalue.
Equality holds exactly up to isometry.

`Model.lambda1_isLeast` shows that `lambda1` is the least positive eigenvalue
with a smooth eigenfunction. -/
theorem genusTwoMaximality :
    ∀ Y : GenusTwo, lambda1 Y.val ≤ lambda1 bolza ∧
      (lambda1 Y.val = lambda1 bolza ↔ Isometric Y.val bolza) :=
  KYGlobal.GenusTwoMaximality.maximality

/-- The Bolza surface maximizes the first positive Laplace eigenvalue across
all genera in the quotient model. Equality holds exactly up to isometry.

`Model.exists_isometric_surface` shows that each closed oriented hyperbolic
surface is isometric to a surface in the quotient model. -/
theorem allGenusMaximality (X : Surface) :
    lambda1 X ≤ lambda1 bolza ∧
      (lambda1 X = lambda1 bolza ↔ Isometric X bolza) :=
  KYGlobal.AllGenusMaximality.maximality X

/-- A strict lower bound and an upper bound for the first positive
Laplace eigenvalue of the Bolza surface. -/
theorem bolzaEigenvalueBounds :
    3.83888721 < lambda1 bolza ∧ lambda1 bolza ≤ 3.83888726 := by
  unfold bolza
  rw [Reference.lambda_eq]
  let B := KYGlobal.MarkedWitness.witness
  exact ⟨KYBall.NativeEigenvalueBounds.sharp_lower B.geometry B.cover,
    KYBall.NativeMarkedTrialUpper.first_upper B.geometry B.cover⟩

end Bolza

#print axioms Bolza.genusTwoMaximality
#print axioms Bolza.allGenusMaximality
#print axioms Bolza.bolzaEigenvalueBounds
