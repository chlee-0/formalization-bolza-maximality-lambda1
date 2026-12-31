/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KleinResidualIntegerMoments

/-! Group integer bilinear checks by coefficient blocks. -/

namespace Bolza.KYBall.KleinResidualBilinearBlocks

set_option autoImplicit false

open KleinResidualPolynomialTable (Term)
open KleinResidualIntegerMoments (IntPair add sum bilinear)

private theorem add_assoc (p q r : IntPair) : add (add p q) r = add p (add q r) := by
  exact Prod.ext (_root_.add_assoc p.1 q.1 r.1) (_root_.add_assoc p.2 q.2 r.2)

private theorem sum_append (P R : List IntPair) : sum (P ++ R) = add (sum P) (sum R) := by
  induction P with
  | nil => simp [sum, add]
  | cons p P ih =>
    change add p (sum (P ++ R)) = add (add p (sum P)) (sum R)
    rw [ih, add_assoc]

/-- Convert separate outer-block checks into the same exact integer bilinear sum. -/
theorem bilinear_flatten (get : ℕ → ℕ → IntPair) (Ps : List (List Term)) (R : List Term) :
    bilinear get Ps.flatten R = sum (Ps.map fun P => bilinear get P R) := by
  induction Ps with
  | nil => rfl
  | cons P Ps ih =>
    change bilinear get (P ++ Ps.flatten) R =
      add (bilinear get P R) (sum (Ps.map fun S => bilinear get S R))
    rw [← ih]
    simp only [bilinear, List.map_append, sum_append]

end Bolza.KYBall.KleinResidualBilinearBlocks

#print axioms Bolza.KYBall.KleinResidualBilinearBlocks.bilinear_flatten
