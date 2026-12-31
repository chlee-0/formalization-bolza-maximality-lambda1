/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.TrialSlices.Reference
import Bolza.PaperSkeleton.IntegratedChart.TrialSlices.Seam

/-! The three families of rotated trial polynomials before the cuff correction. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.TrialSlices.TrialPolynomials

open LengthMap Polynomial Reference Seam
open Polynomial.Pol (fX fY fC)
open private P Q T rotate seamFactor from Bolza.PaperSkeleton.IntegratedChart.TrialRows

/-- `σ³ - 3σρ²|p|² - 2ρ³(y³ - 3x²y)` -/
def pS (σ ρ : ℝ) : Pol := ((Pol.cst (σ ^ 3)).add (((Pol.X.mul Pol.X).add (Pol.Y.mul Pol.Y)).sc (-3 * σ * ρ ^ 2))).add ((Pol.Y.mul ((Pol.Y.mul Pol.Y).add ((Pol.X.mul Pol.X).sc (-3)))).sc (-2 * ρ ^ 3))
theorem fS : (pS rs ry).Fine seamFactor :=
  (((fC _).add (((fX.mul fX).add (fY.mul fY)).sc _)).add ((fY.mul ((fY.mul fY).add ((fX.mul fX).sc _))).sc _)).cg fun q => by
    rw [seam_eq]; push_cast; linear_combination (q.1 ^ 2 * (rs - 2 * ry * q.2)) * w_ry

def ca : Fin 3 → ℝ := ![1, -1 / 2, -1 / 2]
def sa : Fin 3 → ℝ := ![0, -√3 / 2, √3 / 2]
theorem ca_sa (i : Fin 3) : ca i ^ 2 + sa i ^ 2 = 1 := by
  have s := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  fin_cases i <;> simp [ca, sa] <;> nlinarith
theorem rotate_eq (i : Fin 3) (p : ℝ × ℝ) : rotate i p = rot (ca i) (sa i) p := by
  fin_cases i
  · change p = rot 1 0 p
    simp [rot]
  · rfl
  · rfl
def U9 (k i : Fin 3) : ℝ × ℝ → ℝ := ![P ∘ rotate i, Q ∘ rotate i, fun p => seamFactor p * T (rotate i p)] k
def p9 (k i : Fin 3) : Pol := ![pP.rt (ca i) (sa i), pQ.rt (ca i) (sa i), (pS rs ry).mul (pT.rt (ca i) (sa i))] k
theorem f9 (k i : Fin 3) : (p9 k i).Fine (U9 k i) := by
  fin_cases k
  · exact (fP.rt _ _).cg fun q => by rw [← rotate_eq] <;> rfl
  · exact (fQ.rt _ _).cg fun q => by rw [← rotate_eq] <;> rfl
  · exact (fS.mul (fT.rt _ _)).cg fun q => by rw [← rotate_eq] <;> rfl

def q9 (k i : Fin 3) : Pol := (p9 k i).rt fr.1 fr.2

end Bolza.PaperSkeleton.IntegratedChart.TrialSlices.TrialPolynomials
