/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Batteries.Tactic.OpenPrivate
import Bolza.KYBall.KYNativeZMassComplex
import Bolza.KYBall.KYNativeZEllipseConjugation

/-! The complex mass integrand has the same magnitude on reflected arcs. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZMassComplexReflection

open Complex
open scoped ComplexConjugate
open KYNativeZEllipseDisk (radicand branchC diskC)
open KYNativeZMassComplexTrial (squareTrial squareTrial_swap squareTrial_conj)
open KYNativeZMassComplex (massC turnPartner translate_conj turn_partner)
open KYNativeZEllipseConjugation (disk_partner density_conj)
open private translate turn from Bolza.KYBall.KYNativeZMassSum

theorem mass_conj (c : ℝ) {q t : ℂ}
    (hRad : 0 < (radicand q t).re)
    (hPlus : 0 < (1 + I * t).re) (hMinus : 0 < (1 - I * t).re)
    (hW : (branchC q t ^ 4).re < 1) (hWs : (branchC q (-t) ^ 4).re < 1) :
    massC c (conj q) (conj t) = conj (massC c q t) := by
  have hRad' : 0 < (radicand q (-t)).re := by simpa only [radicand, neg_sq] using hRad
  have hMinus' : 0 < (1 + I * -t).re := by simpa only [mul_neg, ← sub_eq_add_neg] using hMinus
  have hDisk : diskC c (conj q) (conj t) = conj (diskC c q (-t)) := by
    simpa only [map_neg, neg_neg] using disk_partner c hRad' hMinus' hWs
  have hTurn (z : ℂ) : turn (conj z) = conj (turnPartner z) := by
    have h := congrArg conj (turn_partner (conj z))
    simpa only [conj_conj] using h.symm
  dsimp only [massC]
  rw [hDisk, disk_partner c hRad hPlus hW, density_conj c hRad hPlus hMinus hW hWs,
    hTurn, turn_partner]
  rw [translate_conj, translate_conj, translate_conj, translate_conj,
    squareTrial_conj, squareTrial_conj, squareTrial_conj]
  rw [squareTrial_swap (translate (diskC c q (-t))) (translate (diskC c q t)),
    squareTrial_swap (translate (turnPartner (diskC c q (-t)))) (translate (turn (diskC c q t))),
    squareTrial_swap (diskC c q (-t)) (diskC c q t)]
  simp only [map_mul, map_add, map_div₀, map_ofNat]

end Bolza.KYBall.KYNativeZMassComplexReflection

#print axioms Bolza.KYBall.KYNativeZMassComplexReflection.mass_conj
