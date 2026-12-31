/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperbolicPolygons.Lines

@[expose] public section
noncomputable section

namespace Bolza.HyperbolicPolygons.SeamNormals
open Coordinates Lines Real

/-- The three moving seam lines of Buser's construction in §1.7, expressed
in the coordinates of §2.1. Their pairwise perpendicular lengths are
prescribed by the three outgoing normal pairings. -/
theorem exists_seamNormals (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∃ X Y Z : GeodesicLine,
      form Z.outward X.outward = -cosh a ∧
      form X.outward Y.outward = -cosh b ∧
      form Y.outward Z.outward = -cosh c ∧
      X.outward.2.2 = 0 ∧ 0 < Y.outward.2.2 ∧ 0 < Z.outward.2.2 := by
  let S := sinh b
  let B := cosh b
  let A := cosh a
  let C := cosh c
  let T := (C + A * B) / S
  have hS : 0 < S := sinh_pos_iff.mpr hb
  have hA : 0 < A := cosh_pos a
  have hC : 0 < C := cosh_pos c
  have hSB : S < B := sinh_lt_cosh b
  have hAT : A < T := by
    apply (lt_div_iff₀ hS).mpr
    nlinarith only [hC, mul_pos hA (sub_pos.mpr hSB)]
  have hTT : 0 < T := hA.trans hAT
  have hR : 0 ≤ T ^ 2 + 1 - A ^ 2 := by
    nlinarith only [mul_pos (sub_pos.mpr hAT) (add_pos hTT hA)]
  let X : GeodesicLine := ⟨(1, 0, 0), by norm_num [form]⟩
  let Y : GeodesicLine := ⟨(-B, 0, S), by
    change (-B) * (-B) + 0 * 0 - S * S = 1
    nlinarith only [cosh_sq_sub_sinh_sq b]⟩
  let Z : GeodesicLine := ⟨(-A, sqrt (T ^ 2 + 1 - A ^ 2), T), by
    change (-A) * (-A) + sqrt (T ^ 2 + 1 - A ^ 2) * sqrt (T ^ 2 + 1 - A ^ 2) -
      T * T = 1
    nlinarith only [sq_sqrt hR]⟩
  refine ⟨X, Y, Z, ?_, ?_, ?_, rfl, hS, hTT⟩
  · change (-A) * 1 + sqrt (T ^ 2 + 1 - A ^ 2) * 0 - T * 0 = -A
    ring
  · change 1 * (-B) + 0 * 0 - 0 * S = -B
    ring
  · change (-B) * (-A) + 0 * sqrt (T ^ 2 + 1 - A ^ 2) - S * T = -C
    have hST : S * T = C + A * B := by
      dsimp only [T]
      rw [mul_comm S, div_mul_cancel₀ _ (ne_of_gt hS)]
    nlinarith only [hST]

end Bolza.HyperbolicPolygons.SeamNormals
