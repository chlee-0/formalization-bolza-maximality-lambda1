/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring

/-! The octagon residual trial of KY.
The coefficients are exact rounded integers. The arguments here are the
normalized Klein coordinates along side normals. -/

noncomputable section
set_option autoImplicit false
open scoped BigOperators

namespace Bolza.KYBall.OctagonResidualTrial

/-- Rows ascend in powers of omega. Entries ascend in powers of s - 3/5. -/
def coefficients : Array (Array ℤ) := #[
  #[3917512854, 11202407384, 21352949260, 34276049119,
    50153637316, 69333781237, 92280186346, 119558208129,
    151854804335, 190024440932, 234830626961, 286694609475,
    349866104363, 433356460451, 510969728251, 533995340239,
    692462717469, 1225582946278, 1280943275657, 183610822079,
    608654969434, 3434450985546, 3037339949360, 564817691398,
    4072133993973, 7617900796927, 3657141133364],
  #[9609713, 122018520, 556973914, 1650185277,
    3789331854, 7261078955, 12588642741, 22012559878,
    21678220191, -27532193422, 158146680397, 815847880011,
    -1592153656401, -6051787084149, 13376416930784, 29118653215309,
    -69408158472909, -86417406986070, 213812130807364, 139444593207845,
    -370276578892832, -106859850666799, 257666310027621],
  #[64120977, 474625748, 1962833775, 5864223000,
    15973948389, 45250338456, 10351401166, -170097469855,
    2165805640057, 2980863439391, -29781280318794, 10951722052985,
    233536101560695, -306045011457572, -774223865964305, 1813573873146697,
    359809202708434, -3439774414341438, 2374893190052198],
  #[9697088, -5470858, 1343687602, 6204960016,
    -108420477521, 177566279274, 3826071194219, -14210370728827,
    -45256107075687, 349399474876587, -438103119923335, -1497243944935095,
    5625704995378426, -7111576023851767, 3344286036948685],
  #[-217412737, 6787189569, -96104594564, 665639449309,
    -43102516314, -33159631334483, 241168702583426, -830623478052361,
    1547436413882615, -1490891569006620, 575768695570230],
  #[13281992984, -362004158720, 3583613082878, -17479609651309,
    45095239390925, -58727652339887, 30242569697557],
  #[12256138765, -49159378325, 35994989529]
]

/-- The dihedral invariants in side-normal coordinates. -/
def radiusSq (u v : ℝ) : ℝ := u ^ 2 + v ^ 2

def omega (u v : ℝ) : ℝ := u ^ 2 * v ^ 2 * (u ^ 2 - v ^ 2) ^ 2

def sideFactor (s w : ℝ) : ℝ := (1 - s) * (2 - s) ^ 2 + w

def polynomial (s w : ℝ) : ℝ :=
  sideFactor s w / 4000000000 *
    ∑ j ∈ Finset.range 7, ∑ i ∈ Finset.range (27 - 4 * j),
      (((((coefficients[j]?).getD #[])[i]?).getD 0 : ℤ) : ℝ) *
        (s - 3 / 5) ^ i * w ^ j

/-- The unnormalized trial prior to reflection across the octagon walls. -/
def value (u v : ℝ) : ℝ :=
  let s := radiusSq u v
  (1 - s / Real.sqrt 2) ^ (3 / 4 : ℝ) * polynomial s (omega u v)

theorem sideFactor_eq (u v : ℝ) :
    sideFactor (radiusSq u v) (omega u v) =
      (1 - u ^ 2) * (1 - v ^ 2) * (2 - (u + v) ^ 2) * (2 - (u - v) ^ 2) := by
  unfold sideFactor radiusSq omega
  ring

/-- All eight Dirichlet sides are zeros of the literal polynomial trial. -/
theorem value_eq_zero_on_side (u v : ℝ)
    (h : u ^ 2 = 1 ∨ v ^ 2 = 1 ∨ (u + v) ^ 2 = 2 ∨ (u - v) ^ 2 = 2) :
    value u v = 0 := by
  have hb : sideFactor (radiusSq u v) (omega u v) = 0 := by
    rw [sideFactor_eq]
    rcases h with h | h | h | h <;> simp [h]
  simp [value, polynomial, hb]

/-- The even reflections and the exchange of the normal coordinates preserve the value. -/
theorem value_reflections (u v : ℝ) :
    value (-u) v = value u v ∧ value u (-v) = value u v ∧ value v u = value u v := by
  have hs : radiusSq v u = radiusSq u v := by
    unfold radiusSq
    ring
  have hw : omega v u = omega u v := by
    unfold omega
    ring
  exact ⟨by simp [value, radiusSq, omega], by simp [value, radiusSq, omega],
    by simp only [value, hs, hw]⟩

/-- The octagon rotation preserves the same trial. This compares adjacent
choices of a side normal without changing the coefficient table. -/
theorem value_eighthTurn (u v : ℝ) :
    value ((u + v) / Real.sqrt 2) ((v - u) / Real.sqrt 2) = value u v := by
  have hs : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr₁ : ((u + v) / Real.sqrt 2) ^ 2 = (u + v) ^ 2 / 2 := by rw [div_pow, hs]
  have hr₂ : ((v - u) / Real.sqrt 2) ^ 2 = (v - u) ^ 2 / 2 := by rw [div_pow, hs]
  have hr : radiusSq ((u + v) / Real.sqrt 2) ((v - u) / Real.sqrt 2) =
      radiusSq u v := by
    unfold radiusSq
    rw [hr₁, hr₂]
    ring
  have hw : omega ((u + v) / Real.sqrt 2) ((v - u) / Real.sqrt 2) = omega u v := by
    unfold omega
    rw [hr₁, hr₂]
    ring
  simp only [value, hr, hw]

end Bolza.KYBall.OctagonResidualTrial

#print axioms Bolza.KYBall.OctagonResidualTrial.sideFactor_eq
#print axioms Bolza.KYBall.OctagonResidualTrial.value_eq_zero_on_side
#print axioms Bolza.KYBall.OctagonResidualTrial.value_reflections
#print axioms Bolza.KYBall.OctagonResidualTrial.value_eighthTurn
