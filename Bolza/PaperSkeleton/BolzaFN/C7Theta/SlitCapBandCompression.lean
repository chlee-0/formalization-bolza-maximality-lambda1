/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitCapRadial
import Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitRadialBand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitCapBandCompression

open Complex Set Metric
open SlitLocalRadicand (offset offset_pos)
open SlitLocalCapFormula (radiusSq radiusSq_bounds)
open SlitCapRadial (capGap capGap_continuous capGap_pos capGap_lt)
open SlitRadialBand (band)

abbrev UnitDirection := sphere (0 : ℂ) 1

def inner (u : UnitDirection) : ℝ := capGap offset (radiusSq (4 / 5)) u.val

def outer (u : UnitDirection) : ℝ := capGap offset (radiusSq (3 / 4)) u.val

private theorem unitNormSq (u : UnitDirection) : normSq u.val = 1 := by
  rw [normSq_eq_norm_sq, mem_sphere_zero_iff_norm.mp u.property, one_pow]

private theorem radiusSq_inner_lt_outer : radiusSq (4 / 5) < radiusSq (3 / 4) := by
  have hI : 0 < 1 + offset + 4 / 5 := by linarith only [offset_pos]
  have hO : 0 < 1 + offset + 3 / 4 := by linarith only [offset_pos]
  unfold radiusSq
  apply (div_lt_div_iff₀ hI hO).mpr
  nlinarith only [offset_pos]

private theorem inner_continuous : Continuous inner :=
  (capGap_continuous offset (radiusSq (4 / 5))).comp continuous_subtypeVal

private theorem outer_continuous : Continuous outer :=
  (capGap_continuous offset (radiusSq (3 / 4))).comp continuous_subtypeVal

private theorem outer_pos (u : UnitDirection) : 0 < outer u :=
  capGap_pos offset_pos (radiusSq_bounds (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num)).1
    (unitNormSq u)

private theorem inner_lt_outer (u : UnitDirection) : inner u < outer u :=
  capGap_lt offset_pos (radiusSq_bounds (by norm_num : (0 : ℝ) < 4 / 5) (by norm_num)).1
    radiusSq_inner_lt_outer (unitNormSq u)

/-- In polar coordinates, push the cuff at zero to the circle at
height `4/5`, while fixing the outer cap circle at height `3/4`. -/
def capBandCompression : band (fun _ => 0) outer ≃ₜ band inner outer :=
  SlitRadialBand.compress inner outer inner_continuous outer_continuous outer_pos inner_lt_outer

theorem capBandCompression_outer (p : band (fun _ => 0) outer) (hp : p.val.2 = outer p.val.1) :
    (capBandCompression p).val = p.val :=
  SlitRadialBand.compress_outer inner outer inner_continuous outer_continuous outer_pos inner_lt_outer p hp

end Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitCapBandCompression
