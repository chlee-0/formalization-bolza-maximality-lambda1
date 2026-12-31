/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitLocalCoverChart
import Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitLocalSegment
import Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitQuadraticSegment
import Mathlib.Tactic.NormNum

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitCapCuff

open Set
open BranchMarks (quotientMap)
open SlitLocalCoverChart (parameterDisk parameterChart parameterChart_quotient)
open SlitLocalRadicand (offset offset_pos denominator_ne_zero localX)
open SlitLocalCapChart (disk disk_subset_unit)
open SlitQuadraticCover (point)

/-- The cuff of the actual lifted cap is precisely the unit circle in
the quadratic-cover parameter. -/
theorem parameter_cuff_iff {d : ℝ} (hd : 3 / 4 ≤ d) (h₁ : d < 1) (w : parameterDisk d) :
    quotientMap (parameterChart hd h₁ w).val ∈ Matching.edge 0 ↔ ‖w.val.val‖ = 1 := by
  have h₀ : 0 < d := (by norm_num : (0 : ℝ) < 3 / 4).trans_le hd
  have hw : (point (offset : ℂ) w.val.val).1 ∈ disk d := w.property
  have hq := denominator_ne_zero (disk_subset_unit h₀ h₁ hw)
  have he := congrArg (fun p : SphereMarking.Sphere => p ∈ Matching.edge 0)
    (parameterChart_quotient hd h₁ w)
  have hb := (SlitLocalSegment.slit_iff_real_segment hq).trans
    (SlitQuadraticSegment.norm_one_iff_real_segment offset_pos w.val.property).symm
  exact ⟨fun h => hb.mp (he.mp h), fun h => he.mpr (hb.mpr h)⟩

end Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitCapCuff
