/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.ThetaFamily.Dumbbell.DistortionDouble
import Bolza.ThetaFamily.Symmetry.PantsCongruence
import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientSphereCuffFold

/-! Reflection compatibility of a length map doubled along the labelled seams. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.LengthMapReflection

open Set HyperbolicPolygons.Hexagon HyperbolicPants.Gluing
open ThetaFamily.CuffCircle
open ThetaFamily.Dumbbell.DistortionDouble
open ThetaFamily.Symmetry.PantsCongruence (seamReflection seamReflection_incl)
open PaperSkeleton.BersDraft.HyperellipticQuotientSphereCuffFold (zero_fold_on_cuffParam)

variable {H J : RightAngledHexagon}

/-- A seam-preserving comparison applied on both sheets intertwines the
geometric seam reflections on the doubled pants. -/
theorem double_commutes (E : Piece H ≃ₜ Piece J)
    (hSeam : ∀ p, E p ∈ seamSet J ↔ p ∈ seamSet H) (x : Pants H) :
    doubleHomeomorph E hSeam (seamReflection H x) =
      seamReflection J (doubleHomeomorph E hSeam x) := by
  have hLeft (K : RightAngledHexagon) (p : Piece K) :
      seamReflection K (left K p) = right K p := seamReflection_incl K false p
  have hRight (K : RightAngledHexagon) (p : Piece K) :
      seamReflection K (right K p) = left K p := seamReflection_incl K true p
  have hCover : x ∈ range (left H) ∪ range (right H) := by
    rw [range_left_union_right]
    exact mem_univ _
  rcases hCover with ⟨p, rfl⟩ | ⟨p, rfl⟩
  · simp only [hLeft, doubleHomeomorph_left, doubleHomeomorph_right]
  · simp only [hRight, doubleHomeomorph_left, doubleHomeomorph_right]

/-- In the cuff arclength based at a seam foot, the geometric reflection
is angular negation modulo the full cuff length. -/
theorem cuff_neg (H : RightAngledHexagon) (i : Fin 3) (s : AddCircle (period H i)) :
    seamReflection H (cuffParam H i s) = cuffParam H i (-s) := by
  rw [← zero_fold_on_cuffParam]
  congr 1
  change ((0 : ℝ) : AddCircle (period H i)) - s = -s
  rw [AddCircle.coe_zero, zero_sub]

end Bolza.PaperSkeleton.IntegratedChart.LengthMapReflection

#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthMapReflection.double_commutes
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthMapReflection.cuff_neg
