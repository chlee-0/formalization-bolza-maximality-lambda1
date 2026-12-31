/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.Symmetry.PantsCongruence
import Bolza.ThetaFamily.DoubleAtlasCuffFoot
import Bolza.ThetaFamily.DoubleCuffCoverage

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientSphereCuffFold

open Set
open HyperbolicPolygons.Hexagon HyperbolicPants.Gluing HyperbolicPants.CuffPath
open ThetaFamily.DoubleAtlasBall ThetaFamily.CuffCircle ThetaFamily.DoubleCuffCoverage
open ThetaFamily.DoubleAtlasCuffArclength ThetaFamily.DoubleAtlasCuffFoot
open ThetaFamily.Symmetry.PantsCongruence

variable (H : RightAngledHexagon)

private theorem seamReflection_on_cuffParam (i : Fin 3) (s : AddCircle (period H i)) :
    seamReflection H (cuffParam H i s) = cuffParam H i (-s) := by
  have hs := mem_range_self (f := cuffParam H i) s
  rw [cuffParam_range, cuff_range_pieces] at hs
  rcases hs with ⟨p, hp, he⟩ | ⟨p, hp, he⟩
  · obtain ⟨u, rfl⟩ := half_surj_side H i p hp
    have ha := cuffParam_left_half H i u
    have hb := cuffParam_negative_half H i u
    have h := cuffParam_injective H i (he.symm.trans ha.symm)
    rw [h, ha]
    exact (seamReflection_incl H false (half H i u)).trans (by
      simpa only [Bool.not_false, pieceInclusion, AddCircle.coe_neg] using hb.symm)
  · obtain ⟨u, rfl⟩ := half_surj_side H i p hp
    have ha := cuffParam_left_half H i u
    have hb := cuffParam_negative_half H i u
    have h := cuffParam_injective H i (he.symm.trans hb.symm)
    rw [h, hb]
    exact (seamReflection_incl H true (half H i u)).trans (by
      simpa only [Bool.not_true, pieceInclusion, AddCircle.coe_neg, neg_neg] using ha.symm)

theorem zero_fold_on_cuffParam (i : Fin 3) (s : AddCircle (period H i)) :
    cuffParam H i (ThetaFamily.Fold.fold (period H i) 0 s) =
      seamReflection H (cuffParam H i s) := by
  rw [seamReflection_on_cuffParam H i]
  congr 1
  change ((0 : ℝ) : AddCircle (period H i)) - s = -s
  rw [AddCircle.coe_zero, zero_sub]

end Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientSphereCuffFold
