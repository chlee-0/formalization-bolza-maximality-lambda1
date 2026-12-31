/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientThetaMarkedSewing
import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientThetaRealizeMetric
import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientThetaExport
import Bolza.PaperSkeleton.BersDraft.HyperellipticThetaPremise

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientMarkedThetaRealization

open Set Model Theta Maximum Minimum Hyperelliptic
open MetricPants.ActualCollars Incidence
open ThetaFamily.DoubleDecomposition.CuffCurve (closedDoubleCuff closedDoubleCuff_range)
open ThetaFamily.OrbitSurface.ClosedDouble (closedDoubleHomeomorph)
open ThetaFamily.Symmetry.ClosedDoubleFamily (closedDoubleFamily)
open HyperellipticQuotientThetaMarkedSewing HyperellipticQuotientThetaRealizeMetric
open HyperellipticQuotientThetaExport HyperellipticQuotientMinimalPants

/-- An actual all-mixed partition is realized by the closed theta double
with its own cuff lengths, and the isometry carries each marked cuff. -/
theorem markedThetaRealization : MarkedThetaRealization := by
  intro X l D A hm
  obtain ⟨S⟩ := exists_markedSewing A hm
  let F := closedDoubleHomeomorph l S.twist
  let e := S.equiv.symm.trans F.symm
  have hi := theta_isometry_of_pieces X.val l S.twist S.equiv S.motion S.piece_map
  let f := @IsometryEquiv.mk X.val.carrier (closedDoubleFamily l S.twist).val.carrier
    (intrinsicPseudoMetric X.val) (intrinsicPseudoMetric (closedDoubleFamily l S.twist).val)
    e.toEquiv hi
  refine ⟨S.twist, f, fun i => ?_⟩
  change (fun x => F.symm (S.equiv.symm x)) '' range (D.curves i).path =
    range (closedDoubleCuff l S.twist i).path
  rw [← S.cuff_image i, closedDoubleCuff_range, ← F.image_symm, image_image]
  exact image_congr fun x _ => congrArg F.symm (S.equiv.symm_apply_apply x)

/-- The theta export used by the G5 consumer holds for every supplied
surface and all-mixed partition. -/
theorem thetaCuffExport : ThetaCuffExport :=
  thetaCuffExport_of_markedThetaRealization markedThetaRealization

/-- The high-value involution construction uses the proved theta cuff export. -/
theorem hyperelliptic_of_high (X : GenusTwo) (hHigh : L ≤ b X) :
    Nonempty (Hyperelliptic X) :=
  HyperellipticThetaPremise.hyperelliptic_of_high_of_cuffExport thetaCuffExport X hHigh

end Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientMarkedThetaRealization
