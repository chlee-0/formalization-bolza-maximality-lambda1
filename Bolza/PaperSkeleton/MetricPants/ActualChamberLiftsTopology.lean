/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.ChamberClosureLift
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.LocallyConvex.WithSeminorms

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.ActualChamberLiftsTopology

open Set Metric Topology Model Theta
open MetricPants.ActualCollars MetricPants.LiftedSides MetricPants.CutPieceCover
open MetricPants.SeamLiftData MetricPants.ActualLiftedSeamChambers MetricPants.SeamChamberOrbits
open scoped UpperHalfPlane

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {A : Collars D} {b : Bool} {z : ℍ}

/-- Transport the three premises of the covering-space lift along a
homeomorphism to the closed disk, then apply the covering-space lifting theorem. -/
theorem lift_of_closedDisk (S : Fin 3 → SeamLift A b z)
    (u : closure (piece X.val (D.side b) z)) (hu : u.val ∈ liftedCutDomain S)
    (h : closure (projects D b z (chamber S u.val)) ≃ₜ closedBall (0 : ℂ) 1) :
    IsCompact (closure (projects D b z (chamber S u.val))) ∧
      SimplyConnectedSpace (closure (projects D b z (chamber S u.val))) ∧
      LocallyPathConnectedSpace (closure (projects D b z (chamber S u.val))) ∧
      InjOn (cutProject X.val (piece X.val (D.side b) z))
        (Subtype.val ⁻¹' closure (chamber S u.val)) := by
  have hc : Convex ℝ (closedBall (0 : ℂ) 1) := convex_closedBall _ _
  letI diskContractible : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    hc.contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  letI diskLocallyPathConnected : LocallyPathConnectedSpace (closedBall (0 : ℂ) 1) :=
    hc.locallyPathConnectedSpace
  letI projectedSimplyConnected : SimplyConnectedSpace (closure (projects D b z (chamber S u.val))) :=
    h.toHomotopyEquiv.simplyConnectedSpace
  letI projectedLocallyPathConnected :
      LocallyPathConnectedSpace (closure (projects D b z (chamber S u.val))) :=
    h.symm.locallyPathConnectedSpace
  have hk : IsCompact (closure (projects D b z (chamber S u.val))) := by
    have hr : range (fun w : closedBall (0 : ℂ) 1 => (h.symm w).val) =
        closure (projects D b z (chamber S u.val)) := by
      rw [show (fun w : closedBall (0 : ℂ) 1 => (h.symm w).val) = Subtype.val ∘ h.symm from rfl,
        range_comp, h.symm.surjective.range_eq, image_univ, Subtype.range_coe]
    letI diskCompact : CompactSpace (closedBall (0 : ℂ) 1) :=
      isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    rw [← hr]
    exact isCompact_range (continuous_subtypeVal.comp h.symm.continuous)
  exact ⟨hk, projectedSimplyConnected, projectedLocallyPathConnected,
    ChamberClosureLift.cutProject_injOn_chamberClosure S u hu hk⟩

end Bolza.PaperSkeleton.MetricPants.ActualChamberLiftsTopology
