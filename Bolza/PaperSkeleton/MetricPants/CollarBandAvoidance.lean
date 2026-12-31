/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.TrimmedCollarBands
import Mathlib.Topology.Order.Compact

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.CollarBandAvoidance

open Set Topology Model Theta
open MetricPants.ActualCollars MetricPants.EndComparison MetricPants.LiftedSides
open MetricPants.CutPieceCover MetricPants.CutArcLift
open MetricPants.CutCollarLift MetricPants.CutClosedCollar MetricPants.CutCollarTails
open MetricPants.TrimmedCollarBands
open scoped UpperHalfPlane

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {A : Collars D} {b : Bool} {z : ℍ}
variable {hz : X.val.projection z ∈ D.side b} {q : Adjacent A b}

/-- A compact set missing a signed cuff misses a sufficiently narrow
closed band on that cuff. This applies to the compact remainders of
the seams after removing their incident tails. -/
theorem exists_closedBand_disjoint_compact (T : InwardLift hz q) (R : Width) (hR : R.val < A.width)
    (K : Set (Cut A b z)) (hK : IsCompact K) (hd : Disjoint (signedBoundary hz q) K) :
    ∃ r : Width, r.val < R.val ∧ Disjoint (closedBand T hR r.val) K := by
  letI cutHausdorff : T2Space (Cut A b z) := cutPiece_t2 X.val (piece X.val (D.side b) z)
  let V := closedCollar T hR ⁻¹' K
  have hV : IsCompact V := (hK.isClosed.preimage (closedCollar_embedding T hR).continuous).isCompact
  have hpos (u : Icc (0 : ℝ) R.val × UnitAddCircle) (hu : u ∈ V) : 0 < u.1.val := by
    rcases u.1.property.1.eq_or_lt with he | hp
    · exact False.elim (disjoint_left.mp hd (closedCollar_boundary T hR u he.symm) hu)
    · exact hp
  by_cases h : V.Nonempty
  · obtain ⟨u, hu, hmin⟩ := hV.exists_isMinOn h
      (continuous_subtypeVal.comp continuous_fst).continuousOn
    let r : Width := ⟨u.1.val / 2, half_pos (hpos u hu)⟩
    refine ⟨r, (half_lt_self (hpos u hu)).trans_le u.1.property.2, disjoint_left.mpr ?_⟩
    rintro _ ⟨v, hv, rfl⟩ hvK
    have hle : u.1.val ≤ v.1.val := hmin hvK
    exact (not_lt_of_ge (hle.trans hv)) (half_lt_self (hpos u hu))
  · refine ⟨⟨R.val / 2, half_pos R.property⟩, half_lt_self R.property, disjoint_left.mpr ?_⟩
    rintro _ ⟨v, _, rfl⟩ hv
    exact h ⟨v, hv⟩

end Bolza.PaperSkeleton.MetricPants.CollarBandAvoidance
