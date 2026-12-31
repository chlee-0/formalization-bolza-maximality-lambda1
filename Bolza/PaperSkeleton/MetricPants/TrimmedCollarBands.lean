/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.CutCollarTails

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.TrimmedCollarBands

open Set Topology Model Theta
open MetricPants.ActualCollars MetricPants.ActualEnds MetricPants.EndComparison
open MetricPants.CutArcLift MetricPants.CutPieceCover MetricPants.CutSideHomeomorph MetricPants.LiftedSides
open MetricPants.CutCollarLift MetricPants.CutClosedCollar MetricPants.CutCollarTails
open scoped UpperHalfPlane

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {A : Collars D} {b : Bool} {z : ℍ}
variable {hz : X.val.projection z ∈ D.side b} {q : Adjacent A b} {R : ℝ}

def closedBand (T : InwardLift hz q) (hR : R < A.width) (r : ℝ) : Set (Cut A b z) :=
  closedCollar T hR '' {u : Icc (0 : ℝ) R × UnitAddCircle | u.1.val ≤ r}

theorem closedBand_subset_collar (T : InwardLift hz q) (hR : R < A.width) (r : ℝ) :
    closedBand T hR r ⊆ range (closedCollar T hR) := by
  rintro _ ⟨u, _, rfl⟩
  exact mem_range_self u

theorem closedBand_isClosed (T : InwardLift hz q) (hR : R < A.width) (r : ℝ) :
    IsClosed (closedBand T hR r) := by
  letI cutT2 : T2Space (Cut A b z) := cutPiece_t2 X.val (piece X.val (D.side b) z)
  have hc : IsClosed {u : Icc (0 : ℝ) R × UnitAddCircle | u.1.val ≤ r} :=
    isClosed_le (continuous_subtypeVal.comp continuous_fst) continuous_const
  exact (hc.isCompact.image (closedCollar_embedding T hR).continuous).isClosed

theorem tail_into_closedBand (T : InwardLift hz q) (hR : R < A.width)
    (δ : Width) (hδ : δ.val ≤ R)
    (v : cutInterior X.val (piece X.val (D.side b) z))
    (hv : sideHomeomorph X.val hz (D.openSide b) (D.connectedSide b) v ∈ actualTail A b δ q) :
    v.val ∈ closedBand T hR δ.val := by
  obtain ⟨u, _, hu, hu'⟩ := actualTail_into_closedCollar T hR δ hδ v hv
  exact ⟨u, hu.le, hu'⟩

private theorem radius_pos_on_interior (T : InwardLift hz q) (hR : R < A.width)
    (u : Icc (0 : ℝ) R × UnitAddCircle)
    (hu : closedCollar T hR u ∈ cutInterior X.val (piece X.val (D.side b) z)) :
    0 < u.1.val := by
  rcases u.1.property.1.eq_or_lt with hzero | hpos
  · exact False.elim (signedBoundary_outside hz q (closedCollar_boundary T hR u hzero.symm) hu)
  · exact hpos

theorem closedBand_into_wider_tail (T : InwardLift hz q) (hR : R < A.width)
    (δ : Width) (hδ : δ.val ≤ R) {r : ℝ} (hr : r < δ.val)
    (v : cutInterior X.val (piece X.val (D.side b) z))
    (hv : v.val ∈ closedBand T hR r) :
    sideHomeomorph X.val hz (D.openSide b) (D.connectedSide b) v ∈ actualTail A b δ q := by
  obtain ⟨u, hu, he⟩ := hv
  have hle : u.1.val ≤ r := hu
  have hin := he.symm ▸ v.property
  have hpos := radius_pos_on_interior T hR u hin
  have h := positive_closedCollar_into_actualTail T hR δ hδ u hpos (hle.trans_lt hr)
  have he' : (⟨closedCollar T hR u, closedCollar_positive T hR u hpos⟩ :
      cutInterior X.val (piece X.val (D.side b) z)) = v := Subtype.ext he
  exact he' ▸ h

theorem closedBand_outer_coordinate (T : InwardLift hz q) (hR : R < A.width)
    (δ : Width) (hδ : δ.val ≤ R)
    (v : cutInterior X.val (piece X.val (D.side b) z))
    (hv : v.val ∈ closedBand T hR δ.val)
    (hout : sideHomeomorph X.val hz (D.openSide b) (D.connectedSide b) v ∉ actualTail A b δ q) :
    ∃ θ : UnitAddCircle, closedCollar T hR (⟨δ.val, δ.property.le, hδ⟩, θ) = v.val := by
  obtain ⟨u, hu, he⟩ := hv
  have hle : u.1.val ≤ δ.val := hu
  have hpos := radius_pos_on_interior T hR u (he.symm ▸ v.property)
  have he' : (⟨closedCollar T hR u, closedCollar_positive T hR u hpos⟩ :
      cutInterior X.val (piece X.val (D.side b) z)) = v := Subtype.ext he
  have hr : u.1.val = δ.val := by
    by_contra hne
    exact hout (he' ▸ positive_closedCollar_into_actualTail T hR δ hδ u hpos (lt_of_le_of_ne hle hne))
  refine ⟨u.2, ?_⟩
  have harg : ((⟨δ.val, δ.property.le, hδ⟩ : Icc (0 : ℝ) R), u.2) = u :=
    Prod.ext (Subtype.ext hr.symm) rfl
  exact (congrArg (closedCollar T hR) harg).trans he

end Bolza.PaperSkeleton.MetricPants.TrimmedCollarBands
