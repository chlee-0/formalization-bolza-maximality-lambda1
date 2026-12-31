/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.ActualLiftedSeamChambers

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.SeamComplementCover

open Set Topology Model Theta
open MetricPants.ActualCollars MetricPants.LiftedSides MetricPants.CutPieceCover MetricPants.CutArcLift
open MetricPants.SeamLiftData MetricPants.SeamLiftTranslate MetricPants.ProjectedSeamDisjoint
open MetricPants.ActualLiftedSeamChambers MetricPants.DeckSeamLocalFiniteness
open scoped UpperHalfPlane

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {A : Collars D} {b : Bool} {z : ℍ}

abbrev BaseCut (D : PantsDecomposition X l) (b : Bool) (z : ℍ) :=
  CutPiece X.val (piece X.val (D.side b) z)

def seamComplement (S : Fin 3 → SeamLift A b z) : Set (BaseCut D b z) :=
  cutInterior X.val (piece X.val (D.side b) z) \ ⋃ i, range (projectedSegment (S i))

/-- The complement pulls back to the complement of all the deck translates,
including in a piece incident to both signs of the same ambient cuff. -/
theorem cutProject_mem_seamComplement_iff (S : Fin 3 → SeamLift A b z)
    (u : closure (piece X.val (D.side b) z)) :
    cutProject X.val _ u ∈ seamComplement S ↔ u.val ∈ liftedCutDomain S := by
  rw [seamComplement, liftedCutDomain, mem_diff, mem_diff, projects_into_interior_iff]
  refine and_congr_right fun _ => not_congr ?_
  constructor
  · intro h
    obtain ⟨i, t, ht⟩ := mem_iUnion.mp h
    obtain ⟨k, hk⟩ := (cutProject_eq_iff X.val _ ((S i).segment t) u).mp ht
    exact mem_iUnion.mpr ⟨(i, k), seamPath (S i) t, mem_range_self t, hk⟩
  · intro h
    obtain ⟨⟨i, k⟩, _, ⟨t, rfl⟩, hk⟩ := mem_iUnion.mp h
    refine mem_iUnion.mpr ⟨i, t, ?_⟩
    exact (cutProject_eq_iff X.val _ ((S i).segment t) u).mpr ⟨k, hk⟩

theorem seamComplement_open (S : Fin 3 → SeamLift A b z) : IsOpen (seamComplement S) := by
  have he : (cutProject X.val (piece X.val (D.side b) z)) ⁻¹' seamComplement S =
      Subtype.val ⁻¹' liftedCutDomain S :=
    Set.ext (cutProject_mem_seamComplement_iff S)
  apply (cutProject_quotient X.val _).isCoinducing.isOpen_preimage.mp
  rw [he]
  exact (liftedCutDomain_open S).preimage continuous_subtypeVal

theorem translate_mem_liftedCutDomain (S : Fin 3 → SeamLift A b z)
    (k : PieceStabilizer D b z) {w : ℍ} (hw : w ∈ liftedCutDomain S) :
    (k.val : ℍ ≃ᵢ ℍ) w ∈ liftedCutDomain S := by
  have hC : w ∈ piece X.val (D.side b) z := hw.1
  let u : closure (piece X.val (D.side b) z) := ⟨w, subset_closure hC⟩
  apply (cutProject_mem_seamComplement_iff S (moveClosed X.val _ k u)).mp
  rw [cutProject_moveClosed]
  exact (cutProject_mem_seamComplement_iff S u).mpr hw

end Bolza.PaperSkeleton.MetricPants.SeamComplementCover
