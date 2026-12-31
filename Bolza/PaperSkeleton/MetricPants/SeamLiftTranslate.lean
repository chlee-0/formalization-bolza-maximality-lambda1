/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.SeamLiftData

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.SeamLiftTranslate

open Set Topology Model Theta HyperbolicPolygons.Lines
open MetricPants.ActualCollars MetricPants.BoundaryOrbits MetricPants.LiftedSides
open MetricPants.CutPieceCover MetricPants.SeamLiftData MetricPants.LorentzLineMotion
open scoped UpperHalfPlane

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {A : Collars D} {b : Bool} {z : ℍ}

def moveClosed (X : Surface) (C : Set ℍ) (k : stabilizer X C) :
    C(closure C, closure C) :=
  ⟨fun p => ⟨(k.val : ℍ ≃ᵢ ℍ) p.val, by
    have hp := mem_image_of_mem (k.val : ℍ ≃ᵢ ℍ) p.property
    rw [closure_translate X C k] at hp
    exact hp⟩, ((k.val : ℍ ≃ᵢ ℍ).continuous.comp continuous_subtypeVal).subtype_mk _⟩

theorem cutProject_moveClosed (X : Surface) (C : Set ℍ) (k : stabilizer X C) (p : closure C) :
    cutProject X C (moveClosed X C k p) = cutProject X C p :=
  ((cutProject_eq_iff X C p (moveClosed X C k p)).mpr ⟨k, rfl⟩).symm

theorem move_mem_piece (k : stabilizer X.val (piece X.val (D.side b) z)) {w : ℍ}
    (hw : w ∈ piece X.val (D.side b) z) : (k.val : ℍ ≃ᵢ ℍ) w ∈ piece X.val (D.side b) z := by
  have hp := mem_image_of_mem (k.val : ℍ ≃ᵢ ℍ) hw
  rwa [(mem_stabilizer k.val _).mp k.property] at hp

theorem moved_line_mem (e : ℍ ≃ᵢ ℍ) {L : GeodesicLine} {p : ℍ} (hp : p ∈ L.carrier) :
    e p ∈ (transportLine e L).carrier := by
  rw [transportLine_carrier]
  exact mem_image_of_mem e hp

def translate (S : SeamLift A b z) (k : stabilizer X.val (piece X.val (D.side b) z)) :
    SeamLift A b z where
  startAxis := translateAxis S.startAxis k
  endAxis := translateAxis S.endAxis k
  startLine := transportLine (k.val : ℍ ≃ᵢ ℍ) S.startLine
  endLine := transportLine (k.val : ℍ ≃ᵢ ℍ) S.endLine
  line := transportLine (k.val : ℍ ≃ᵢ ℍ) S.line
  start_carrier := by rw [transportLine_carrier, S.start_carrier] <;> rfl
  end_carrier := by rw [transportLine_carrier, S.end_carrier] <;> rfl
  start_perp := (transportLine_perpendicular _ _ _).mpr S.start_perp
  end_perp := (transportLine_perpendicular _ _ _).mpr S.end_perp
  reference := (moveClosed X.val _ k).comp S.reference
  segment := (moveClosed X.val _ k).comp S.segment
  reference_start := mem_image_of_mem (k.val : ℍ ≃ᵢ ℍ) S.reference_start
  reference_end := mem_image_of_mem (k.val : ℍ ≃ᵢ ℍ) S.reference_end
  segment_start := mem_image_of_mem (k.val : ℍ ≃ᵢ ℍ) S.segment_start
  segment_end := mem_image_of_mem (k.val : ℍ ≃ᵢ ℍ) S.segment_end
  segment_on_line t := moved_line_mem (k.val : ℍ ≃ᵢ ℍ) (S.segment_on_line t)
  reference_proper t ht := move_mem_piece k (S.reference_proper t ht)
  segment_proper t ht := move_mem_piece k (S.segment_proper t ht)

theorem cuffLabel_translateAxis (hz : X.val.projection z ∈ D.side b) (U : BoundaryLift A b z)
    (k : stabilizer X.val (piece X.val (D.side b) z)) :
    cuffLabel hz (translateAxis U k) = cuffLabel hz U :=
  congrArg (orbitEquivAdjacent A b z hz) (translateAxis_class U k)

end Bolza.PaperSkeleton.MetricPants.SeamLiftTranslate
