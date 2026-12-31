/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.Symmetry.HexagonRelabel
public import Bolza.ThetaFamily.DoubleAtlasBall
public import Bolza.HyperbolicPants.PantsIsometry
import all Bolza.HyperbolicPants.PantsIsometry
import Mathlib.Tactic.Abel

@[expose] public section
noncomputable section

namespace Bolza.ThetaFamily.Symmetry.PantsCongruence

open scoped UpperHalfPlane
open Set
open HyperbolicPolygons.Area (region)
open HyperbolicPolygons.Hexagon
open HyperbolicPants.Gluing HyperbolicPants.PantsDescent HyperbolicPants.PantsIsometry
open ThetaFamily.DoubleAtlasBall (pieceInclusion)
open ThetaFamily.Symmetry.HexagonRelabel

variable {H K : RightAngledHexagon}

/-- Restrict the ambient congruence to the actual closed regions. -/
def restrictPiece (f : ℍ ≃ᵢ ℍ) (hf : ∀ z, f z ∈ region K ↔ z ∈ region H) :
    Piece H ≃ᵢ Piece K where
  toEquiv :=
    { toFun := fun p => ⟨f p.val, (hf _).mpr p.property⟩
      invFun := fun q => ⟨f.symm q.val, (hf _).mp (by
        rw [f.apply_symm_apply]
        exact q.property)⟩
      left_inv := fun p => Subtype.ext (f.symm_apply_apply p.val)
      right_inv := fun q => Subtype.ext (f.apply_symm_apply q.val) }
  isometry_toFun := Isometry.of_dist_eq (fun p q => f.dist_eq p.val q.val)

theorem restrictPiece_val (f : ℍ ≃ᵢ ℍ) (hf : ∀ z, f z ∈ region K ↔ z ∈ region H)
    (p : Piece H) : (restrictPiece f hf p).val = f p.val := rfl

private theorem seamLabel_surjective (a : Fin 3) (backwards : Bool) :
    Function.Surjective (fun j : Fin 3 => if backwards then a - j - 1 else a + j) := by
  intro i
  cases backwards
  · refine ⟨i - a, ?_⟩
    change a + (i - a) = i
    abel
  · refine ⟨a - i - 1, ?_⟩
    change a - (a - i - 1) - 1 = i
    abel

theorem map_seamSet (e : Piece H ≃ᵢ Piece K) (a : Fin 3) (backwards : Bool)
    (h : ∀ j p, (e p).val ∈ K.side j ↔ p.val ∈ H.side (sideIndex a backwards j))
    (p : Piece H) : e p ∈ seamSet K ↔ p ∈ seamSet H := by
  simp only [seamSet, mem_preimage, seams, mem_iUnion, h, sideIndex_seam]
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨_, hj⟩
  · rintro ⟨i, hi⟩
    obtain ⟨j, hj⟩ := seamLabel_surjective a backwards i
    change (if backwards then a - j - 1 else a + j) = i at hj
    refine ⟨j, ?_⟩
    rw [hj]
    exact hi

private def swapMap (H : RightAngledHexagon) : Pants H → Pants H :=
  descend H (right H) (left H) (fun p hp => (seam_identified H p hp).symm)

@[simp] private theorem swapMap_left (H : RightAngledHexagon) (p : Piece H) :
    swapMap H (left H p) = right H p := rfl

@[simp] private theorem swapMap_right (H : RightAngledHexagon) (p : Piece H) :
    swapMap H (right H p) = left H p := rfl

private theorem pants_cases (H : RightAngledHexagon) (p : Pants H) :
    (∃ q, left H q = p) ∨ (∃ q, right H q = p) := by
  change p ∈ range (left H) ∪ range (right H)
  rw [range_left_union_right]
  exact mem_univ _

private theorem swapMap_involutive (H : RightAngledHexagon) : Function.Involutive (swapMap H) := by
  intro p
  rcases pants_cases H p with ⟨q, rfl⟩ | ⟨q, rfl⟩ <;> simp

private theorem dist_exchange (H : RightAngledHexagon) (p q : Piece H) :
    dist (right H p) (left H q) = dist (left H p) (right H q) := by
  rw [dist_comm (right H p) (left H q)]
  change (⨅ z : seamSet H, dist q z.val + dist p z.val) + 0 =
    (⨅ z : seamSet H, dist p z.val + dist q z.val) + 0
  simp only [add_comm (dist q _) (dist p _)]

private theorem swapMap_isometry (H : RightAngledHexagon) : Isometry (swapMap H) := by
  apply Isometry.of_dist_eq
  intro p q
  rcases pants_cases H p with ⟨p, rfl⟩ | ⟨p, rfl⟩ <;>
    rcases pants_cases H q with ⟨q, rfl⟩ | ⟨q, rfl⟩ <;>
    simp only [swapMap_left, swapMap_right]
  · rw [(right_isometry H).dist_eq, (left_isometry H).dist_eq]
  · exact dist_exchange H p q
  · exact (dist_exchange H p q).symm
  · rw [(left_isometry H).dist_eq, (right_isometry H).dist_eq]

/-- The seam reflection fixes the seams and exchanges the two hexagons. -/
@[no_expose] def seamReflection (H : RightAngledHexagon) : Pants H ≃ᵢ Pants H :=
  ⟨⟨swapMap H, swapMap H, swapMap_involutive H, swapMap_involutive H⟩, swapMap_isometry H⟩

theorem seamReflection_incl (H : RightAngledHexagon) (b : Bool) (p : Piece H) :
    seamReflection H (pieceInclusion H b p) = pieceInclusion H (!b) p := by
  unfold seamReflection swapMap
  cases b <;> rfl

def sheet (flip b : Bool) : Bool := if flip then !b else b

/-- Descend an isometry of marked hexagons through the seams, with the
option of composing with the seam reflection on the target. -/
@[no_expose] def liftPiece (e : Piece H ≃ᵢ Piece K)
    (he : ∀ p, e p ∈ seamSet K ↔ p ∈ seamSet H) (flip : Bool) : Pants H ≃ᵢ Pants K :=
  let g := isometry_of_pieces H K e he
  if flip then g.trans (seamReflection K) else g

private theorem isometry_of_pieces_incl (e : Piece H ≃ᵢ Piece K)
    (he : ∀ p, e p ∈ seamSet K ↔ p ∈ seamSet H) (b : Bool) (p : Piece H) :
    isometry_of_pieces H K e he (pieceInclusion H b p) = pieceInclusion K b (e p) := by
  unfold isometry_of_pieces inducedMap
  cases b <;> rfl

theorem liftPiece_incl (e : Piece H ≃ᵢ Piece K)
    (he : ∀ p, e p ∈ seamSet K ↔ p ∈ seamSet H) (flip b : Bool) (p : Piece H) :
    liftPiece e he flip (pieceInclusion H b p) = pieceInclusion K (sheet flip b) (e p) := by
  cases flip
  · unfold liftPiece sheet
    exact isometry_of_pieces_incl e he b p
  · unfold liftPiece sheet
    change seamReflection K (isometry_of_pieces H K e he (pieceInclusion H b p)) =
      pieceInclusion K (!b) (e p)
    rw [isometry_of_pieces_incl, seamReflection_incl]

end Bolza.ThetaFamily.Symmetry.PantsCongruence
