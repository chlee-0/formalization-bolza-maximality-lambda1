/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HyperellipticHexagon
public import Bolza.ThetaFamily.Symmetry.MarkedArclength
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticPants

open HyperbolicPolygons.Hexagon
open HyperbolicPants.Gluing HyperbolicPants.CuffPath
open PaperSkeleton.Theta (Lengths)
open ThetaFamily.CuffCircle
open ThetaFamily.DoubleAtlasBall (pieceInclusion)
open ThetaFamily.Dumbbell.Cuffs
open ThetaFamily.Symmetry.HexagonRelabel
open ThetaFamily.Symmetry.PantsCongruence
open ThetaFamily.Symmetry.HalfTransport
open ThetaFamily.Symmetry.MarkedArclength
open HyperellipticHexagon

variable {H : RightAngledHexagon}

def pieceReflection (S : HexagonReflection H) : Piece H ≃ᵢ Piece H :=
  restrictPiece S.ambient S.region_iff

theorem pieceReflection_involutive (S : HexagonReflection H) :
    Function.Involutive (pieceReflection S) := by
  intro p
  exact Subtype.ext (S.involutive p.val)

private theorem pieceReflection_seamSet (S : HexagonReflection H) (p : Piece H) :
    pieceReflection S p ∈ seamSet H ↔ p ∈ seamSet H :=
  map_seamSet (pieceReflection S) 0 true (fun j q => S.side_iff j q.val) p

/-- Apply the hexagon reflection and exchange the two sheets of the seam double. -/
@[no_expose] def pantsReflection (S : HexagonReflection H) : Pants H ≃ᵢ Pants H :=
  liftPiece (pieceReflection S) (pieceReflection_seamSet S) true

theorem pantsReflection_incl (S : HexagonReflection H) (b : Bool) (p : Piece H) :
    pantsReflection S (pieceInclusion H b p) = pieceInclusion H (!b) (pieceReflection S p) :=
  liftPiece_incl (pieceReflection S) (pieceReflection_seamSet S) true b p

theorem pantsReflection_involutive (S : HexagonReflection H) :
    Function.Involutive (pantsReflection S) := by
  intro x
  have hx : x ∈ Set.range (left H) ∪ Set.range (right H) := by
    rw [range_left_union_right]
    exact Set.mem_univ x
  have h (b : Bool) (p : Piece H) :
      pantsReflection S (pantsReflection S (pieceInclusion H b p)) =
        pieceInclusion H b p := by
    rw [pantsReflection_incl, pantsReflection_incl, Bool.not_not, pieceReflection_involutive S p]
  rcases hx with ⟨p, rfl⟩ | ⟨p, rfl⟩
  · exact h false p
  · exact h true p

private theorem swapped_side_index (i : Fin 3) :
    sideIndex 0 true (cuffIndex i) = cuffIndex (cuffFlip i) := by
  rw [sideIndex_cuff, cuffFlip_label]

private theorem map_swapped_half (S : HexagonReflection H) (i : Fin 3)
    (hl : H.length (cuffIndex (cuffFlip i)) = H.length (cuffIndex i)) (u : unitInterval) :
    pieceReflection S (half H (cuffFlip i) u) = half H i (halfParameter true u) := by
  refine map_half (cuffFlip i) i true (pieceReflection S) hl ?_ ?_ u
  · intro p hp
    exact (S.side_iff (cuffIndex i) p.val).mpr (by rwa [swapped_side_index])
  · change pieceReflection S (start H (cuffFlip i)) = finish H i
    apply Subtype.ext
    have hidx : vertexIndex 0 true (cuffIndex (cuffFlip i)) = cuffIndex i + 1 := by
      fin_cases i <;> decide +kernel
    exact (S.vertex (cuffIndex (cuffFlip i))).trans (congrArg H.vertex hidx)

/-- The sheet exchange restores the sign of oriented cuff arclength.
The image of the old seam foot is the other seam foot on the target cuff. -/
theorem pantsReflection_cuff (l : Lengths) (b : Bool)
    (S : HexagonReflection (hexagon l b)) (i : Fin 3) (r : ℝ) :
    let H := hexagon l b
    pantsReflection S (cuffParam H (cuffFlip i) (r : AddCircle (period H (cuffFlip i)))) =
      cuffParam H i ((l.val (pantsLengthIndex b i) / 2 + r : ℝ) : AddCircle (period H i)) := by
  dsimp only
  have hlen (j : Fin 3) : (hexagon l b).length (cuffIndex j) =
      l.val (pantsLengthIndex b j) / 2 :=
    HyperbolicPants.Lengths.hexagon_length (pantsLengths l b).val (pantsLengths l b).property j
  have hl : (hexagon l b).length (cuffIndex (cuffFlip i)) =
      (hexagon l b).length (cuffIndex i) := by
    rw [hlen, hlen, pantsLengthIndex_flip]
  have h := map_cuffParam_coe (cuffFlip i) i true true (pieceReflection S) (pantsReflection S)
    (pantsReflection_incl S) (map_swapped_half S i hl) hl r
  have hs : cuffSign true true = 1 := rfl
  have ha (d : ℝ) : footOffset true d = d := rfl
  rw [← hlen i]
  simpa only [ha, hs, one_mul] using h

theorem pantsReflection_cuff_source (l : Lengths) (b : Bool)
    (S : HexagonReflection (hexagon l b)) (i : Fin 3) (r : ℝ) :
    let H := hexagon l b
    pantsReflection S (cuffParam H i (r : AddCircle (period H i))) =
      cuffParam H (cuffFlip i)
        ((l.val (pantsLengthIndex b i) / 2 + r : ℝ) : AddCircle (period H (cuffFlip i))) := by
  dsimp only
  rw [← pantsLengthIndex_flip b i]
  have h := pantsReflection_cuff l b S (cuffFlip i) r
  dsimp only at h
  fin_cases i <;> exact h

end Bolza.PaperSkeleton.BersDraft.HyperellipticPants
