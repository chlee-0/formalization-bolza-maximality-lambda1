/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.Symmetry.PantsCongruence
public import Bolza.ThetaFamily.Symmetry.HalfTransport
public import Bolza.ThetaFamily.DoubleAtlasCuffFoot
import Mathlib.Tactic.Ring

@[expose] public section

namespace Bolza.ThetaFamily.Symmetry.MarkedArclength

open Set
open HyperbolicPolygons.Hexagon
open HyperbolicPants.Gluing HyperbolicPants.CuffPath
open ThetaFamily.CuffCircle
open ThetaFamily.DoubleAtlasBall (pieceInclusion)
open ThetaFamily.DoubleAtlasCuffArclength (cuffParam_left_half)
open ThetaFamily.DoubleAtlasCuffFoot (cuffParam_negative_half)
open ThetaFamily.DoubleCuffCoverage (cuff_range_pieces half_surj_side)
open ThetaFamily.Symmetry.HalfTransport (halfParameter)
open ThetaFamily.Symmetry.PantsCongruence (sheet)

variable {H K : RightAngledHexagon}

private def halfCoordinate (d : ℝ) (b : Bool) (u : unitInterval) : ℝ :=
  if b then -(d * (u : ℝ)) else d * (u : ℝ)

/-- Reversing just one of the side order and the sheet changes the
arclength sign. -/
def cuffSign (backwards flip : Bool) : ℝ := if backwards = flip then 1 else -1

/-- The new origin is the other seam foot exactly for reversed side order. -/
def footOffset (backwards : Bool) (d : ℝ) : ℝ := if backwards then d else 0

theorem exists_sheet_sign (backwards : Bool) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    ∃ flip, cuffSign backwards flip = s := by
  rcases hs with rfl | rfl
  · exact ⟨backwards, by simp [cuffSign]⟩
  · exact ⟨!backwards, by cases backwards <;> rfl⟩

private theorem cuffParam_piece (H : RightAngledHexagon) (i : Fin 3)
    (b : Bool) (u : unitInterval) :
    cuffParam H i (halfCoordinate (H.length (cuffIndex i)) b u : AddCircle (period H i)) =
      pieceInclusion H b (half H i u) := by
  cases b
  · exact cuffParam_left_half H i u
  · exact cuffParam_negative_half H i u

private theorem exists_half_repr (H : RightAngledHexagon) (i : Fin 3)
    (x : AddCircle (period H i)) :
    ∃ b u, x = (halfCoordinate (H.length (cuffIndex i)) b u : AddCircle (period H i)) := by
  have hx : cuffParam H i x ∈ range (cuff H i) := by
    rw [← cuffParam_range]
    exact mem_range_self x
  rw [cuff_range_pieces] at hx
  rcases hx with ⟨p, hp, he⟩ | ⟨p, hp, he⟩
  · obtain ⟨u, rfl⟩ := half_surj_side H i p hp
    exact ⟨false, u, cuffParam_injective H i (he.symm.trans (cuffParam_piece H i false u).symm)⟩
  · obtain ⟨u, rfl⟩ := half_surj_side H i p hp
    exact ⟨true, u, cuffParam_injective H i (he.symm.trans (cuffParam_piece H i true u).symm)⟩

private theorem halfCoordinate_transport (d : ℝ) (backwards flip b : Bool) (u : unitInterval) :
    (halfCoordinate d (sheet flip b) (halfParameter backwards u) : AddCircle (2 * d)) =
      ((footOffset backwards d + cuffSign backwards flip * halfCoordinate d b u : ℝ) :
        AddCircle (2 * d)) := by
  let extra : ℝ := if backwards && sheet flip b then 2 * d else 0
  have h : footOffset backwards d + cuffSign backwards flip * halfCoordinate d b u =
      halfCoordinate d (sheet flip b) (halfParameter backwards u) + extra := by
    cases backwards <;> cases flip <;> cases b <;>
      simp [extra, footOffset, cuffSign, halfCoordinate, halfParameter, sheet,
        unitInterval.coe_symm_eq] <;> ring
  have hz : (extra : AddCircle (2 * d)) = 0 := by
    unfold extra
    split
    · rw [AddCircle.coe_period]
    · rw [AddCircle.coe_zero]
  rw [h, AddCircle.coe_add, hz, add_zero]

private theorem affine_coe_congr (L M r q a s : ℝ) (hLM : L = M) (hs : s = 1 ∨ s = -1)
    (h : (r : AddCircle L) = (q : AddCircle L)) :
    ((a + s * r : ℝ) : AddCircle M) = ((a + s * q : ℝ) : AddCircle M) := by
  subst M
  rcases hs with rfl | rfl
  · rw [one_mul, one_mul, AddCircle.coe_add, AddCircle.coe_add, h]
  · rw [neg_one_mul, neg_one_mul, AddCircle.coe_add, AddCircle.coe_add,
      AddCircle.coe_neg, AddCircle.coe_neg, h]

/-- The actual marked arclength coordinates are affine modulo the full cuff
period. The formula covers both hexagon halves and both seam feet. -/
theorem map_cuffParam_coe (i j : Fin 3) (backwards flip : Bool)
    (E : Piece H ≃ᵢ Piece K) (e : Pants H ≃ᵢ Pants K)
    (hp : ∀ b p, e (pieceInclusion H b p) = pieceInclusion K (sheet flip b) (E p))
    (hh : ∀ u, E (half H i u) = half K j (halfParameter backwards u))
    (hl : H.length (cuffIndex i) = K.length (cuffIndex j)) (r : ℝ) :
    e (cuffParam H i (r : AddCircle (period H i))) =
      cuffParam K j
        ((footOffset backwards (K.length (cuffIndex j)) + cuffSign backwards flip * r : ℝ) :
          AddCircle (period K j)) := by
  let d := K.length (cuffIndex j)
  let s := cuffSign backwards flip
  let a := footOffset backwards d
  obtain ⟨b, u, hr⟩ := exists_half_repr H i (r : AddCircle (period H i))
  have hs : s = 1 ∨ s = -1 := by
    unfold s cuffSign
    split <;> simp
  have hm : period H i = period K j := congrArg (fun x => 2 * x) hl
  have hEq := affine_coe_congr (period H i) (period K j) r
    (halfCoordinate (H.length (cuffIndex i)) b u) a s hm hs hr
  rw [hl] at hEq
  have ht := halfCoordinate_transport d backwards flip b u
  change (halfCoordinate d (sheet flip b) (halfParameter backwards u) : AddCircle (period K j)) =
    ((a + s * halfCoordinate d b u : ℝ) : AddCircle (period K j)) at ht
  change _ = cuffParam K j ((a + s * r : ℝ) : AddCircle (period K j))
  rw [hr, cuffParam_piece, hp, hh, ← cuffParam_piece, hEq, ht]

end Bolza.ThetaFamily.Symmetry.MarkedArclength
