/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.Symmetry.RealizeDescentData
public import Bolza.PaperSkeleton.Theta

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.ThetaFamily.Symmetry.RealizeDescentPieces

open Set Topology
open HyperbolicPolygons.Hexagon HyperbolicPants.Gluing
open PaperSkeleton.Model (GenusTwo)
open PaperSkeleton.Theta (Lengths ThetaDecomposition)

variable {X : GenusTwo} {l : Lengths} {H : RightAngledHexagon}

/-- The trace of the actual cut cuff with model label `i`. -/
def cuffTrace (d : ThetaDecomposition X l) (i : Fin 3) : Set X.val.carrier :=
  range (d.cut.curves (i.cast d.three.symm)).path

private theorem cuffTrace_union (d : ThetaDecomposition X l) :
    (⋃ i, cuffTrace d i) = ⋃ j, range (d.cut.curves j).path := by
  ext x
  simp only [mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i.cast d.three.symm, hi⟩
  · rintro ⟨j, hj⟩
    refine ⟨j.cast d.three, ?_⟩
    have hij : (j.cast d.three).cast d.three.symm = j := Fin.ext rfl
    change x ∈ range (d.cut.curves ((j.cast d.three).cast d.three.symm)).path
    rwa [hij]

private theorem closure_side_eq (d : ThetaDecomposition X l) (b : Bool) :
    closure (d.cut.side b) = d.cut.side b ∪ (⋃ i, cuffTrace d i) := by
  rw [closure_eq_interior_union_frontier, (d.cut.openSide b).interior_eq,
    d.cut.boundsEachSide, cuffTrace_union]

/-- Every point of the supplied surface lies in one of the two closed pieces. -/
theorem closures_cover (d : ThetaDecomposition X l) :
    closure (d.cut.side false) ∪ closure (d.cut.side true) = univ := by
  rw [closure_side_eq d false, closure_side_eq d true, cuffTrace_union d]
  refine eq_univ_of_forall ?_
  intro x
  by_cases hx : x ∈ ⋃ j, range (d.cut.curves j).path
  · exact Or.inl (Or.inr hx)
  · have hside : x ∈ d.cut.side false ∪ d.cut.side true := by
      rw [d.cut.complement]
      exact hx
    rcases hside with hleft | hright
    · exact Or.inl (Or.inl hleft)
    · exact Or.inr (Or.inl hright)

/-- The ambient intersection of the closed pieces is exactly the union of
the three labelled cuff traces. -/
theorem closures_inter (d : ThetaDecomposition X l) :
    closure (d.cut.side false) ∩ closure (d.cut.side true) = ⋃ i, cuffTrace d i := by
  rw [closure_side_eq d false, closure_side_eq d true]
  ext x
  constructor
  · rintro ⟨hleft | hcut, hright | hcut'⟩
    · exact (disjoint_left.mp d.cut.sides_disjoint hleft hright).elim
    · exact hcut'
    · exact hcut
    · exact hcut
  · intro hcut
    exact ⟨Or.inr hcut, Or.inr hcut⟩

/-- View a supplied identification of a completed piece as a map into `X`. -/
def pieceMap (d : ThetaDecomposition X l)
    (e : ∀ b : Bool, Pants H ≃ₜ closure (d.cut.side b)) (b : Bool) (p : Pants H) :
    X.val.carrier := (e b p).val

theorem pieceMap_embedding (d : ThetaDecomposition X l)
    (e : ∀ b : Bool, Pants H ≃ₜ closure (d.cut.side b)) (b : Bool) :
    IsEmbedding (pieceMap d e b) :=
  IsEmbedding.subtypeVal.comp (e b).isEmbedding

theorem pieceMap_range (d : ThetaDecomposition X l)
    (e : ∀ b : Bool, Pants H ≃ₜ closure (d.cut.side b)) (b : Bool) :
    range (pieceMap d e b) = closure (d.cut.side b) := by
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    exact (e b p).property
  · intro hx
    obtain ⟨p, hp⟩ := (e b).surjective ⟨x, hx⟩
    exact ⟨p, congrArg Subtype.val hp⟩

end Bolza.ThetaFamily.Symmetry.RealizeDescentPieces
