/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.Dumbbell.RealizeCutBoundary
public import Bolza.ThetaFamily.Dumbbell.Cuffs
public import Bolza.ThetaFamily.Symmetry.PantsCongruence
import Bolza.ThetaFamily.DoubleCuffCoverage

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.ThetaFamily.Dumbbell.RealizeModelBoundary

open scoped UpperHalfPlane
open Set PaperSkeleton.Model PaperSkeleton.Theta
open HyperbolicPolygons.Hexagon HyperbolicPants.Gluing
open PaperSkeleton.MetricPants.ActualCutInputs
open PaperSkeleton.MetricPants.CutArcLift
open PaperSkeleton.MetricPants.SeamComplementCover (BaseCut)
open ThetaFamily.CuffCircle ThetaFamily.DoubleCuffCoverage
open ThetaFamily.DoubleAtlasBall (pieceInclusion)
open ThetaFamily.Dumbbell.Cuffs
open ThetaFamily.Dumbbell.RealizeCutPants ThetaFamily.Dumbbell.RealizeCutBoundary
open ThetaFamily.Symmetry.HexagonRelabel
open ThetaFamily.Symmetry.PantsCongruence (sheet)

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l} {b : Bool}
variable {I : CutInputs D b}

private theorem cuff_mem_iff (H : RightAngledHexagon) (j : Fin 3) (p : Pants H) :
    p ∈ range (cuffParam H j) ↔
      ∃ (c : Bool) (q : Piece H), p = pieceInclusion H c q ∧ q.val ∈ H.side (cuffIndex j) := by
  rw [cuffParam_range, cuff_range_pieces]
  constructor
  · rintro (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
    · exact ⟨false, q, rfl, hq⟩
    · exact ⟨true, q, rfl, hq⟩
  · rintro ⟨c, q, rfl, hq⟩
    cases c
    · exact Or.inl ⟨q, hq, rfl⟩
    · exact Or.inr ⟨q, hq, rfl⟩

/-- The relabelled model cuff maps onto the corresponding actual signed bank
under either sheet choice supplied by the marked pants congruence. -/
theorem model_cuff_image (P : CutPants I) (k flip : Bool) (a : Fin 3)
    (E : Piece P.G₀.hexagon ≃ᵢ Piece (hexagon l k))
    (F : Pants (hexagon l k) ≃ₜ BaseCut D b I.z)
    (hface : ∀ (j : Fin 3) (p : Piece P.G₀.hexagon),
      (E p).val ∈ (hexagon l k).side (cuffIndex j) ↔
        p.val ∈ P.G₀.hexagon.side (cuffIndex (cuffLabel a false j)))
    (hF : ∀ c p, F (pieceInclusion (hexagon l k) (sheet flip c) (E p)) =
      P.equiv (pieceInclusion P.G₀.hexagon c p)) (j : Fin 3) :
    F '' range (cuffParam (hexagon l k) j) = signedBoundary I.hz (I.q (cuffLabel a false j)) := by
  rw [← cut_cuff_image P (cuffLabel a false j)]
  have hflip (c : Bool) : sheet flip (sheet flip c) = c := by
    cases flip <;> simp [sheet]
  apply Subset.antisymm
  · rintro x ⟨p, hp, rfl⟩
    obtain ⟨c, q, rfl, hq⟩ := (cuff_mem_iff (hexagon l k) j p).mp hp
    obtain ⟨r, rfl⟩ := E.surjective q
    have h := hF (sheet flip c) r
    rw [hflip] at h
    refine ⟨pieceInclusion P.G₀.hexagon (sheet flip c) r, ?_, h.symm⟩
    exact (cuff_mem_iff P.G₀.hexagon _ _).mpr ⟨_, r, rfl, (hface j r).mp hq⟩
  · rintro x ⟨p, hp, rfl⟩
    obtain ⟨c, q, rfl, hq⟩ := (cuff_mem_iff P.G₀.hexagon _ p).mp hp
    refine ⟨pieceInclusion (hexagon l k) (sheet flip c) (E q), ?_, hF c q⟩
    exact (cuff_mem_iff (hexagon l k) j _).mpr ⟨_, E q, rfl, (hface j q).mpr hq⟩

end Bolza.ThetaFamily.Dumbbell.RealizeModelBoundary
