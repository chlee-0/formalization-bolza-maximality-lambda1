/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.Dumbbell.RealizeCutPants
public import Bolza.PaperSkeleton.MetricPants.CutArcLift
public import Bolza.ThetaFamily.CuffCircle
import Bolza.PaperSkeleton.MetricPants.ActualPlanarSeamsCuffs
import Bolza.ThetaFamily.DoubleCuffCoverage

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.ThetaFamily.Dumbbell.RealizeCutBoundary

open scoped UpperHalfPlane
open Set PaperSkeleton.Model PaperSkeleton.Theta
open HyperbolicPants.Gluing
open PaperSkeleton.MetricPants.ActualCutInputs
open PaperSkeleton.MetricPants.ActualHexagons
open PaperSkeleton.MetricPants.ActualPlanarSeamsCuffs
open PaperSkeleton.MetricPants.ActualSideGluingEdges
open PaperSkeleton.MetricPants.ActualSideGluingMotion
open PaperSkeleton.MetricPants.AlternatingSixEdges
open PaperSkeleton.MetricPants.CutArcLift
open PaperSkeleton.MetricPants.LabelledSeamWalk
open PaperSkeleton.MetricPants.SeamChamberOrbits
open PaperSkeleton.MetricPants.SignedCuffWalkArc
open ThetaFamily.CuffCircle ThetaFamily.DoubleCuffCoverage
open ThetaFamily.Dumbbell.RealizeCutPants

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l} {b : Bool}
variable {I : CutInputs D b}

private theorem arc_image {side : Fin 3 → Bool} (u : ℍ)
    (G : ChamberHexagon (chamber I.S u) I.q I.T I.S I.s I.t side) (j : Fin 3) :
    cutMap u G '' {p : Piece G.hexagon | p.val ∈ G.hexagon.side (cuffIndex j)} =
      range (cuffWalkArc (I.T (I.q j)) (I.s j) (I.t j) (side j)) := by
  apply Subset.antisymm
  · rintro x ⟨p, hp, rfl⟩
    have hp' : p.val ∈ G.hexagon.side (cuffIndex j) := hp
    rw [side_range G I.hst I.hts I.he (cuffIndex j)] at hp'
    obtain ⟨v, hv⟩ := hp'
    refine ⟨v, ?_⟩
    simpa only [walkEdge, alternate_cuff] using
      (edge_cutMap u G I.hst I.hts I.he (cuffIndex j) v p hv.symm).symm
  · rintro x ⟨v, rfl⟩
    have hp := side_point G I.hst I.hts I.he (cuffIndex j) v
    let p : Piece G.hexagon :=
      ⟨_, side_subset_region _ _ hp⟩
    refine ⟨p, hp, ?_⟩
    simpa only [walkEdge, alternate_cuff] using
      edge_cutMap u G I.hst I.hts I.he (cuffIndex j) v p rfl

private theorem right_arc_image (P : CutPants I) (j : Fin 3) :
    (fun p => P.equiv (right P.G₀.hexagon p)) '' {p : Piece P.G₀.hexagon |
      p.val ∈ P.G₀.hexagon.side (cuffIndex j)} =
    cutMap P.u₁.val P.G₁ '' {p : Piece P.G₁.hexagon |
      p.val ∈ P.G₁.hexagon.side (cuffIndex j)} := by
  let m := pieceMotion P.G₁.hexagon P.G₀.hexagon P.motion P.vertices
  have hm (p : Piece P.G₁.hexagon) :
      (m p).val ∈ P.G₀.hexagon.side (cuffIndex j) ↔ p.val ∈ P.G₁.hexagon.side (cuffIndex j) :=
    mem_side_transport _ _ P.motion P.vertices (cuffIndex j) p.val
  apply Subset.antisymm
  · rintro x ⟨p, hp, rfl⟩
    obtain ⟨q, rfl⟩ := m.surjective p
    exact ⟨q, (hm q).mp hp, (P.on_right q).symm⟩
  · rintro x ⟨p, hp, rfl⟩
    exact ⟨m p, (hm p).mpr hp, P.on_right p⟩

/-- The two halves of each marked model cuff exhaust precisely its signed
boundary in the actual cut. Both seam feet belong to the same image. -/
theorem cut_cuff_image (P : CutPants I) (j : Fin 3) :
    P.equiv '' range (cuffParam P.G₀.hexagon j) = signedBoundary I.hz (I.q j) := by
  have hleft :
      (fun p => P.equiv (left P.G₀.hexagon p)) '' {p : Piece P.G₀.hexagon |
        p.val ∈ P.G₀.hexagon.side (cuffIndex j)} =
      cutMap P.u₀.val P.G₀ '' {p : Piece P.G₀.hexagon |
        p.val ∈ P.G₀.hexagon.side (cuffIndex j)} :=
    image_congr (fun p _ => P.on_left p)
  rw [cuffParam_range, cuff_range_pieces, image_union, image_image, image_image,
    hleft, right_arc_image P j,
    arc_image, arc_image, P.complementary j]
  cases P.side₁ j
  · rw [union_comm]
    exact cuff_ranges_union (I.T (I.q j)) (I.hst j) (I.hts j)
  · exact cuff_ranges_union (I.T (I.q j)) (I.hst j) (I.hts j)

end Bolza.ThetaFamily.Dumbbell.RealizeCutBoundary
