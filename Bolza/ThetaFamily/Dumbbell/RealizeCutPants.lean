/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.ActualCutInputs
public import Bolza.PaperSkeleton.MetricPants.ActualSideGluingClosed
import Bolza.PaperSkeleton.MetricPants.ActualHexagonsChart

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.ThetaFamily.Dumbbell.RealizeCutPants

open Set Topology PaperSkeleton.Model PaperSkeleton.Theta
open HyperbolicPolygons.Hexagon HyperbolicPolygons.Uniqueness HyperbolicPants.Gluing
open PaperSkeleton.MetricPants.ActualCutInputs
open PaperSkeleton.MetricPants.ActualHexagons
open PaperSkeleton.MetricPants.ActualHexagonsChart
open PaperSkeleton.MetricPants.ActualHexagonsClosure
open PaperSkeleton.MetricPants.ActualLiftedSeamChambers
open PaperSkeleton.MetricPants.ActualSideGluingCover
open PaperSkeleton.MetricPants.ActualSideGluingClosed
open PaperSkeleton.MetricPants.ActualSideGluingEdges
open PaperSkeleton.MetricPants.ActualSideGluingMotion
open PaperSkeleton.MetricPants.ActualSideGluingPair
open PaperSkeleton.MetricPants.SeamComplementCover
open PaperSkeleton.MetricPants.SeamChamberOrbits
open scoped UpperHalfPlane

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l} {b : Bool}

/-- Two actual closed hexagons sewn at the seams. The homeomorphism takes
values in the signed cut, which keeps the two banks of a loop cuff distinct. -/
structure CutPants (I : CutInputs D b) where
  u₀ : ClosedPiece D b I.z
  u₁ : ClosedPiece D b I.z
  side₀ : Fin 3 → Bool
  side₁ : Fin 3 → Bool
  G₀ : ChamberHexagon (chamber I.S u₀.val) I.q I.T I.S I.s I.t side₀
  G₁ : ChamberHexagon (chamber I.S u₁.val) I.q I.T I.S I.s I.t side₁
  complementary : ∀ i, side₀ i = !(side₁ i)
  length₀ : ∀ i, G₀.hexagon.length (cuffIndex i) = l.val (I.q i).val.1 / 2
  motion : ℍ ≃ᵢ ℍ
  vertices : ∀ j, motion (G₁.hexagon.vertex j) = G₀.hexagon.vertex j
  equiv : Pants G₀.hexagon ≃ₜ BaseCut D b I.z
  on_left : ∀ p, equiv (left G₀.hexagon p) = cutMap u₀.val G₀ p
  on_right : ∀ p, equiv (right G₀.hexagon (pieceMotion G₁.hexagon G₀.hexagon motion vertices p)) =
    cutMap u₁.val G₁ p

/-- Retain the signed side formulas and length equations from the actual
two-hexagon construction. No full-frontier assumption is needed. -/
theorem exists_cutPants (I : CutInputs D b) : Nonempty (CutPants I) := by
  obtain ⟨a₀, a₁, u₀, u₁, hu₀, hu₁, _, _, G₀, G₁, _, hcuff⟩ :=
    actual_hexagons I.q I.T I.R I.hR I.e I.S I.s I.t I.hst I.hts
      I.hStart I.hEnd I.hs I.ht I.he I.hd I.f I.H
  have hlen (i : Fin 3) :=
    ((hcuff i).2).trans (hcuff i).1.symm
  obtain ⟨m, hm⟩ := hexagon_unique G₁.hexagon G₀.hexagon (hlen 0) (hlen 1) (hlen 2)
  have hbit := fun i : Fin 3 => bits_compl true a₀ a₁ (I.f (I.q i))
  have hne := projected_chambers_ne u₀.val u₁.val G₀ G₁ hbit I.hst I.hts
    I.hStart I.hEnd I.hs I.ht I.he I.hd
  obtain ⟨v₀, v₁, _, _, hU, hI, hcases⟩ :=
    projected_cover I.q I.T I.R I.hR I.e I.S I.s I.t I.hst I.hts
      I.hStart I.hEnd I.hs I.ht I.he I.hd I.f I.H
  obtain ⟨hcover, hoverlap⟩ := match_projected_pair hU hI (hcases u₀ hu₀) (hcases u₁ hu₁) hne
  obtain ⟨E, hleft, hright⟩ := closed_gluing G₀ G₁ m hm I.hst I.hts I.he hcover hoverlap
  exact ⟨⟨u₀, u₁, _, _, G₀, G₁, hbit, fun i => (hcuff i).1, m, hm, E, hleft, hright⟩⟩

end Bolza.ThetaFamily.Dumbbell.RealizeCutPants
