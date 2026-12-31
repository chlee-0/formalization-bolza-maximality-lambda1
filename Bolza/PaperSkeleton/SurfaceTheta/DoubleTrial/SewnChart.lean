/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.DoubleAtlasFoldSewing
public import Bolza.ThetaFamily.DoubleAtlasPieceChart

@[expose] public section
noncomputable section

namespace Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.SewnChart

open scoped UpperHalfPlane MatrixGroups
open Set Topology
open HyperbolicPolygons.Hexagon HyperbolicPants.Gluing
open ThetaFamily.Double ThetaFamily.CuffCircle
open ThetaFamily.DoubleAtlasBall ThetaFamily.DoubleAtlasPieceCoordinates
open ThetaFamily.DoubleAtlasPieceChart ThetaFamily.DoubleAtlasSewingDomain
open ThinPartUniformizingAction (nativeSL2)

variable {H : RightAngledHexagon} {t : Fin 3 → ℝ} {U : Bool → Set (Pants H)}

/-- Retain the sewn chart itself as a member of the concrete piece atlas. -/
def asPieceChart
    (hg : ∀ i s, cuffParam H i s ∈ U false ↔ paired H t i s ∈ U true)
    (chart : sewnDomain H t U → ℍ) (ho : IsOpen (sewnDomain H t U))
    (he : IsOpenEmbedding chart) (g : ∀ b : Bool, U b → ℍ)
    (hpieces : ∀ b, PieceCoordinates H (U b) (g b))
    (hchart : ∀ b p, chart (sewnIncl U hg b p) = g b p) : PieceChart H t := by
  refine ⟨sewnDomain H t U, chart, ho, he, ?_⟩
  intro b c
  obtain ⟨a, ha⟩ := hpieces b c
  refine ⟨a, fun q hq => ?_⟩
  let p : U b := ⟨pieceInclusion H c q, (incl_mem_sewnDomain hg b _).mp hq⟩
  change chart (sewnIncl U hg b p) = _
  exact (hchart b p).trans (ha q p.property)

end Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.SewnChart
