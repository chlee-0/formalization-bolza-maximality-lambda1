/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.DoubleSwap
public import Bolza.ThetaFamily.OrbitSurface.ConcreteAtlas
public import Bolza.ThetaFamily.Symmetry.ChainTransfer

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientThetaSwapMetric

open scoped UpperHalfPlane
open Set Topology
open HyperbolicPolygons.Hexagon HyperbolicPants.Gluing
open ThetaFamily.Double ThetaFamily.DoubleSwap ThetaFamily.DoubleAtlasBall
open ThetaFamily.DoubleAtlasPieceChart ThetaFamily.OrbitSurface.ConcreteAtlas
open ThetaFamily.Symmetry.ChainTransfer ThetaFamily.AtlasMetric.ChainDistance

variable {H : RightAngledHexagon} {t : Fin 3 → ℝ}

/-- The copy exchange carries each hexagon piece to the same hexagon piece
of the other pants. Pull back a target chart by interchanging its formulas. -/
private def swapPullback (B : PieceChart H t) : PieceChart H t where
  dom := swap H t ⁻¹' B.dom
  coord := fun x => B.coord ⟨swap H t x.val, x.property⟩
  isOpen_dom := B.isOpen_dom.preimage (swap H t).continuous
  isOpenEmbedding_coord := by
    let g : ↥(swap H t ⁻¹' B.dom) → B.dom := fun x => ⟨swap H t x.val, x.property⟩
    change IsOpenEmbedding (B.coord ∘ g)
    apply B.isOpenEmbedding_coord.comp
    apply IsOpenEmbedding.of_comp _ B.isOpen_dom.isOpenEmbedding_subtypeVal
    exact (swap H t).isOpenEmbedding.comp
      (B.isOpen_dom.preimage (swap H t).continuous).isOpenEmbedding_subtypeVal
  pieces := by
    intro b c
    obtain ⟨a, ha⟩ := B.pieces (!b) c
    refine ⟨a, fun q hq => ?_⟩
    have he := swap_incl H t b (pieceInclusion H c q)
    have hB : incl H t (!b) (pieceInclusion H c q) ∈ B.dom :=
      he ▸ (show swap H t (incl H t b (pieceInclusion H c q)) ∈ B.dom from hq)
    have hsub : (⟨swap H t (incl H t b (pieceInclusion H c q)), hq⟩ : B.dom) =
        ⟨incl H t (!b) (pieceInclusion H c q), hB⟩ := Subtype.ext he
    change B.coord _ = _
    rw [hsub]
    exact ha q hB

/-- The pullback is itself a chart of the concrete atlas, including at
cuffs and seam feet. In this pair of charts exchange is the identity. -/
theorem swap_locallyChartIsometric (H : RightAngledHexagon) (t : Fin 3 → ℝ) :
    LocallyChartIsometric (pieceAtlas H t) (pieceAtlas H t) (swap H t) := by
  intro x
  obtain ⟨B, hB⟩ := pieceCharts_cover H t (swap H t x)
  let A := swapPullback B
  have hx : x ∈ A.dom := hB
  refine ⟨A, B, IsometryEquiv.refl ℍ, hx, hB, ?_⟩
  filter_upwards [A.isOpen_dom.mem_nhds hx] with y hy
  have hyB : swap H t y ∈ B.dom := hy
  change chartTotal B (swap H t y) = chartTotal A y
  calc
    _ = B.coord ⟨swap H t y, hyB⟩ := chartTotal_on B hyB
    _ = A.coord ⟨y, hy⟩ := rfl
    _ = _ := (chartTotal_on A hy).symm

theorem swap_chainDist (H : RightAngledHexagon) (t : Fin 3 → ℝ) (x y : Double H t) :
    chainDist (pieceAtlas H t) (swap H t x) (swap H t y) =
      chainDist (pieceAtlas H t) x y :=
  chainDist_eq (swap H t) (swap_locallyChartIsometric H t) x y

end Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientThetaSwapMetric
