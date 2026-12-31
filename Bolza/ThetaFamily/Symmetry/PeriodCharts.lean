/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.Symmetry.ChainTransfer
public import Bolza.ThetaFamily.OrbitSurface.ConcreteAtlas

@[expose] public section

namespace Bolza.ThetaFamily.Symmetry.PeriodCharts

open scoped UpperHalfPlane
open Filter Set Topology
open HyperbolicPolygons.Hexagon HyperbolicPants.Gluing
open ThetaFamily.Double ThetaFamily.DoubleAtlasBall
open ThetaFamily.DoubleAtlasPieceChart ThetaFamily.DoubleAtlasPieceCriterion
open ThetaFamily.OrbitSurface.ConcreteAtlas
open ThetaFamily.Symmetry.ChainTransfer
open ThinPartUniformizingAction (nativeSL2)

variable {H : RightAngledHexagon} {t u : Fin 3 → ℝ}

/-- Pull a chart back through the identity on the four hexagon pieces.
Its coordinate formula on every piece stays the same. -/
private def pullbackPieceChart (f : Double H t ≃ₜ Double H u)
    (hf : ∀ b p, f (incl H t b p) = incl H u b p) (B : PieceChart H u) :
    PieceChart H t where
  dom := f ⁻¹' B.dom
  coord := fun x => B.coord ⟨f x.val, x.property⟩
  isOpen_dom := B.isOpen_dom.preimage f.continuous
  isOpenEmbedding_coord := by
    let g : ↥(f ⁻¹' B.dom) → B.dom := fun x => ⟨f x.val, x.property⟩
    change IsOpenEmbedding (B.coord ∘ g)
    apply B.isOpenEmbedding_coord.comp
    apply IsOpenEmbedding.of_comp _ B.isOpen_dom.isOpenEmbedding_subtypeVal
    exact f.isOpenEmbedding.comp (B.isOpen_dom.preimage f.continuous).isOpenEmbedding_subtypeVal
  pieces := by
    intro b c
    obtain ⟨a, ha⟩ := B.pieces b c
    refine ⟨a, fun q hq => ?_⟩
    have hEq := hf b (pieceInclusion H c q)
    have hB : incl H u b (pieceInclusion H c q) ∈ B.dom :=
      hEq ▸ (show f (incl H t b (pieceInclusion H c q)) ∈ B.dom from hq)
    have hsub : (⟨f (incl H t b (pieceInclusion H c q)), hq⟩ : B.dom) =
        ⟨incl H u b (pieceInclusion H c q), hB⟩ := Subtype.ext hEq
    change B.coord _ = _
    rw [hsub]
    exact ha q hB

/-- At cuffs and seam feet as well as on interiors, the pulled-back chart
is a concrete piece chart, so the checked positive transition applies. -/
theorem locallyChartIsometric_of_incl (f : Double H t ≃ₜ Double H u)
    (hf : ∀ b p, f (incl H t b p) = incl H u b p) :
    LocallyChartIsometric (pieceAtlas H t) (pieceAtlas H u) f := by
  intro x
  obtain ⟨A, hA⟩ := pieceCharts_cover H t x
  obtain ⟨B, hB⟩ := pieceCharts_cover H u (f x)
  let C := pullbackPieceChart f hf B
  have hxC : x ∈ C.dom := hB
  obtain ⟨a, ha⟩ := pieceChart_compat A C x hA hxC
  refine ⟨A, B, nativeSL2 a, hA, hB, ?_⟩
  filter_upwards [ha, C.isOpen_dom.mem_nhds hxC] with y hy hyC
  have hyB : f y ∈ B.dom := hyC
  change chartTotal B (f y) = nativeSL2 a (chartTotal A y)
  calc
    _ = B.coord ⟨f y, hyB⟩ := chartTotal_on B hyB
    _ = C.coord ⟨y, hyC⟩ := rfl
    _ = chartTotal C y := (chartTotal_on C hyC).symm
    _ = _ := hy

end Bolza.ThetaFamily.Symmetry.PeriodCharts
