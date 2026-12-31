/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.Symmetry.ChainTransfer
public import Bolza.ThetaFamily.Symmetry.PantsCongruence
public import Bolza.ThetaFamily.OrbitSurface.ConcreteAtlas
import Bolza.ThetaFamily.Symmetry.MotionGerm
import all Bolza.ThetaFamily.DoubleAtlasPieceCriterion

@[expose] public section
noncomputable section

namespace Bolza.ThetaFamily.Symmetry.SignedCharts

open scoped UpperHalfPlane MatrixGroups
open Set Filter Topology
open HyperbolicPolygons.Hexagon HyperbolicPants.Gluing
open ThetaFamily.Double ThetaFamily.DoubleAtlasBall
open ThetaFamily.DoubleAtlasPieceChart ThetaFamily.DoubleAtlasPieceCriterion
open ThetaFamily.OrbitSurface.ConcreteAtlas
open ThetaFamily.Symmetry.ChainTransfer
open ThetaFamily.Symmetry.PantsCongruence (sheet)
open ThetaFamily.Symmetry.MotionGerm (finite_isometry_germ)
open ThinPartUniformizingAction (nativeSL2)

variable {H K : RightAngledHexagon} {t u : Fin 3 → ℝ}

private theorem piece_candidates (A : PieceChart H t) (B : PieceChart K u)
    (F : Double H t ≃ₜ Double K u) (flip : Bool) (m : ℍ ≃ᵢ ℍ) (E : Piece H ≃ᵢ Piece K)
    (hE : ∀ p, (E p).val = m p.val)
    (hF : ∀ b c p, F (incl H t b (pieceInclusion H c p)) =
      incl K u b (pieceInclusion K (sheet flip c) (E p))) :
    ∃ M : Bool × Bool → ℍ ≃ᵢ ℍ,
      ∀ x (hx : x ∈ A.dom) (hy : F x ∈ B.dom),
        ∃ i, B.coord ⟨F x, hy⟩ = M i (A.coord ⟨x, hx⟩) := by
  choose a ha using A.pieces
  choose b hb using B.pieces
  let M (k : Bool × Bool) :=
    (nativeSL2 (a k.1 k.2)).symm.trans
      ((pieceOrientation k.2).symm.trans
        (m.trans ((pieceOrientation (sheet flip k.2)).trans (nativeSL2 (b k.1 (sheet flip k.2))))))
  refine ⟨M, fun x hx hy => ?_⟩
  obtain ⟨outer, inner, p, rfl⟩ := double_piece_representative x
  have h := hF outer inner p
  have hB : incl K u outer (pieceInclusion K (sheet flip inner) (E p)) ∈ B.dom := h ▸ hy
  have he : (⟨F (incl H t outer (pieceInclusion H inner p)), hy⟩ : B.dom) =
      ⟨incl K u outer (pieceInclusion K (sheet flip inner) (E p)), hB⟩ := Subtype.ext h
  refine ⟨(outer, inner), ?_⟩
  rw [he, hb outer (sheet flip inner) (E p) hB, ha outer inner p hx, hE p]
  simp only [M, IsometryEquiv.trans_apply, IsometryEquiv.symm_apply_apply]

/-- The four ambient piece laws give a hyperbolic isometry in local
coordinates, including at the seams and cuff feet. -/
theorem locallyChartIsometric_of_pieces
    (F : Double H t ≃ₜ Double K u) (flip : Bool) (m : ℍ ≃ᵢ ℍ) (E : Piece H ≃ᵢ Piece K)
    (hE : ∀ p, (E p).val = m p.val)
    (hF : ∀ b c p, F (incl H t b (pieceInclusion H c p)) =
      incl K u b (pieceInclusion K (sheet flip c) (E p))) :
    LocallyChartIsometric (pieceAtlas H t) (pieceAtlas K u) F := by
  intro x
  obtain ⟨A, hA⟩ := pieceCharts_cover H t x
  obtain ⟨B, hB⟩ := pieceCharts_cover K u (F x)
  let U := A.dom ∩ F ⁻¹' B.dom
  let f : U → ℍ := fun z => A.coord ⟨z.val, z.property.1⟩
  let g : U → ℍ := fun z => B.coord ⟨F z.val, z.property.2⟩
  have hU : IsOpen U := A.isOpen_dom.inter (B.isOpen_dom.preimage F.continuous)
  have hval : IsOpenEmbedding (Subtype.val : U → Double H t) := hU.isOpenEmbedding_subtypeVal
  have hf : IsOpenEmbedding f := A.isOpenEmbedding_coord.comp
    (restrict_openEmbedding A.isOpen_dom (B.isOpen_dom.preimage F.continuous))
  have hg : IsOpenEmbedding g := by
    let lift : U → B.dom := fun z => ⟨F z.val, z.property.2⟩
    change IsOpenEmbedding (B.coord ∘ lift)
    apply B.isOpenEmbedding_coord.comp
    apply IsOpenEmbedding.of_comp _ B.isOpen_dom.isOpenEmbedding_subtypeVal
    exact F.isOpenEmbedding.comp hval
  obtain ⟨M, hM⟩ := piece_candidates A B F flip m E hE hF
  let xU : U := ⟨x, hA, hB⟩
  obtain ⟨i, hi⟩ := finite_isometry_germ hf hg M (fun z => hM z.val z.property.1 z.property.2) xU
  refine ⟨A, B, M i, hA, hB, ?_⟩
  change ∀ᶠ y in 𝓝 ((Subtype.val : U → Double H t) xU),
    chartTotal B (F y) = M i (chartTotal A y)
  rw [← hval.map_nhds_eq xU]
  change ∀ᶠ z : U in 𝓝 xU, chartTotal B (F z.val) = M i (chartTotal A z.val)
  exact hi.mono (fun z hz => by
    rw [chartTotal_on B z.property.2, chartTotal_on A z.property.1]
    exact hz)

end Bolza.ThetaFamily.Symmetry.SignedCharts
