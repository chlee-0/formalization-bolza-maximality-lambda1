/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.MobiusAtlas
public import Bolza.ThetaFamily.DoubleAtlasPieceChart
public import Bolza.ThetaFamily.DoubleAtlasOverlapDisk

@[expose] public section
noncomputable section

namespace Bolza.ThetaFamily.DoubleAtlasPieceCriterion

open scoped UpperHalfPlane MatrixGroups
open Set Topology Filter
open HyperbolicPolygons.Hexagon HyperbolicPants.Gluing
open ThetaFamily.Double ThetaFamily.DoubleAtlasBall
open ThetaFamily.DoubleAtlasOverlapDisk ThetaFamily.DoubleAtlasPieceChart
open ThinPartUniformizingAction (nativeSL2)

variable {H : RightAngledHexagon} {t : Fin 3 → ℝ}

private theorem restrict_openEmbedding {X : Type*} [TopologicalSpace X]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) :
    IsOpenEmbedding (fun z : ↥(U ∩ V) => (⟨z.val, z.property.1⟩ : U)) := by
  apply IsOpenEmbedding.of_comp _ hU.isOpenEmbedding_subtypeVal
  exact (hU.inter hV).isOpenEmbedding_subtypeVal

private theorem double_piece_representative (x : Double H t) :
    ∃ (b c : Bool) (q : Piece H), incl H t b (pieceInclusion H c q) = x := by
  obtain ⟨⟨b, p⟩, rfl⟩ := (proj_quotient H t).surjective x
  have h : p ∈ range (left H) ∪ range (right H) := by rw [range_left_union_right]; exact mem_univ _
  rcases h with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · exact ⟨b, false, q, rfl⟩
  · exact ⟨b, true, q, rfl⟩

private theorem overlap_has_candidates (A B : PieceChart H t)
    (f : ↥(A.dom ∩ B.dom) → ℍ) (g : ↥(A.dom ∩ B.dom) → ℍ)
    (hf : ∀ z, f z = A.coord ⟨z.val, z.property.1⟩)
    (hg : ∀ z, g z = B.coord ⟨z.val, z.property.2⟩) :
    ∃ a : Bool × Bool → SL(2, ℝ), ∀ z, ∃ k, g z = nativeSL2 (a k) (f z) := by
  choose a ha using A.pieces
  choose b hb using B.pieces
  refine ⟨fun k => b k.1 k.2 * (a k.1 k.2)⁻¹, fun z => ?_⟩
  obtain ⟨outer, inner, q, he⟩ := double_piece_representative z.val
  have hA : incl H t outer (pieceInclusion H inner q) ∈ A.dom := he.symm ▸ z.property.1
  have hB : incl H t outer (pieceInclusion H inner q) ∈ B.dom := he.symm ▸ z.property.2
  have eA : (⟨z.val, z.property.1⟩ : A.dom) =
      ⟨incl H t outer (pieceInclusion H inner q), hA⟩ := Subtype.ext he.symm
  have eB : (⟨z.val, z.property.2⟩ : B.dom) =
      ⟨incl H t outer (pieceInclusion H inner q), hB⟩ := Subtype.ext he.symm
  refine ⟨(outer, inner), ?_⟩
  change g z = nativeSL2 (b outer inner * (a outer inner)⁻¹) (f z)
  rw [hf z, hg z, eA, eB, ha outer inner q hA, hb outer inner q hB,
    nativeSL2.map_mul, IsometryEquiv.mul_apply, nativeSL2.map_inv]
  rw [IsometryEquiv.inv_apply_self]

/-- Transition germs are positive even at a point with several active
pieces. On the overlap there are at most four ambient motion candidates. -/
theorem pieceChart_compat (A B : PieceChart H t) (x : Double H t)
    (hxA : x ∈ A.dom) (hxB : x ∈ B.dom) :
    ∃ a : SL(2, ℝ), ∀ᶠ y in 𝓝 x, chartTotal B y = nativeSL2 a (chartTotal A y) := by
  let U := A.dom ∩ B.dom
  let f : U → ℍ := fun z => A.coord ⟨z.val, z.property.1⟩
  let g : U → ℍ := fun z => B.coord ⟨z.val, z.property.2⟩
  have hf : IsOpenEmbedding f :=
    A.isOpenEmbedding_coord.comp (restrict_openEmbedding A.isOpen_dom B.isOpen_dom)
  have hg : Continuous g := B.isOpenEmbedding_coord.continuous.comp
    (continuous_subtypeVal.subtype_mk (fun z : U => z.property.2))
  obtain ⟨a, ha⟩ := overlap_has_candidates A B f g (fun _ => rfl) (fun _ => rfl)
  let xU : U := ⟨x, hxA, hxB⟩
  obtain ⟨k, hk⟩ := finite_motion_germ hf hg a ha xU
  refine ⟨k, ?_⟩
  have he : IsOpenEmbedding (Subtype.val : U → Double H t) :=
    (A.isOpen_dom.inter B.isOpen_dom).isOpenEmbedding_subtypeVal
  change ∀ᶠ y in 𝓝 ((Subtype.val : U → Double H t) xU),
    chartTotal B y = nativeSL2 k (chartTotal A y)
  rw [← he.map_nhds_eq xU]
  change ∀ᶠ z : U in 𝓝 xU, chartTotal B z.val = nativeSL2 k (chartTotal A z.val)
  exact hk.mono (fun z hz => by
    rw [chartTotal_on B z.property.2, chartTotal_on A z.property.1]
    exact hz)

/-- A covering family of the indicated concrete piece charts is a
positive Möbius atlas on the actual twisted double. -/
theorem mobiusAtlas_of_pieceCharts (H : RightAngledHexagon) (t : Fin 3 → ℝ)
    (hcover : ∀ x : Double H t, ∃ A : PieceChart H t, x ∈ A.dom) :
    Nonempty (MobiusAtlas.MobiusAtlas.{0, 0} (Double H t)) := by
  refine ⟨⟨PieceChart H t, PieceChart.dom, chartTotal, PieceChart.isOpen_dom, ?_, hcover,
    pieceChart_compat⟩⟩
  intro A
  have he : (fun x : A.dom => chartTotal A x.val) = A.coord :=
    funext fun x => chartTotal_on A x.property
  rw [he]
  exact A.isOpenEmbedding_coord

end Bolza.ThetaFamily.DoubleAtlasPieceCriterion
