/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.Dumbbell.PieceChart
import Bolza.ThetaFamily.DoubleAtlasOverlapDisk

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.ThetaFamily.Dumbbell.Compatibility

open scoped UpperHalfPlane MatrixGroups
open Set Topology Filter
open PaperSkeleton.Theta (Lengths Triple)
open ThetaFamily.Dumbbell.Cuffs ThetaFamily.Dumbbell.Quotient ThetaFamily.Dumbbell.PieceChart
open ThetaFamily.DoubleAtlasBall ThetaFamily.DoubleAtlasOverlapDisk
open ThinPartUniformizingAction (nativeSL2)

variable {l : Lengths} {t : Triple} {frame : PieceFrame}

private theorem overlap_has_candidates (A B : PieceChart l t frame) :
    ∃ a : Bool × Bool × Bool × Bool → SL(2, ℝ), ∀ z : ↥(A.dom ∩ B.dom), ∃ k,
      B.coord ⟨z.val, z.property.2⟩ = nativeSL2 (a k) (A.coord ⟨z.val, z.property.1⟩) := by
  choose a ha using A.pieces
  choose b hb using B.pieces
  refine ⟨fun k => b k.1 k.2.1 k.2.2.2 * (a k.1 k.2.1 k.2.2.1)⁻¹, fun z => ?_⟩
  obtain ⟨outer, inner, q, he⟩ := piece_representative z.val
  have hA : incl l t outer (pieceInclusion (hexagon l outer) inner q) ∈ A.dom :=
    he.symm ▸ z.property.1
  have hB : incl l t outer (pieceInclusion (hexagon l outer) inner q) ∈ B.dom :=
    he.symm ▸ z.property.2
  obtain ⟨i, hi⟩ := ha outer inner q hA
  obtain ⟨j, hj⟩ := hb outer inner q hB
  have eA : (⟨z.val, z.property.1⟩ : A.dom) =
      ⟨incl l t outer (pieceInclusion (hexagon l outer) inner q), hA⟩ := Subtype.ext he.symm
  have eB : (⟨z.val, z.property.2⟩ : B.dom) =
      ⟨incl l t outer (pieceInclusion (hexagon l outer) inner q), hB⟩ := Subtype.ext he.symm
  refine ⟨(outer, inner, i, j), ?_⟩
  change B.coord _ = nativeSL2 (b outer inner j * (a outer inner i)⁻¹) (A.coord _)
  rw [eA, eB, hi, hj, nativeSL2.map_mul, IsometryEquiv.mul_apply, nativeSL2.map_inv,
    IsometryEquiv.inv_apply_self]

/-- Any two of the piece charts with the same reference frames have a
transition germ in the positive Möbius group. -/
theorem pieceChart_compat (A B : PieceChart l t frame) (x : Dumbbell l t)
    (hxA : x ∈ A.dom) (hxB : x ∈ B.dom) :
    ∃ a : SL(2, ℝ), ∀ᶠ y in 𝓝 x, chartTotal B y = nativeSL2 a (chartTotal A y) := by
  let U := A.dom ∩ B.dom
  let f : U → ℍ := fun z => A.coord ⟨z.val, z.property.1⟩
  let g : U → ℍ := fun z => B.coord ⟨z.val, z.property.2⟩
  have hsub : IsOpenEmbedding (fun z : U => (⟨z.val, z.property.1⟩ : A.dom)) :=
    IsOpenEmbedding.of_comp _ A.isOpen_dom.isOpenEmbedding_subtypeVal
      (A.isOpen_dom.inter B.isOpen_dom).isOpenEmbedding_subtypeVal
  have hf : IsOpenEmbedding f := A.isOpenEmbedding_coord.comp hsub
  have hg : Continuous g := B.isOpenEmbedding_coord.continuous.comp
    (continuous_subtypeVal.subtype_mk (fun z : U => z.property.2))
  obtain ⟨a, ha⟩ := overlap_has_candidates A B
  let xU : U := ⟨x, hxA, hxB⟩
  obtain ⟨k, hk⟩ := finite_motion_germ hf hg a ha xU
  refine ⟨k, ?_⟩
  have he : IsOpenEmbedding (Subtype.val : U → Dumbbell l t) :=
    (A.isOpen_dom.inter B.isOpen_dom).isOpenEmbedding_subtypeVal
  change ∀ᶠ y in 𝓝 ((Subtype.val : U → Dumbbell l t) xU),
    chartTotal B y = nativeSL2 k (chartTotal A y)
  rw [← he.map_nhds_eq xU]
  change ∀ᶠ z : U in 𝓝 xU, chartTotal B z.val = nativeSL2 k (chartTotal A z.val)
  exact hk.mono (fun z hz => by
    rw [chartTotal_on B z.property.2, chartTotal_on A z.property.1]
    exact hz)

end Bolza.ThetaFamily.Dumbbell.Compatibility
