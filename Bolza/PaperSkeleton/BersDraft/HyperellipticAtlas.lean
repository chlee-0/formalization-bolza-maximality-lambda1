/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HyperellipticSewing
public import Bolza.ThetaFamily.Dumbbell.PantsIntrinsic
public import Bolza.ThetaFamily.Symmetry.ChainTransfer
import Bolza.ThetaFamily.Symmetry.MotionGerm

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticAtlas

open scoped UpperHalfPlane MatrixGroups ENNReal
open Set Filter Topology
open PaperSkeleton.Model
open PaperSkeleton.Theta (Lengths Triple)
open ThetaFamily.DoubleAtlasBall (pieceInclusion)
open ThetaFamily.Dumbbell.Cuffs ThetaFamily.Dumbbell.Quotient
open ThetaFamily.Dumbbell.FullAtlas ThetaFamily.Dumbbell.PieceChart
open ThetaFamily.Dumbbell.Surface ThetaFamily.Dumbbell.PantsIntrinsic
open ThetaFamily.AtlasMetric.ChainDistance (chainDist)
open ThetaFamily.Symmetry.ChainTransfer
open ThetaFamily.Symmetry.MotionGerm (finite_isometry_germ)
open ThinPartUniformizingAction (nativeSL2)
open HyperellipticHexagon HyperellipticPants HyperellipticSewing

variable {l : Lengths} {t : Triple}

private theorem chart_candidates {frame : PieceFrame}
    (A B : PieceChart l t frame) (S : ∀ b, HexagonReflection (hexagon l b)) :
    ∃ M : Bool × Bool × Bool × Bool → ℍ ≃ᵢ ℍ,
      ∀ x (hx : x ∈ A.dom) (hy : sewnReflection S t x ∈ B.dom),
        ∃ k, B.coord ⟨sewnReflection S t x, hy⟩ = M k (A.coord ⟨x, hx⟩) := by
  choose a ha using A.pieces
  choose d hd using B.pieces
  let M : Bool × Bool × Bool × Bool → ℍ ≃ᵢ ℍ := fun (b, c, i, j) =>
    (nativeSL2 (a b c i)).symm.trans
      ((frame b c).symm.trans
        ((S b).ambient.trans ((frame b (!c)).trans (nativeSL2 (d b (!c) j)))))
  refine ⟨M, fun x hx hy => ?_⟩
  obtain ⟨b, c, p, rfl⟩ := piece_representative x
  have h := sewnReflection_piece S t b c p
  have hB : incl l t b (pieceInclusion (hexagon l b) (!c) (pieceReflection (S b) p)) ∈ B.dom :=
    h ▸ hy
  have he : (⟨sewnReflection S t (incl l t b (pieceInclusion (hexagon l b) c p)), hy⟩ : B.dom) =
      ⟨incl l t b (pieceInclusion (hexagon l b) (!c) (pieceReflection (S b) p)), hB⟩ := Subtype.ext h
  obtain ⟨i, hi⟩ := ha b c p hx
  obtain ⟨j, hj⟩ := hd b (!c) (pieceReflection (S b) p) hB
  refine ⟨(b, c, i, j), ?_⟩
  rw [he, hj, hi]
  change nativeSL2 (d b (!c) j) (frame b (!c) ((S b).ambient p.val)) = _
  simp only [M, IsometryEquiv.trans_apply, IsometryEquiv.symm_apply_apply]

/-- The finitely many branch formulas in the existing off-cuff and cuff
charts give a single isometry germ at every point of the model. -/
theorem locallyChartIsometric_sewnReflection (S : ∀ b, HexagonReflection (hexagon l b))
    (t : Triple) : LocallyChartIsometric (dumbbellAtlas l t) (dumbbellAtlas l t)
      (sewnReflection S t) := by
  let F := sewnReflection S t
  intro x
  obtain ⟨A, hA⟩ := pieceCharts_cover l t x
  obtain ⟨B, hB⟩ := pieceCharts_cover l t (F x)
  let U := A.dom ∩ F ⁻¹' B.dom
  let f : U → ℍ := fun z => A.coord ⟨z.val, z.property.1⟩
  let g : U → ℍ := fun z => B.coord ⟨F z.val, z.property.2⟩
  have hU : IsOpen U := A.isOpen_dom.inter (B.isOpen_dom.preimage F.continuous)
  have hval : IsOpenEmbedding (Subtype.val : U → Dumbbell l t) := hU.isOpenEmbedding_subtypeVal
  have hf : IsOpenEmbedding f := by
    let lift : U → A.dom := fun z => ⟨z.val, z.property.1⟩
    change IsOpenEmbedding (A.coord ∘ lift)
    exact A.isOpenEmbedding_coord.comp
      (IsOpenEmbedding.of_comp lift A.isOpen_dom.isOpenEmbedding_subtypeVal hval)
  have hg : IsOpenEmbedding g := by
    let lift : U → B.dom := fun z => ⟨F z.val, z.property.2⟩
    change IsOpenEmbedding (B.coord ∘ lift)
    exact B.isOpenEmbedding_coord.comp
      (IsOpenEmbedding.of_comp lift B.isOpen_dom.isOpenEmbedding_subtypeVal
        (F.isOpenEmbedding.comp hval))
  obtain ⟨M, hM⟩ := chart_candidates A B S
  let xU : U := ⟨x, hA, hB⟩
  obtain ⟨k, hk⟩ := finite_isometry_germ hf hg M (fun z => hM z.val z.property.1 z.property.2) xU
  refine ⟨A, B, M k, hA, hB, ?_⟩
  change ∀ᶠ y in 𝓝 ((Subtype.val : U → Dumbbell l t) xU),
    chartTotal B (F y) = M k (chartTotal A y)
  rw [← hval.map_nhds_eq xU]
  change ∀ᶠ z : U in 𝓝 xU, chartTotal B (F z.val) = M k (chartTotal A z.val)
  exact hk.mono fun z hz => by
    rw [chartTotal_on B z.property.2, chartTotal_on A z.property.1]
    exact hz

/-- Conjugate the sewn involution by the model's own atlas homeomorphism. -/
def surfaceReflection (S : ∀ b, HexagonReflection (hexagon l b)) (t : Triple) :
    (dumbbellSurface l t).carrier ≃ₜ (dumbbellSurface l t).carrier :=
  (dumbbellHomeomorph l t).trans ((sewnReflection S t).trans (dumbbellHomeomorph l t).symm)

theorem surfaceReflection_isometry (S : ∀ b, HexagonReflection (hexagon l b)) (t : Triple) :
    @Isometry (dumbbellSurface l t).carrier (dumbbellSurface l t).carrier
      (intrinsicPseudoMetric (dumbbellSurface l t)) (intrinsicPseudoMetric (dumbbellSurface l t))
      (surfaceReflection S t) := by
  intro x y
  let F := surfaceReflection S t
  change @edist _ (intrinsicPseudoMetric (dumbbellSurface l t)).toEDist (F x) (F y) =
    @edist _ (intrinsicPseudoMetric (dumbbellSurface l t)).toEDist x y
  rw [dumbbell_intrinsic_eq, dumbbell_intrinsic_eq]
  simp only [F, surfaceReflection, Homeomorph.trans_apply, Homeomorph.apply_symm_apply]
  rw [chainDist_eq (sewnReflection S t) (locallyChartIsometric_sewnReflection S t)]

end Bolza.PaperSkeleton.BersDraft.HyperellipticAtlas
