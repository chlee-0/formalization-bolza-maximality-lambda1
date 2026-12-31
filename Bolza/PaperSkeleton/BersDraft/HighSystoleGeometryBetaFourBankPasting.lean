/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaMeshSewing
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsArcAttachment
import Bolza.CutMeshPlanarNormalClosedPatchPasting

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankPasting

open Set Function Topology Model Geodesics
open CutMeshDualTree CutMeshEqualityPantsDisk CutMeshEqualityPantsZip
open CutMeshEqualityPantsArcAttachment (Disk)
open CutMeshPlanarNormalClosedPatchPasting
open TorusTwoHoledCutMeshCore HighSystoleGeometryBetaMeshSewing

variable {S : GenusTwo} {c₀ α : SimpleGeodesic S.val}
variable {D : Pieces c₀ α} {k : Fin D.count}

/-- Paste the closed source patches and descend through the exact
sewing fibres. The resulting embedding has exactly the union of
the patch ranges. -/
theorem exists_embedding_of_patch_fibres {ι Z : Type} [Finite ι] [TopologicalSpace Z]
    [T2Space Z] (T : PieceMesh D k) {removed : Finset (Fin T.e)}
    (tree : DualTree T.mesh Finset.univ removed) (E : TreeCut T.cells removed ≃ₜ Disk)
    (P : ι → Set Disk) (hP : ∀ i, IsClosed (P i)) (hcover : (⋃ i, P i) = univ)
    (f : ∀ i, P i → Z) (hf : ∀ i, Continuous (f i))
    (hpair : ∀ i j (x : P i) (y : P j), f i x = f j y ↔
      Quot.mk (forestIdentification T.cells removed) (E.symm x.val) =
        Quot.mk (forestIdentification T.cells removed) (E.symm y.val)) :
    ∃ F : ForestZip T.cells removed → Z, IsEmbedding F ∧ range F = ⋃ i, range (f i) := by
  have hagree (i j : ι) (x : Disk) (hi : x ∈ P i) (hj : x ∈ P j) :
      f i ⟨x, hi⟩ = f j ⟨x, hj⟩ := (hpair i j ⟨x, hi⟩ ⟨x, hj⟩).mpr rfl
  obtain ⟨g, hg, htrace⟩ := exists_closed_patch_paste P hP f hf hagree
  have hmem (x : Disk) : x ∈ ⋃ i, P i := by rw [hcover]; exact mem_univ _
  let G (x : TreeCut T.cells removed) := g ⟨E x, hmem (E x)⟩
  have hG : Continuous G := hg.comp (E.continuous.subtype_mk _)
  have hread (x : TreeCut T.cells removed) (i : ι) (hi : E x ∈ P i) :
      G x = f i ⟨E x, hi⟩ := htrace i ⟨E x, hi⟩
  let Q := Quot.mk (forestIdentification T.cells removed)
  have hquot (x y : TreeCut T.cells removed) : G x = G y ↔ Q x = Q y := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hmem (E x))
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hmem (E y))
    rw [hread x i hi, hread y j hj, hpair i j ⟨E x, hi⟩ ⟨E y, hj⟩,
      E.symm_apply_apply, E.symm_apply_apply]
  let F : ForestZip T.cells removed → Z :=
    Quot.lift G (fun x y h => (hquot x y).mpr (Quot.sound h))
  have hF : Continuous F := continuous_quot_lift _ hG
  have hi : Injective F := by
    intro x y
    refine Quot.inductionOn x (fun u => ?_)
    exact Quot.inductionOn y (fun v h => (hquot u v).mp h)
  obtain ⟨H, _⟩ := exists_sewn_bank_homeomorph T tree
  letI compactPiece : CompactSpace (D.piece k) :=
    isCompact_iff_compactSpace.mp (D.pieceCompact k)
  letI compactZip : CompactSpace (ForestZip T.cells removed) := H.symm.compactSpace
  refine ⟨F, (hF.isClosedEmbedding hi).isEmbedding, ?_⟩
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨u, rfl⟩ := Quot.exists_rep x
    obtain ⟨i, hu⟩ := mem_iUnion.mp (hmem (E u))
    exact mem_iUnion.mpr ⟨i, ⟨⟨E u, hu⟩, (hread u i hu).symm⟩⟩
  · intro hz
    obtain ⟨i, x, rfl⟩ := mem_iUnion.mp hz
    obtain ⟨u, hu⟩ := E.surjective x.val
    have hu' : E u ∈ P i := hu.symm ▸ x.property
    refine ⟨Q u, (hread u i hu').trans ?_⟩
    exact congrArg (f i) (Subtype.ext hu)

end Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankPasting
