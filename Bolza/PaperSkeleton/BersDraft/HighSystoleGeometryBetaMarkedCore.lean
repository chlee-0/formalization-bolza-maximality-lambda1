/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaPartitionReadout
public import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaSingleDoublePiece
public import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaClosedCollar
public import Bolza.TorusTwoHoledCutFourBankComparison
import Mathlib.Tactic.FinCases
import Lean.Elab.Tactic.Omega

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaMarkedCore

open Set PaperSkeleton.Model PaperSkeleton.Geodesics
open TorusTwoHoledGeomMinimum (fourHoledRegion alphaFamily)
open TorusTwoHoledCutModelBoundary (modelBank)
open TorusTwoHoledCutMeshCore TorusTwoHoledCutFourBankComparison
open TorusTwoHoledCutMeshEuler (TwoCutMeshData)
open TorusTwoHoledCutIndexedBands
open HighSystoleGeometryBetaPartitionReadout HighSystoleGeometryBetaClosedCollar
open HighSystoleGeometryBetaSingleDoublePiece

variable {S : GenusTwo} {c₀ α : SimpleGeodesic S.val}

private def cuffPair (c₀ α : SimpleGeodesic S.val) : Fin 2 → SimpleGeodesic S.val := ![c₀, α]

private theorem pair_trace (i : Fin 2) :
    range ((cuffPair c₀ α) i).path = TorusTwoHoledCutPieces.trace c₀ α i := by
  fin_cases i <;> rfl

private theorem pair_union :
    (⋃ i, range ((cuffPair c₀ α) i).path) = range c₀.path ∪ range α.path := by
  ext x
  constructor
  · intro hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr hi
  · rintro (h | h)
    · exact mem_iUnion.mpr ⟨0, h⟩
    · exact mem_iUnion.mpr ⟨1, h⟩

private def indexedCollars (B : TorusTwoHoledCutPieces.TwoCollars c₀ α) :
    TorusTwoHoledCutIndexedCore.Collars (cuffPair c₀ α) :=
  ⟨B.tube, B.chart, B.openTube, B.disjointTube, fun i => (B.centerTrace i).trans (pair_trace i).symm⟩

private theorem bank_image_under_inverse {D : Pieces c₀ α} {k : Fin D.count}
    (E : D.piece k ≃ₜ fourHoledRegion) (F : C(S.val.carrier, S.val.carrier))
    {B : Set S.val.carrier} {K : Set fourHoledRegion} (hB : B ⊆ D.piece k)
    (hK : E '' ((Subtype.val : D.piece k → S.val.carrier) ⁻¹' B) = K) :
    (fun z : fourHoledRegion => F (E.symm z).val) '' K = F '' B := by
  rw [← hK]
  ext x
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, h⟩
    change F (E.symm (E w)).val = x at h
    rw [E.symm_apply_apply] at h
    exact ⟨w.val, hw, h⟩
  · rintro ⟨x, hx, rfl⟩
    let w : D.piece k := ⟨x, hB hx⟩
    refine ⟨E w, ⟨w, hx, rfl⟩, ?_⟩
    exact congrArg (fun u : D.piece k => F u.val) (E.symm_apply_apply w)

/-- A comparison of the sole compact piece with its four labelled
model banks gives the actual regluing map of the planar partition. -/
theorem exists_readout_of_bank_comparison {D : Pieces c₀ α} {k : Fin D.count}
    (T : PieceMesh D k) (hcount : D.count = 1)
    (E : D.piece k ≃ₜ fourHoledRegion)
    (label : Fin (TorusTwoHoledCutPieces.boundaryCount D.incident k) ≃ Fin 4)
    (hbank : ∀ i, E '' ((Subtype.val : D.piece k → S.val.carrier) ⁻¹'
        TorusTwoHoledCutPieces.bank D.collars (T.cuffLabel i).val) =
      modelBank (label i)) :
    Nonempty (MarkedFourBankReadout c₀ α) := by
  let A := indexedCollars D.collars
  have hpiece : D.piece k = TorusTwoHoledCutIndexedCore.truncatedCore A :=
    piece_eq_core D hcount k
  have h₀ : clearAt A 0 = (range c₀.path ∪ range α.path)ᶜ := by
    rw [clearAt_zero A, pair_union]
  have h₁ : clearAt A 1 = interior (D.piece k) :=
    (clearAt_one A).trans (congrArg interior hpiece.symm)
  obtain ⟨C, F, hf, hfBank⟩ := exists_collapse_with_bank_images A
  let J := (interiorHomeomorph T E label hbank).symm
  let G := (Homeomorph.setCongr h₁.symm).trans (C.symm.trans (Homeomorph.setCongr h₀))
  let project : C(fourHoledRegion, S.val.carrier) :=
    F.comp ⟨fun z => (E.symm z).val, continuous_subtypeVal.comp E.symm.continuous⟩
  let signed : (Fin 2 × Bool) ≃ {q : Fin 2 × Bool // D.incident q = k} :=
    { toFun := fun q => ⟨q, Fin.ext (by
        have hq := (D.incident q).isLt
        have hk := k.isLt
        omega)⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun q => Subtype.ext rfl }
  let L := signed.trans (T.cuffLabel.symm.trans label)
  refine ⟨⟨project, J.trans G, ?_, L, ?_⟩⟩
  · intro y
    exact hf (Homeomorph.setCongr h₁.symm (J y))
  · intro i d
    let q : Fin 2 × Bool := (i, d)
    let j := T.cuffLabel.symm (signed q)
    have he : T.cuffLabel j = signed q := T.cuffLabel.apply_symm_apply _
    have hval : (T.cuffLabel j).val = q := by
      change (T.cuffLabel j).val = (signed q).val
      exact congrArg (fun z : {q : Fin 2 × Bool // D.incident q = k} => z.val) he
    have hm : E '' ((Subtype.val : D.piece k → S.val.carrier) ⁻¹'
        TorusTwoHoledCutPieces.bank D.collars q) = modelBank (L q) := by
      change _ = modelBank (label j)
      simpa only [hval] using hbank j
    have hs : TorusTwoHoledCutPieces.bank D.collars q ⊆ D.piece k := by
      rw [hpiece]
      exact bank_subset_core A q
    change (fun z : fourHoledRegion => F (E.symm z).val) '' modelBank (L q) =
      TorusTwoHoledCutPieces.trace c₀ α i
    rw [bank_image_under_inverse E F hs hm]
    exact (hfBank q).trans (pair_trace i)

/-- The recorded four-bank mesh comparison supplies the marked
regluing of the connected double cut. -/
theorem exists_marked_readout_of_mesh (hmesh : TwoCutMeshData) (hcomparison : FourBankComparison)
    (hd : α ∈ alphaFamily c₀)
    (hc : IsPreconnected (range c₀.path ∪ range α.path)ᶜ) :
    Nonempty (MarkedFourBankReadout c₀ α) := by
  classical
  obtain ⟨D, hD⟩ := hmesh S c₀ α hd
  choose T hEven using hD
  let k := D.incident (0, false)
  obtain ⟨hb, removed, htree, hforest⟩ := four_bank_forest_of_connected D T hEven hc k
  obtain ⟨E, label, hbank⟩ := hcomparison (T k) htree hforest hb
  exact exists_readout_of_bank_comparison (T k) (count_one_of_connected D hc) E label hbank

end Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaMarkedCore
