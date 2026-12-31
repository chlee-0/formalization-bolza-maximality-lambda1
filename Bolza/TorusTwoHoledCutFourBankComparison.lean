/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutModelBoundary
public import Bolza.TorusTwoHoledCutMeshForest
import Bolza.TorusTwoHoledCutFourHoled

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledCutFourBankComparison

open Set Topology
open PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshDualTree
open PaperSkeleton.BersDraft.CutMeshEqualityPantsForest
open PaperSkeleton.BersDraft.CutTopologyCoreEuler (eulerCount)
open TorusTwoHoledGeomMinimum TorusTwoHoledCutPieces TorusTwoHoledCutEuler
open TorusTwoHoledCutMeshCore TorusTwoHoledCutMeshEuler TorusTwoHoledCutMeshForest
open TorusTwoHoledCutModelBoundary (modelBank not_mem_interior_iff_mem_bank)

variable {S : GenusTwo} {c₀ α : SimpleGeodesic S.val}

/-- The remaining planar normalization on the realized four-bank mesh.
The matching of the four circles retains the actual signed cuff labels.
-/
def FourBankComparison : Prop :=
  ∀ {S : GenusTwo} {c₀ α : SimpleGeodesic S.val}
    {D : Pieces c₀ α} {k : Fin D.count} (T : PieceMesh D k)
    {removed : Finset (Fin T.e)},
    DualTree T.mesh Finset.univ removed →
    (primal T.mesh.ends (forestEdges T.mesh removed)).IsAcyclic →
    boundaryCount D.incident k = 4 →
    ∃ (E : D.piece k ≃ₜ fourHoledRegion) (label : Fin (boundaryCount D.incident k) ≃ Fin 4),
      ∀ i, E '' ((Subtype.val : D.piece k → S.val.carrier) ⁻¹'
        bank D.collars (T.cuffLabel i).val) = modelBank (label i)

private theorem mem_boundary_iff {D : Pieces c₀ α} {k : Fin D.count}
    (T : PieceMesh D k) (x : D.piece k) :
    x.val ∉ interior (D.piece k) ↔
      ∃ i, x.val ∈ bank D.collars (T.cuffLabel i).val := by
  constructor
  · intro h
    have hx : x.val ∈ D.piece k \ interior (D.piece k) := ⟨x.property, h⟩
    rw [D.pieceBoundary] at hx
    obtain ⟨q, hq⟩ := mem_iUnion.mp hx
    obtain ⟨i, rfl⟩ := T.cuffLabel.surjective q
    exact ⟨i, hq⟩
  · rintro ⟨i, hi⟩
    have hx : x.val ∈ D.piece k \ interior (D.piece k) := by
      rw [D.pieceBoundary]
      exact mem_iUnion.mpr ⟨T.cuffLabel i, hi⟩
    exact hx.2

/-- A comparison that matches all four banks also matches their complementary
interiors in the two compact pieces. -/
theorem map_interior_iff {D : Pieces c₀ α} {k : Fin D.count}
    (T : PieceMesh D k) (E : D.piece k ≃ₜ fourHoledRegion)
    (label : Fin (boundaryCount D.incident k) ≃ Fin 4)
    (hbank : ∀ i, E '' ((Subtype.val : D.piece k → S.val.carrier) ⁻¹'
        bank D.collars (T.cuffLabel i).val) = modelBank (label i))
    (x : D.piece k) :
    (E x).val ∈ interior fourHoledRegion ↔ x.val ∈ interior (D.piece k) := by
  have hn : (E x).val ∉ interior fourHoledRegion ↔ x.val ∉ interior (D.piece k) := by
    rw [not_mem_interior_iff_mem_bank, mem_boundary_iff T]
    constructor
    · rintro ⟨j, hj⟩
      obtain ⟨i, rfl⟩ := label.surjective j
      rw [← hbank i] at hj
      obtain ⟨y, hy, hyx⟩ := hj
      obtain rfl := E.injective hyx
      exact ⟨i, hy⟩
    · rintro ⟨i, hi⟩
      refine ⟨label i, ?_⟩
      rw [← hbank i]
      exact ⟨x, hi, rfl⟩
  exact ⟨fun h => Classical.byContradiction fun hc => hn.mpr hc h,
    fun h => Classical.byContradiction fun hc => hn.mp hc h⟩

/-- A compact comparison carrying each signed bank to its indicated
circle restricts to the open interiors. -/
def interiorHomeomorph {D : Pieces c₀ α} {k : Fin D.count}
    (T : PieceMesh D k) (E : D.piece k ≃ₜ fourHoledRegion)
    (label : Fin (boundaryCount D.incident k) ≃ Fin 4)
    (hbank : ∀ i, E '' ((Subtype.val : D.piece k → S.val.carrier) ⁻¹'
        bank D.collars (T.cuffLabel i).val) = modelBank (label i)) :
    ↥(interior (D.piece k)) ≃ₜ ↥(interior fourHoledRegion) := by
  have h := map_interior_iff T E label hbank
  exact {
    toFun := fun x => ⟨E (inclusion interior_subset x), (h _).mpr x.property⟩
    invFun := fun y => ⟨E.symm (inclusion interior_subset y),
      (h _).mp (by rw [E.apply_symm_apply]; exact y.property)⟩
    left_inv := fun x => Subtype.ext (congrArg (fun z : D.piece k => z.val)
      (E.symm_apply_apply (inclusion interior_subset x)))
    right_inv := fun y => Subtype.ext (congrArg (fun z : fourHoledRegion => z.val)
      (E.apply_symm_apply (inclusion interior_subset y)))
    continuous_toFun := (continuous_subtypeVal.comp
      (E.continuous.comp (continuous_inclusion interior_subset))).subtype_mk _
    continuous_invFun := (continuous_subtypeVal.comp
      (E.symm.continuous.comp (continuous_inclusion interior_subset))).subtype_mk _ }

/-- The compact normalization is used only on the sole, genus-zero
four-bank piece, and only for the forest from its actual dual tree. -/
theorem doubleCutFourHoled_of_upstream (hmesh : TwoCutMeshData)
    (hcomparison : FourBankComparison) : DoubleCutFourHoled := by
  classical
  intro S c₀ α h₀ hα hd
  obtain ⟨D, hD⟩ := hmesh S c₀ α hd
  choose T hEven using hD
  obtain ⟨k, hb, removed, htree, hforest⟩ := four_bank_forest D T hEven h₀ hα hd
  obtain ⟨E, label, hbank⟩ := hcomparison (T k) htree hforest hb
  let C := eulerPieces D T hEven
  have hcount := count_eq_one C h₀ hα hd
  have hside : D.side k = (range c₀.path ∪ range α.path)ᶜ := side_eq_complement C hcount k
  rw [← hside]
  exact ⟨(D.compress k).trans (interiorHomeomorph (T k) E label hbank)⟩

end Bolza.TorusTwoHoledCutFourBankComparison
