/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutTopologyCutCore
import Bolza.PaperSkeleton.BersDraft.CutTopologyCollarRegions
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutTopologyCutPieces

open Set Topology Model Geodesics CutTopologyCuffCylinder CutTopologyTruncation
open CutTopologyCollarRegions CutTopologyCutCore

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X} {A : CuffCollars c}

private def liftInterior (C : CutCore A) (k : Fin C.count) : Set (interior (truncatedCore A)) :=
  Subtype.val ⁻¹' C.interior k

private def liftSide (C : CutCore A) (k : Fin C.count) : Set (cuffComplement c) :=
  C.compression ⁻¹' liftInterior C k

/-- The labelled open pieces in the surface with the three cuffs removed. -/
@[no_expose] def side (C : CutCore A) (k : Fin C.count) : Set X.carrier :=
  Subtype.val '' liftSide C k

private theorem side_subset_complement (C : CutCore A) (k : Fin C.count) :
    side C k ⊆ cuffComplement c := by
  rintro _ ⟨x, _, rfl⟩
  exact x.property

private theorem cuffComplement_open (A : CuffCollars c) : IsOpen (cuffComplement c) := by
  change IsOpen ((⋃ i, range (c i).path)ᶜ : Set X.carrier)
  rw [← clearAt_zero A]
  exact clearAt_open A (by norm_num)

theorem side_open (C : CutCore A) (k : Fin C.count) : IsOpen (side C k) :=
  (cuffComplement_open A).isOpenMap_subtypeVal _
    (((C.interior_open k).preimage continuous_subtypeVal).preimage C.compression.continuous)

private def liftedHomeomorph {s t : Set X.carrier} (h : s ⊆ t) :
    ((Subtype.val : t → X.carrier) ⁻¹' s) ≃ₜ s where
  toFun x := ⟨x.val.val, x.property⟩
  invFun y := ⟨⟨y.val, h y.property⟩, y.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _

theorem side_homeomorph (C : CutCore A) (k : Fin C.count) :
    Nonempty (side C k ≃ₜ C.interior k) := by
  have hS : ((Subtype.val : cuffComplement c → X.carrier) ⁻¹' side C k) = liftSide C k := by
    rw [side, preimage_image_eq _ Subtype.val_injective]
  let e₀ := (liftedHomeomorph (side_subset_complement C k)).symm.trans (Homeomorph.setCongr hS)
  let e₁ : liftSide C k ≃ₜ liftInterior C k := C.compression.sets rfl
  let e₂ : liftInterior C k ≃ₜ C.interior k :=
    liftedHomeomorph (inter_subset_right : C.interior k ⊆ interior (truncatedCore A))
  exact ⟨e₀.trans (e₁.trans e₂)⟩

theorem side_connected (C : CutCore A) (k : Fin C.count) : IsConnected (side C k) := by
  obtain ⟨e⟩ := side_homeomorph C k
  letI interiorConnected : ConnectedSpace (C.interior k) :=
    isConnected_iff_connectedSpace.mp (C.interior_connected k)
  exact isConnected_iff_connectedSpace.mpr (e.symm.surjective.connectedSpace e.symm.continuous)

theorem side_disjoint (C : CutCore A) : Pairwise (fun k j => Disjoint (side C k) (side C j)) := by
  intro k j hkj
  apply Set.disjoint_left.mpr
  rintro x ⟨u, hu, hux⟩ ⟨v, hv, hvx⟩
  have huv : u = v := Subtype.ext (hux.trans hvx.symm)
  subst v
  have hku : (C.compression u).val ∈ C.interior k := hu
  have hju : (C.compression u).val ∈ C.interior j := hv
  exact Set.disjoint_left.mp (C.piece_disjoint hkj) hku.1 hju.1

theorem side_union (C : CutCore A) : (⋃ k, side C k) = cuffComplement c := by
  refine Set.Subset.antisymm (iUnion_subset (side_subset_complement C)) ?_
  intro x hx
  let u : cuffComplement c := ⟨x, hx⟩
  have hcore : (C.compression u).val ∈ truncatedCore A := interior_subset (C.compression u).property
  obtain ⟨k, hk⟩ := mem_iUnion.mp (C.piece_union.symm.subset hcore)
  exact mem_iUnion.mpr ⟨k, u, ⟨hk, (C.compression u).property⟩, rfl⟩

end Bolza.PaperSkeleton.BersDraft.CutTopologyCutPieces
