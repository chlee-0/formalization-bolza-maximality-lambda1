/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledGeomClippedFaceSelection
public import Bolza.TorusTwoHoledGeomNumberedAffineFan
public import Bolza.TorusTwoHoledGeomAffineDoubleCut
public import Bolza.TorusTwoHoledGeomMinimum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledGeomClippedFanCompletion

open Set Topology MeasureTheory PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutTopologyTriangleProjection
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutIndexedCollars
open TorusTwoHoledCutMarkedClipping TorusTwoHoledCutCompatibleCore TorusTwoHoledCutFaceTracedFan
open TorusSideHandleClosedLabels TorusSideHandleClosedIncidence TorusSideHandleFanCorners
open TorusTwoHoledGeomMinimum TorusTwoHoledGeomAffineDoubleCut
open TorusTwoHoledGeomClippedFaceSelection TorusTwoHoledGeomClippedAffineFormula
open TorusTwoHoledGeomNumberedAffineFan
open scoped UpperHalfPlane BigOperators

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {A : Collars c}
variable {o : ℍ} {C : CompatibleCore A} {M : MarkedClipping c o} {d f : ℕ} {k : Fin C.core.count}

abbrev numberedLeafMap (S : ClippedFaceSelection C M d) (E : Fin f ≃ SideLeaf S k)
    (j : Fin f) : C(FaceDomain, C.core.piece k) := sideLeafMap S k (E j)

/-- Local mesh data on the actual numbered closed leaves. Closed
coverage, the positive face strata and the two graph connectivities
are consequences of the affine formulas. -/
structure ClippedSewing (S : ClippedFaceSelection C M d) (E : Fin f ≃ SideLeaf S k) where
  injective : ∀ q, Function.Injective (numberedLeafMap S E q)
  openSlotContact : ∀ p r,
    (openSlot (numberedLeafMap S E) p ∩ openSlot (numberedLeafMap S E) r).Nonempty →
      openSlot (numberedLeafMap S E) p = openSlot (numberedLeafMap S E) r
  vertexAvoidance : ∀ a b,
    vertexPoint (numberedLeafMap S E) a ∉ edgeMap (numberedLeafMap S E) b '' positiveWeights
  banks : NumberedBanks (numberedLeafMap S E)
  vertexAngle : ∀ a : Fin (Nat.card (VertexLabel (numberedLeafMap S E))),
    (∑ p ∈ (Finset.univ : Finset (Fin f × Fin 3)).filter
        (fun p => corner (numberedLeafMap S E) p.1 p.2 = a), (S.patch (E p.1).val).angle p.2) =
      if a ∈ Finset.univ.image
        (fun p : Σ i : Fin (boundaryCount C.core.incident k), Fin ((banks.cycle i).length + 1) =>
          (banks.cycle p.1).vertex p.2) then Real.pi else 2 * Real.pi

theorem affine_fan_of_clipped_sewing (S : ClippedFaceSelection C M d) (E : Fin f ≃ SideLeaf S k)
    (B : ClippedSewing S E) : ∃ F : FaceTracedFan C.core k, AffineFanCompression F := by
  let P (j : Fin f) := S.patch (E j).val
  let G := numberedLeafMap S E
  have h (j : Fin f) := side_leaf_affine_compression S k (E j)
  have hff : Pairwise fun q r => Disjoint (G q '' positiveWeights) (G r '' positiveWeights) :=
    numbered_clipped_open_faces_disjoint (fun j => (E j).val)
      (fun _ _ hqr => E.injective (Subtype.ext hqr)) P G
      (fun j => (S.ordered (E j).val).1) (fun j => (S.ordered (E j).val).2.1)
      (fun j => (S.ordered (E j).val).2.2) h
  exact exists_affine_fan_of_numbered_faces G P h B.injective
    (side_leaf_patches_cover S k E) B.openSlotContact B.vertexAvoidance B.banks hff B.vertexAngle

/-- The local contacts, bank cycles and corner stars on chosen actual
clipped leaves are the remaining two-cuff mesh input. -/
def TwoCuffClippedSewing : Prop :=
  ∀ (X : GenusTwo) (c : Fin 2 → SimpleGeodesic X.val)
    (hd : Pairwise fun i j => Disjoint (range (c i).path) (range (c j).path)),
    let A := (exists_collars c hd).some
    ∃ (o : ℍ) (C : CompatibleCore A) (M : MarkedClipping c o) (d : ℕ)
      (S : ClippedFaceSelection C M d), ∀ k, ∃ (f : ℕ) (E : Fin f ≃ SideLeaf S k),
        Nonempty (ClippedSewing S E)

theorem affineFansInCollars_of_clipped_sewing (h : TwoCuffClippedSewing) : AffineFansInCollars 2 := by
  intro X c hd
  obtain ⟨o, C, M, d, S, hS⟩ := h X c hd
  refine ⟨C.core, fun k => ?_⟩
  obtain ⟨f, E, ⟨B⟩⟩ := hS k
  exact affine_fan_of_clipped_sewing S E B

theorem doubleCutConnected_of_clipped_sewing (h : TwoCuffClippedSewing) : DoubleCutConnected :=
  doubleCutConnected_of_affine_fans (affineFansInCollars_of_clipped_sewing h)

end Bolza.TorusTwoHoledGeomClippedFanCompletion
