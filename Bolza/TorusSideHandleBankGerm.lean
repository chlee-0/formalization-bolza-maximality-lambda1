/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusSideHandleBankReadout
public import Bolza.TorusSideHandleBankSlotCount

@[expose] public section
set_option autoImplicit false

namespace Bolza.TorusSideHandleBankGerm

open Set Filter Topology PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft.CutTopologyCuffCylinder (Radial)
open PaperSkeleton.BersDraft.CutTopologyHalfPatches (signedValue)
open PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshBase
open PaperSkeleton.BersDraft.CutTopologyTriangleProjection
open PaperSkeleton.BersDraft.CutMeshExistSlotHeight
open PaperSkeleton.BersDraft.CutMeshExistSlotHalves
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutIndexedBands TorusTwoHoledCutSignedExtension
open TorusSideHandleAffineCompression TorusSideHandleBankReadout TorusSideHandleBankSlotCount
open TorusSideHandleClosedReadout TorusSideHandleClosedLabels TorusSideHandleClosedIncidence
open TorusSideHandleIndexedSlotDevelopment TorusSideHandleRadialCollapse
open ThinPartNativeHalfspaces (coordinates)
open scoped UpperHalfPlane

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {A : Collars c} {D : Core A}
variable {k : Fin D.count} {f : ℕ}

/-- The one-slot test now uses only the native signed half-plane of the
cuff at the lifted edge. The cut neighborhood follows from the actual
collar formula. -/
theorem indexed_bank_slot_count_of_native_half (G : Fin f → C(FaceDomain, D.piece k))
    (hi : ∀ j, Function.Injective (G j)) (P : Fin f → TrianglePatch X)
    (F : C(X.carrier, X.carrier))
    (hTube : ∀ (i : Fin n) (u : Radial × UnitAddCircle),
      F (ambientChart A i u) = ambientChart A i (collapseRadius u.1, u.2))
    (hF : ExtendsInverseCompression D k (F.comp ⟨Subtype.val, continuous_subtypeVal⟩))
    (hface : ∀ j, AffineFaceCompression D k (P j) (G j))
    (hff : Pairwise fun j l => Disjoint (G j '' positiveWeights) (G l '' positiveWeights))
    (a : Fin (Nat.card (EdgeLabel G))) {s : EdgeDomain} (hs : s ∈ positiveWeights)
    (q : Fin n × Bool) (hq : (edgeMap G a s).val ∈ bank A q) (b : Bool)
    (hside : ∀ᶠ u in 𝓝 (liftedEdge G P a s),
      ∀ h : X.projection u ∈ A.tube q.1,
      0 ≤ signedValue q.2 (radius A q.1 ⟨X.projection u, h⟩) →
        u ∈ closedHalf (edgeHeight (liftedEdge G P a (Convexity.StdSimplex.single 0))
          (liftedEdge G P a (Convexity.StdSimplex.single 1)) ∘ coordinates) b) :
    Nat.card (↥(edgeSlots (faceEdge G) a)) = 1 := by
  obtain ⟨V, hV, hz, hnear⟩ := exists_bank_readout_neighborhood F hTube q hq
  apply indexed_bank_slot_count G hi P (F.comp ⟨Subtype.val, continuous_subtypeVal⟩)
    hF hface hff a hs (V := (Subtype.val : D.piece k → X.carrier) ⁻¹' V)
    (hV.preimage continuous_subtypeVal) hz b
  filter_upwards [hside] with u hu z hz' he
  obtain ⟨ht, hsign⟩ := hnear z.val hz'
  change F z.val = X.projection u at he
  have ht' : X.projection u ∈ A.tube q.1 := he ▸ ht
  have he' : (⟨F z.val, ht⟩ : A.tube q.1) = ⟨X.projection u, ht'⟩ := Subtype.ext he
  exact hu ht' (he' ▸ hsign)

end Bolza.TorusSideHandleBankGerm
