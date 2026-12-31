/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutNumberedBankContainment

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledCutSignedSlotContact

open Set Topology Convexity PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft.CutMeshCellRealization
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutCompatibleCore TorusTwoHoledCutMarkedClipping
open TorusTwoHoledCutLabelledFan TorusTwoHoledCutCoherentFaces TorusTwoHoledCutSimplexLabels
open TorusTwoHoledCutNumberedLeafReadout TorusTwoHoledCutNumberedBankContainment
open TorusTwoHoledCutPhysicalReadout TorusTwoHoledCutBankCoordinates
open TorusSideHandleClosedReadout TorusSideHandleAffineSlots TorusSideHandleAffineCompression
open TorusSideHandleClosedCorners (patchCorner)
open scoped UpperHalfPlane

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {A : Collars c}
variable {o : ℍ} {P : MarkedClipping c o} {d : ℕ} {C : CompatibleCore A}
variable {L : ClosedFaces C P d} {k : Fin C.core.count}

private theorem eq_of_same_bank_readout (F : C((C.core.piece k), X.carrier))
    (hBank : ∀ (q : Fin n × Bool) (θ : UnitAddCircle) (y : C.core.piece k),
      y.val = bankPoint A q θ → F y = cuffPoint A q.1 θ)
    (q : Fin n × Bool) {u v : C.core.piece k}
    (hu : u.val ∈ bank A q) (hv : v.val ∈ bank A q) (he : F u = F v) : u = v := by
  obtain ⟨θ, hθ⟩ := hu
  obtain ⟨φ, hφ⟩ := hv
  have ha := cuffPoint_injective A q.1
    ((hBank q θ u hθ.symm).symm.trans (he.trans (hBank q φ v hφ.symm)))
  subst φ
  exact Subtype.ext (hθ.symm.trans hφ)

private theorem eq_of_interior_readout (F : C((C.core.piece k), X.carrier))
    (hF : ExtendsInverseCompression C.core k F) {u v : C.core.piece k}
    (hu : u.val ∈ interior (C.core.piece k)) (hv : v.val ∈ interior (C.core.piece k))
    (he : F u = F v) : u = v := by
  let a : interior (C.core.piece k) := ⟨u.val, hu⟩
  let b : interior (C.core.piece k) := ⟨v.val, hv⟩
  have hr := (hF a).symm.trans (he.trans (hF b))
  have hab := (C.core.compress k).symm.injective (Subtype.ext hr)
  apply Subtype.ext
  change a.val = b.val
  exact congrArg (fun z : interior (C.core.piece k) => z.val) hab

private theorem sideSlot_interior_of_contact (H : Coherence L) (q : SideFace L k) (a : Fin 3)
    {s : EdgeDomain} (hs : s ∈ positiveWeights)
    (hm : (sideMap L k q (StdSimplex.map (sideCorner a) s)).val ∈ interior (C.core.piece k))
    (t : EdgeDomain) (ht : t ∈ positiveWeights) :
    (sideMap L k q (StdSimplex.map (sideCorner a) t)).val ∈ interior (C.core.piece k) := by
  by_contra hn
  let y := sideMap L k q (StdSimplex.map (sideCorner a) t)
  have hb : y.val ∈ C.core.piece k \ interior (C.core.piece k) := ⟨y.property, hn⟩
  rw [C.core.pieceBoundary k] at hb
  obtain ⟨i, hi⟩ := mem_iUnion.mp hb
  have hbank := sideSlot_stays_in_bank H q a i.val ht hi s hs
  have hboundary : (sideMap L k q (StdSimplex.map (sideCorner a) s)).val ∈
      C.core.piece k \ interior (C.core.piece k) := by
    rw [C.core.pieceBoundary k]
    exact mem_iUnion.mpr ⟨i, hbank⟩
  exact hboundary.2 hm

/-- Once two open slots meet in the compact cut, an equality of
projected points on them respects the signed cut. -/
theorem sideSlots_eq_of_projected_contact (H : Coherence L) (q r : SideFace L k) (a b : Fin 3)
    {s t : EdgeDomain} (hs : s ∈ positiveWeights) (ht : t ∈ positiveWeights)
    (he : sideMap L k q (StdSimplex.map (sideCorner a) s) =
      sideMap L k r (StdSimplex.map (sideCorner b) t))
    {u v : EdgeDomain} (hu : u ∈ positiveWeights) (hv : v ∈ positiveWeights)
    (hp : X.projection (nativeSlot (L.patch q.val) a u) =
      X.projection (nativeSlot (L.patch r.val) b v)) :
    sideMap L k q (StdSimplex.map (sideCorner a) u) =
      sideMap L k r (StdSimplex.map (sideCorner b) v) := by
  obtain ⟨F, hF, hBank⟩ := exists_physical_readout C k
  let x := sideMap L k q (StdSimplex.map (sideCorner a) s)
  let y := sideMap L k r (StdSimplex.map (sideCorner b) t)
  have hxy : x = y := he
  let z := sideMap L k q (StdSimplex.map (sideCorner a) u)
  let w := sideMap L k r (StdSimplex.map (sideCorner b) v)
  have hzw : F z = F w :=
    (sideMap_readout H q F hF (StdSimplex.map (sideCorner a) u)).trans
      (hp.trans (sideMap_readout H r F hF (StdSimplex.map (sideCorner b) v)).symm)
  by_cases hi : x.val ∈ interior (C.core.piece k)
  · have hj : y.val ∈ interior (C.core.piece k) := by rwa [← hxy]
    exact eq_of_interior_readout F hF (sideSlot_interior_of_contact H q a hs hi u hu)
      (sideSlot_interior_of_contact H r b ht hj v hv) hzw
  · have hb : x.val ∈ C.core.piece k \ interior (C.core.piece k) := ⟨x.property, hi⟩
    rw [C.core.pieceBoundary k] at hb
    obtain ⟨i, hx⟩ := mem_iUnion.mp hb
    have hy : y.val ∈ bank A i.val := by rwa [← hxy]
    exact eq_of_same_bank_readout F hBank i.val (sideSlot_stays_in_bank H q a i.val hs hx u hu)
      (sideSlot_stays_in_bank H r b i.val ht hy v hv) hzw

theorem edge_contact_of_projected_open_slots (H : Coherence L) {m : ℕ}
    (E : Fin m ≃ SideFace L k) (p r : Slot m)
    (hmeet : (openEdge (fun j => sideMap L k (E j)) p ∩
      openEdge (fun j => sideMap L k (E j)) r).Nonempty)
    (hproj : X.projection '' (nativeSlot (L.patch (E p.1).val) p.2 '' positiveWeights) =
      X.projection '' (nativeSlot (L.patch (E r.1).val) r.2 '' positiveWeights)) :
    openEdge (fun j => sideMap L k (E j)) p = openEdge (fun j => sideMap L k (E j)) r := by
  obtain ⟨x, ⟨s, hs, hxs⟩, ⟨t, ht, hxt⟩⟩ := hmeet
  have he : slotMap (fun j => sideMap L k (E j)) p s =
      slotMap (fun j => sideMap L k (E j)) r t := hxs.trans hxt.symm
  apply le_antisymm
  · rintro _ ⟨u, hu, rfl⟩
    obtain ⟨_, ⟨v, hv, rfl⟩, hvu⟩ := hproj.le ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨v, hv, (sideSlots_eq_of_projected_contact H (E p.1) (E r.1) p.2 r.2
      hs ht he hu hv hvu.symm).symm⟩
  · rintro _ ⟨v, hv, rfl⟩
    obtain ⟨_, ⟨u, hu, rfl⟩, huv⟩ := hproj.symm.le ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨u, hu, sideSlots_eq_of_projected_contact H (E p.1) (E r.1) p.2 r.2
      hs ht he hu hv huv⟩

/-- A compact corner contact with an open edge would produce a native
projected vertex in the projected open slot. -/
theorem projected_corner_contact (H : Coherence L) {m : ℕ} (E : Fin m ≃ SideFace L k)
    (p r : Slot m) (h : cornerImage (fun j => sideMap L k (E j)) p ∈
      openEdge (fun j => sideMap L k (E j)) r) :
    X.projection (patchCorner (L.patch (E p.1).val) p.2) ∈
      X.projection '' (nativeSlot (L.patch (E r.1).val) r.2 '' positiveWeights) := by
  obtain ⟨t, ht, he⟩ := h
  obtain ⟨F, hF, _⟩ := exists_physical_readout C k
  have hl := sideMap_readout H (E r.1) F hF (StdSimplex.map (sideCorner r.2) t)
  have hr := sideMap_readout H (E p.1) F hF (StdSimplex.single p.2)
  rw [patchParam_single] at hr
  exact ⟨nativeSlot (L.patch (E r.1).val) r.2 t, ⟨t, ht, rfl⟩,
    hl.symm.trans ((congrArg F he).trans hr)⟩

end Bolza.TorusTwoHoledCutSignedSlotContact
