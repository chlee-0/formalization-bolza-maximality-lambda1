/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutPolygonSigns
public import Bolza.TorusTwoHoledCutCompatibleCore
import Bolza.PaperSkeleton.BersDraft.CutTopologyDenseGluing
import Mathlib.Tactic.NormNum
import Bolza.ThinPartNativeHalfspaces

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledCutClosedPolygon

open Set Topology PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft
open CutTopologyCellRegions CutTopologyPolygonInteriorDomain CutTopologyDenseGluing
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutIndexedBands TorusTwoHoledCutCompressionFormula
open TorusTwoHoledCutSignedExtension TorusTwoHoledCutCompatibleCore
open TorusTwoHoledCutMarkedClipping TorusTwoHoledCutPolygonSigns
open ThinPartNativeHalfspaces (coordinates)
open scoped UpperHalfPlane

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {o : ℍ} {A : Collars c}
variable {P : MarkedClipping c o} {R : regions P.axes o}

theorem interior_off_cuff (P : MarkedClipping c o) (R : regions P.axes o)
    (p : interiorDomain P.axes o (P.center R).val) :
    polygonProjection p.val ∈ clearAt A 0 := by
  have h := polygonProjection_mem_complement (A := P.axes) (P.center R).property.1 p
  change polygonProjection p.val ∈ (⋃ i, range ((c ∘ P.index) i).path)ᶜ at h
  rwa [clearAt_zero A, ← cuff_trace_eq P]

private def interiorMap (F : Compression A) (P : MarkedClipping c o) (R : regions P.axes o)
    (p : interiorDomain P.axes o (P.center R).val) : X.carrier :=
  (F.map ⟨polygonProjection p.val, interior_off_cuff (A := A) P R p⟩).val

private def offPatch (F : Compression A) (P : MarkedClipping c o) (R : regions P.axes o) :
    ExtensionPatch (interiorMap F P R) where
  domain := polygonProjection ⁻¹' clearAt A 0
  open_domain := (clearAt_open A (by norm_num : (0 : ℝ) < 2)).preimage polygonProjection_continuous
  map := fun p => (F.map ⟨polygonProjection p.val, p.property⟩).val
  continuous_map := continuous_subtypeVal.comp (F.map.continuous.comp
    ((polygonProjection_continuous.comp continuous_subtypeVal).subtype_mk _))
  agrees _ _ := rfl

private def signedPatch (F : Compression A) (Q : SignedPatch A P R) :
    ExtensionPatch (interiorMap F P R) where
  domain := Q.domain
  open_domain := Q.open_domain
  map := fun p => extendSigned A Q.cuff Q.sign ⟨polygonProjection p.val, Q.inTube p⟩
  continuous_map := (extendSigned_continuous A Q.cuff Q.sign).comp
    ((polygonProjection_continuous.comp continuous_subtypeVal).subtype_mk _)
  agrees p hp := (extendSigned_agrees F Q.cuff Q.sign ⟨polygonProjection p.val, Q.inTube p⟩
    (interior_off_cuff (A := A) P R ⟨p.val, hp⟩) (Q.nonnegative p)).symm

/-- The closed polygon map respects the physical collar compression,
including both signs at the cut boundary. -/
structure ClosedPolygon (F : Compression A) (P : MarkedClipping c o) (R : regions P.axes o) where
  map : C(Polygon P R, X.carrier)
  offCuff : ∀ (p : Polygon P R) (hp : polygonProjection p ∈ clearAt A 0),
    map p = (F.map ⟨polygonProjection p, hp⟩).val
  onPatch : ∀ (Q : SignedPatch A P R) (p : Q.domain),
    map p.val = extendSigned A Q.cuff Q.sign ⟨polygonProjection p.val, Q.inTube p⟩

theorem exists_closed_polygon (F : Compression A) (P : MarkedClipping c o) (R : regions P.axes o) :
    Nonempty (ClosedPolygon F P R) := by
  classical
  have hcover (p : Polygon P R) : ∃ Q : ExtensionPatch (interiorMap F P R), p ∈ Q.domain := by
    by_cases hp : polygonProjection p ∈ clearAt A 0
    · exact ⟨offPatch F P R, hp⟩
    · rw [clearAt_zero A] at hp
      have h : polygonProjection p ∈ ⋃ i, range (c i).path := Classical.byContradiction hp
      obtain ⟨i, hi⟩ := mem_iUnion.mp h
      have ht : polygonProjection p ∈ A.tube i := by
        rw [← A.centerTrace i] at hi
        obtain ⟨θ, hθ⟩ := hi
        rw [← hθ]
        exact (A.chart i (CutTopologyCuffCylinder.center, θ)).property
      obtain ⟨Q, _, hQ⟩ := exists_signed_patch A i P R p ht
      exact ⟨signedPatch F Q, hQ⟩
  obtain ⟨G, hG, hpatch⟩ := exists_extension (interiorDomain_dense (P.center R).property.2) hcover
  exact ⟨⟨⟨G, hG⟩, fun p hp => hpatch (offPatch F P R) ⟨p, hp⟩,
    fun Q p => hpatch (signedPatch F Q) p⟩⟩

theorem closed_polygon_at_bank {F : Compression A} (G : ClosedPolygon F P R)
    (Q : SignedPatch A P R) (p : Q.domain) (h : polygonProjection p.val ∈ range (c Q.cuff).path) :
    G.map p.val ∈ bank A (Q.cuff, Q.sign) := by
  rw [G.onPatch Q p]
  exact extendSigned_mem_bank A Q.cuff Q.sign _ h

/-- The whole closed polygon lies in the same compact piece as its
projected interior. -/
theorem closed_polygon_in_piece (C : CompatibleCore A) (G : ClosedPolygon C.compression P R)
    (k : Fin C.core.count)
    (hside : ∀ u : ℍ, coordinates u ∈ interior R.val → X.projection u ∈ C.core.side k) :
    ∀ p : Polygon P R, G.map p ∈ C.core.piece k := by
  intro p
  apply closure_minimal _ (C.core.pieceCompact k).isClosed
    (image_closure_subset_closure_image G.map.continuous
      (mem_image_of_mem G.map (interiorDomain_dense (P.center R).property.2 p)))
  rintro _ ⟨q, hq, rfl⟩
  have hu : coordinates (polygonLift q) ∈ interior R.val := by
    rw [coordinates_polygonLift q, ← P.region_eq R]
    exact hq
  have hs : polygonProjection q ∈ C.core.side k := hside _ hu
  have hc : polygonProjection q ∈ clearAt A 0 := interior_off_cuff (A := A) P R ⟨q, hq⟩
  have he : G.map q = (C.core.compress k ⟨polygonProjection q, hs⟩).val :=
    (G.offCuff q hc).trans (C.restriction k ⟨polygonProjection q, hs⟩ hc).symm
  rw [he]
  exact interior_subset (C.core.compress k ⟨polygonProjection q, hs⟩).property

/-- Identifications on the complement are exactly the original quotient
identifications. This uses the same compression for all polygons. -/
theorem closed_polygon_eq_iff_off_cuff {F : Compression A} {S : regions P.axes o}
    (G : ClosedPolygon F P R) (H : ClosedPolygon F P S)
    (p : Polygon P R) (q : Polygon P S)
    (hp : polygonProjection p ∈ clearAt A 0) (hq : polygonProjection q ∈ clearAt A 0) :
    G.map p = H.map q ↔ polygonProjection p = polygonProjection q := by
  rw [G.offCuff p hp, H.offCuff q hq]
  exact ⟨fun h => congrArg Subtype.val (F.map.injective (Subtype.ext h)),
    fun h => congrArg (fun x : clearAt A 0 => (F.map x).val) (Subtype.ext h)⟩

/-- On a fixed signed bank, equal projected points have equal closed
polygon values. -/
theorem closed_polygon_identify_patch {F : Compression A} {S : regions P.axes o}
    (G : ClosedPolygon F P R) (H : ClosedPolygon F P S)
    (Q : SignedPatch A P R) (W : SignedPatch A P S)
    (p : Q.domain) (q : W.domain) (hi : Q.cuff = W.cuff) (hb : Q.sign = W.sign)
    (h : polygonProjection p.val = polygonProjection q.val) :
    G.map p.val = H.map q.val := by
  rw [G.onPatch Q p, H.onPatch W q]
  have he (i j : Fin n) (b d : Bool) (ei : i = j) (eb : b = d)
      (u : polygonProjection p.val ∈ A.tube i) (v : polygonProjection q.val ∈ A.tube j) :
      extendSigned A i b ⟨polygonProjection p.val, u⟩ =
        extendSigned A j d ⟨polygonProjection q.val, v⟩ := by
    subst j
    subst d
    exact congrArg (extendSigned A i b) (Subtype.ext h)
  exact he _ _ _ _ hi hb (Q.inTube p) (W.inTube q)

end Bolza.TorusTwoHoledCutClosedPolygon
