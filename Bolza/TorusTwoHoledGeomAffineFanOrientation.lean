/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusSideHandleFanCorners
public import Bolza.TorusSideHandleRealizedDevelopment
public import Bolza.TorusSideHandleTreeSigns
public import Bolza.TorusTwoHoledCutRotationFromSlots
import Bolza.TorusTwoHoledGeomVertexLinkOrbits
import Bolza.TorusTwoHoledGeomCutCapOrientation
import Bolza.TorusTwoHoledCutInteriorDartOrientation
import Bolza.TorusTwoHoledCutCappedSlotLabels
import Bolza.TorusTwoHoledCutIndexedSimplexCW

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledGeomAffineFanOrientation

open Set Topology PaperSkeleton.Model PaperSkeleton.Geodesics
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutIndexedMesh
open TorusTwoHoledCutIndexedFanRealization TorusTwoHoledCutFaceTracedFan
open TorusTwoHoledCutNativeFanRealization
open TorusTwoHoledCutCappedParity TorusTwoHoledCutOrientedSlots
open TorusTwoHoledCutRotationFromSlots TorusTwoHoledCutInteriorDartOrientation
open TorusTwoHoledCutCappedSlotLabels
open TorusSideHandleFanCorners TorusSideHandleClosedReadout TorusSideHandleClosedCorners
open TorusSideHandleTreeSigns TorusSideHandleRealizedDevelopment
open TorusTwoHoledGeomCutCapDarts TorusTwoHoledGeomCutCapOrientation
open TorusTwoHoledGeomVertexLinkOrbits

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {A : Collars c}
variable {D : Core A} {k : Fin D.count}

/-- The CW realization keeps the actual closed maps of the numbered fan. -/
abbrev realizeFan (B : FaceTracedFan D k) : RealizedPiece D k :=
  toRealizedPiece (toPieceFan (toNativeFan B))

/-- Ordered corner projections on the actual CW cells, including corners
of closed faces that meet the cuff banks. -/
theorem realized_fan_corner_readout (B : FaceTracedFan D k) (h : AffineFanCompression B)
    (F : C((D.piece k), X.carrier)) (hF : ExtendsInverseCompression D k F)
    (q : Fin (realizeFan B).f) (i : Fin 3) :
    F ((realizeFan B).cells.vertexPoint ((realizeFan B).mesh.corner q i)) =
      X.projection (patchCorner ((realizeFan B).patch q) i) :=
  faceTracedFan_corner_readout B h F hF q i

/-- On the realized affine fan the signs cancel at each interior edge. -/
theorem face_orientation_of_affine_fan (B : FaceTracedFan D k) (h : AffineFanCompression B) :
    ∃ sense : Fin (realizeFan B).f → ℤ, (∀ q, sense q ^ 2 = 1) ∧
      ∀ a ∉ (realizeFan B).mesh.boundaryEdges, CancelsAt (realizeFan B).cells sense a :=
  face_orientation (nativeFaceLifts_of_affine_fan B h)

/-- Use the signs and the checked vertex links on this same realization.
All caps retain the boundary cycles of the fan. -/
theorem capped_rotation_of_affine_fan (B : FaceTracedFan D k) (h : AffineFanCompression B) :
    Nonempty (CappedRotation (realizeFan B).mesh) := by
  let T := realizeFan B
  obtain ⟨sense, hsq, hpaired⟩ := face_orientation_of_affine_fan B h
  obtain ⟨E, hE⟩ := exists_labelled_slots T.mesh
  let O₀ : OrientedSlots T.mesh :=
    ⟨E, hE, fun q => if sense q = 1 then true else false, fun _ => false⟩
  let O := orientCaps O₀
  have hr₀ : ∀ p : Fin T.e × Bool, p.1 ∉ T.mesh.boundaryEdges →
      tail O₀ (edgeReversal T.e p) = head O₀ p :=
    reverseHead_of_paired_slots T.cells O₀ sense hsq (fun _ => rfl) hpaired
  have hrev : ∀ p, tail O (edgeReversal T.e p) = tail O (faceNext O p) :=
    orientCaps_reverseHead O₀ hr₀
  have hface : ∀ q, O.facePositive q = if sense q = 1 then true else false := fun _ => rfl
  refine ⟨cappedRotation T O ⟨hrev, ?_⟩⟩
  intro p q he
  exact vertex_links_of_indexed_faces T O sense hsq hface hpaired hrev he

end Bolza.TorusTwoHoledGeomAffineFanOrientation
