/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutIndexedDouble
public import Bolza.TorusTwoHoledCutFaceOrbits
public import Bolza.TorusTwoHoledCutVertexOrbits

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledCutRotationFromSlots

open PaperSkeleton.Model PaperSkeleton.Geodesics
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutIndexedMesh
open TorusTwoHoledCutIndexedDouble TorusTwoHoledCutCappedParity
open TorusTwoHoledCutOrientedSlots TorusTwoHoledCutFaceOrbits TorusTwoHoledCutVertexOrbits

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {A : Collars c}
variable {D : Core A} {k : Fin D.count}

/-- The remaining geometry is the orientation agreement across edges
and the complete walk around each vertex link. Both use the same edge
darts and triangle labels as the realized mesh. -/
def OrientedLinks (T : RealizedPiece D k) (O : OrientedSlots T.mesh) : Prop :=
  (∀ p, tail O (edgeReversal T.e p) = tail O (faceNext O p)) ∧
  ∀ p q, tail O p = tail O q → (faceNext O * edgeReversal T.e).SameCycle p q

/-- Construct the checked parity input from oriented slots and the
geometric link conditions. The successor and both orbit counts are derived. -/
def cappedRotation (T : RealizedPiece D k) (O : OrientedSlots T.mesh)
    (H : OrientedLinks T O) : CappedRotation T.mesh where
  slot := O.slot
  slotEdge := O.slotEdge
  facePositive := O.facePositive
  capPositive := O.capPositive
  faceNext := faceNext O
  nextSlot := next_slot O
  tail := tail O
  tailSlot := fun _ => rfl
  reverseHead := H.1
  vertexLink := fun p q => ⟨tail_eq_of_sameCycle O H.1, H.2 p q⟩
  faceOrbits := face_orbit_count O
  vertexOrbits := vertex_orbit_count T O H.1 H.2

/-- The earlier rotation atom reduces to orienting the actual sides
and checking the local edge and vertex-link conditions. -/
theorem cutRotationData_of_upstream
    (h : ∀ {S : GenusTwo} {c : Fin n → SimpleGeodesic S.val} {A : Collars c}
      {D : Core A} {k : Fin D.count} (T : RealizedPiece D k),
      ∃ O : OrientedSlots T.mesh, OrientedLinks T O) :
    CutRotationData n := by
  intro S c A D k T
  obtain ⟨O, hO⟩ := h T
  exact ⟨cappedRotation T O hO⟩

end Bolza.TorusTwoHoledCutRotationFromSlots
