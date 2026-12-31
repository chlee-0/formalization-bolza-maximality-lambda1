/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusSideHandleFaceOpenness
public import Bolza.TorusTwoHoledCutNativeFanCoverage
import all Bolza.TorusSideHandlePatchDisjoint

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusSideHandleNativeFaceRange

open Set Topology MeasureTheory
open PaperSkeleton.Model PaperSkeleton.Geodesics PaperSkeleton.ClosedGeodesicsLoops
open PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutTopologyTriangleProjection
open ThinPartTriangleSquare (triangle_compact)
open TorusSideHandleFaceOpenness TorusSideHandlePatchDisjoint
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutIndexedMesh TorusTwoHoledCutNativeFanCoverage

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {A : Collars c}
variable {D : Core A} {k : Fin D.count}

/-- The original-side image of an open face is open. It is the
pullback of the open cell by the recorded homeomorphism. -/
theorem isOpen_pulled_face (T : RealizedPiece D k) (q : Fin T.f) :
    IsOpen (pullToSide D k (T.cells.faceMap q '' positiveWeights)) := by
  let I : interior (D.piece k) → D.piece k := fun u => ⟨u.val, interior_subset u.property⟩
  have hI : Continuous I := continuous_subtypeVal.subtype_mk _
  let W : Set (D.side k) := (I ∘ D.compress k) ⁻¹' (T.cells.faceMap q '' positiveWeights)
  have hW : IsOpen W := (isOpen_face_image T q).preimage (hI.comp (D.compress k).continuous)
  have hEq : pullToSide D k (T.cells.faceMap q '' positiveWeights) = (Subtype.val '' W) := by
    ext y
    constructor
    · rintro ⟨hy, z, hz, he⟩
      refine ⟨⟨y, hy⟩, ?_, rfl⟩
      have hz' : z = I (D.compress k ⟨y, hy⟩) := Subtype.ext he
      change I (D.compress k ⟨y, hy⟩) ∈ T.cells.faceMap q '' positiveWeights
      rw [← hz']
      exact hz
    · rintro ⟨⟨y, hy⟩, hz, rfl⟩
      exact ⟨hy, I (D.compress k ⟨y, hy⟩), hz, rfl⟩
  rw [hEq]
  exact (D.sideOpen k).isOpenEmbedding_subtypeVal.isOpenMap _ hW

theorem patch_face_closed (P : TrianglePatch X) : IsClosed P.face :=
  ((triangle_compact P.x P.p P.q).image (projection_continuous X)).isClosed

/-- Equality almost everywhere already forces pointwise containment
of the pulled open simplex in the closed native patch. A point outside
the patch would belong to a nonempty open set of zero native area. -/
theorem pulled_face_subset_patch (T : RealizedPiece D k) (q : Fin T.f) :
    pullToSide D k (T.cells.faceMap q '' positiveWeights) ⊆ (T.patch q).face := by
  let U := pullToSide D k (T.cells.faceMap q '' positiveWeights)
  let P := (T.patch q).face
  have hopen : IsOpen (U \ P) := (isOpen_pulled_face T q).sdiff (patch_face_closed (T.patch q))
  have hnull : PaperSkeleton.Model.volume X (U \ P) = 0 := by
    have h : ∀ᵐ y ∂(PaperSkeleton.Model.volume X), y ∉ U \ P := by
      filter_upwards [T.patchTrace q] with y hy
      exact fun ⟨hyU, hyP⟩ => hyP (hy.mpr hyU)
    simpa only [ae_iff, not_not, setOf_mem_eq] using h
  intro y hy
  by_contra hn
  have hpos := native_volume_open_pos X hopen ⟨y, hy, hn⟩
  rw [hnull] at hpos
  exact (lt_irrefl _) hpos

end Bolza.TorusSideHandleNativeFaceRange
