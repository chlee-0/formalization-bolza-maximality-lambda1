/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusSideHandleAffinePatchTrace
public import Bolza.TorusSideHandleIndexedConnectivity
public import Bolza.ThinPartFanTriangles
import all Bolza.TorusTwoHoledCutPullToSideTopology
import Bolza.PaperSkeleton.MetricPants.LiftedSides
import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsTriangleCoordinates
import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsSimplexSides

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledGeomAffineFaceStrata

open Set Topology Filter PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft.CutMeshCellRealization PaperSkeleton.BersDraft.CutMeshBase
open PaperSkeleton.BersDraft.CutTopologyTriangleProjection
open PaperSkeleton.BersDraft.CutMeshEqualityPantsTriangleCoordinates (positiveWeights_dense)
open PaperSkeleton.BersDraft.CutMeshEqualityPantsSimplexSides
open PaperSkeleton.MetricPants.LiftedSides (projection_open)
open ThinPartFanTriangles (triangle)
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutPullToSideTopology
open TorusSideHandleAffineCompression TorusSideHandleAffinePatchTrace
open TorusSideHandleClosedLabels TorusSideHandleIndexedConnectivity

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {A : Collars c}
variable {D : Core A} {k : Fin D.count} {f : ℕ}

theorem affine_face_mem_interior (P : TrianglePatch X) (G : C(FaceDomain, D.piece k))
    (h : AffineFaceCompression D k P G) {t : FaceDomain} (ht : t ∈ positiveWeights) :
    (G t).val ∈ interior (D.piece k) := by
  obtain ⟨hy, he⟩ := h t ht
  rw [← he]
  exact (D.compress k ⟨_, hy⟩).property

/-- The open affine face is open in the actual compact piece. -/
theorem affine_face_image_open (P : TrianglePatch X) (G : C(FaceDomain, D.piece k))
    (h : AffineFaceCompression D k P G) : IsOpen (G '' positiveWeights) := by
  let U := X.projection '' interior (triangle P.x P.p P.q)
  let V : Set (D.side k) := Subtype.val ⁻¹' U
  have hU : IsOpen U := (projection_open X) _ isOpen_interior
  have hopen : IsOpen V :=
    hU.preimage (continuous_subtypeVal : Continuous (Subtype.val : D.side k → X.carrier))
  have hV : V = embedInterior D k ⁻¹' (G '' positiveWeights) := by
    have he := pullToSide_eq_projected_interior P G h
    rw [pullToSide_eq_image] at he
    change (Subtype.val : D.side k → X.carrier) ⁻¹' U =
      embedInterior D k ⁻¹' (G '' positiveWeights)
    dsimp only [U]
    rw [← he, preimage_image_eq _ Subtype.val_injective]
  have him : G '' positiveWeights ⊆ range (embedInterior D k) := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨hy, he⟩ := h t ht
    exact ⟨⟨_, hy⟩, Subtype.ext he⟩
  have he : embedInterior D k '' V = G '' positiveWeights := by
    rw [hV, image_preimage_eq_of_subset him]
  rw [← he]
  exact embedInterior_isOpenMap D k _ hopen

/-- Disjoint projected native interiors give disjoint compressed open
faces, using the pointwise formulas on the same labels. -/
theorem affine_face_images_disjoint (G : Fin f → C(FaceDomain, D.piece k))
    (P : Fin f → TrianglePatch X) (h : ∀ q, AffineFaceCompression D k (P q) (G q))
    (hd : Pairwise fun q r : Fin f =>
      Disjoint (X.projection '' interior (triangle (P q).x (P q).p (P q).q))
        (X.projection '' interior (triangle (P r).x (P r).p (P r).q))) :
    Pairwise fun q r => Disjoint (G q '' positiveWeights) (G r '' positiveWeights) := by
  intro q r hqr
  apply disjoint_left.mpr
  rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, he⟩
  obtain ⟨hys, hes⟩ := h q s hs
  obtain ⟨hyt, het⟩ := h r t ht
  have hcomp : D.compress k ⟨X.projection (patchParam (P q) s), hys⟩ =
      D.compress k ⟨X.projection (patchParam (P r) t), hyt⟩ :=
    Subtype.ext (hes.trans ((congrArg Subtype.val he).symm.trans het.symm))
  have hp : X.projection (patchParam (P q) s) = X.projection (patchParam (P r) t) :=
    congrArg Subtype.val ((D.compress k).injective hcomp)
  apply disjoint_left.mp (hd hqr)
  · exact ⟨patchParam (P q) s, (patchParam_positive_image (P q)).le ⟨s, hs, rfl⟩, rfl⟩
  · exact ⟨patchParam (P r) t, (patchParam_positive_image (P r)).le ⟨t, ht, rfl⟩, hp.symm⟩

/-- The open faces avoid all closed slots. For a different face this
follows from its dense open simplex, and within the same face from the
injectivity of the closed simplex map. -/
theorem affine_faces_avoid_closed_slots (G : Fin f → C(FaceDomain, D.piece k))
    (P : Fin f → TrianglePatch X) (h : ∀ q, AffineFaceCompression D k (P q) (G q))
    (hinj : ∀ q, Function.Injective (G q))
    (hff : Pairwise fun q r => Disjoint (G q '' positiveWeights) (G r '' positiveWeights))
    (q : Fin f) (p : Fin f × Fin 3) :
    Disjoint (G q '' positiveWeights) (range (slotMap G p)) := by
  apply disjoint_left.mpr
  rintro _ ⟨s, hs, rfl⟩ ⟨t, ht⟩
  have he : G p.1 (Convexity.StdSimplex.map (sideCorner p.2) t) = G q s := ht
  by_cases hq : p.1 = q
  · rcases p with ⟨r, i⟩
    change r = q at hq
    subst r
    have hparam := hinj q he
    rw [← hparam] at hs
    have hz := hs (i + 2)
    rw [side_weight_zero] at hz
    exact (lt_irrefl 0) hz
  · have hclosure : G q s ∈ closure (G p.1 '' positiveWeights) := by
      rw [← he]
      exact image_closure_subset_closure_image (G p.1).continuous ⟨_, positiveWeights_dense _, rfl⟩
    obtain ⟨x, hx, hx'⟩ := (mem_closure_iff_nhds.mp hclosure) _
      ((affine_face_image_open (P q) (G q) (h q)).mem_nhds (mem_image_of_mem _ hs))
    exact disjoint_left.mp (hff (Ne.symm hq)) hx hx'

end Bolza.TorusTwoHoledGeomAffineFaceStrata
