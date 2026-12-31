/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshExistRefinementSiblings
public import Bolza.PaperSkeleton.BersDraft.CutMeshExistRefinementSlotExact

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshExistRefinementPartition

open Set Topology MeasureTheory Model Geodesics
open ThinPartTriangleSquare
open CutMeshPolygonMarks CutMeshClosedFan CutMeshFanCoverage CutMeshFaceSlots CutMeshRadialSlotImages
open CutTopologyCuffAxes CutTopologyCuffCylinder CutTopologyCutCore CutTopologyTriangleProjection
open CutMeshEqualityPantsNativeRefinement CutMeshEqualityPantsNativeEdgeRefinement
open CutMeshEqualityPantsNativeRefinementBoundary CutMeshEqualityPantsNativeSlotRefinement
open CutMeshEqualityPantsNativeFineFan CutMeshExistRefinementSiblings CutMeshExistRefinementSlotExact
open scoped UpperHalfPlane

theorem descendant_interiors_disjoint (n : ℕ) (T : NativeTriangle)
    (h : determinant T.x T.y T.z ≠ 0)
    {S R : NativeTriangle} (hS : S ∈ T.descendants n) (hR : R ∈ T.descendants n)
    (hne : S ≠ R) : Disjoint (interior S.region) (interior R.region) := by
  induction n generalizing T with
  | zero =>
    exact (hne ((mem_singleton_iff.mp hS).trans (mem_singleton_iff.mp hR).symm)).elim
  | succ n ih =>
    obtain ⟨i, hi⟩ := mem_iUnion.mp hS
    obtain ⟨j, hj⟩ := mem_iUnion.mp hR
    by_cases hij : i = j
    · subst j
      have hc : T.child i ∈ T.descendants 1 :=
        mem_iUnion.mpr ⟨i, mem_singleton _⟩
      exact ih (T.child i) (NativeTriangle.descendant_det_ne h hc) hi hj
    · exact (child_interiors_disjoint T h hij).mono
        (interior_mono (NativeTriangle.descendant_region_subset hi))
        (interior_mono (NativeTriangle.descendant_region_subset hj))

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}
variable {A : CuffAxes c} {D : CuffCollars c} {o : ℍ}

/-- The common-depth faces form a native partition and realize the prescribed
midpoint subedges on the original slots. -/
theorem exists_fine_fan_partition (P : MarkedPolygonFamily A D o) :
    ∃ n : ℕ, (∀ q : FanFace P,
      let leaves := (fanTriangle P q).descendants n
      leaves.Finite ∧ (⋃ S : leaves, S.val.region) = faceDomain P q ∧
      Pairwise (fun S R : leaves => Disjoint (interior S.val.region) (interior R.val.region)) ∧
      (∀ S : leaves, determinant S.val.x S.val.y S.val.z ≠ 0 ∧
        ∃ T : TrianglePatch X, T.x = S.val.x ∧ T.p = S.val.y ∧ T.q = S.val.z ∧
          T.face =ᵐ[Model.volume X]
            {y | ∃ hy : y ∈ cuffComplement c,
              (P.core.compression ⟨y, hy⟩).val ∈ closedFaceMap P q ''
                ((Subtype.val : faceDomain P q → ℍ) ⁻¹' interior S.val.region)}) ∧
      ∀ (i : Fin 3) (a b : ℍ),
        s(a,b) ∈ edgePairs n (faceCorner P q i) (faceCorner P q (i + 1)) ↔
          a ∈ faceSlot P q i ∧ b ∈ faceSlot P q i ∧
            ∃ S : leaves, s(a,b) ∈ triangleEdges S.val) ∧
      ∀ (q r : FanFace P) (i j : Fin 3),
        (openSlotImage P q i ∩ openSlotImage P r j).Nonempty →
          projectedSlotPairs P q i n = projectedSlotPairs P r j n := by
  obtain ⟨n, hn⟩ := exists_finite_native_fan_patches P
  refine ⟨n, ?_, fun q r i j hc => projectedSlotPairs_eq_of_contact P n hc⟩
  intro q
  obtain ⟨hfin, hcov, hp⟩ := hn q
  have hd : determinant (fanTriangle P q).x (fanTriangle P q).y (fanTriangle P q).z ≠ 0 :=
    fanTriangle_determinant_ne P q.1 q.2
  refine ⟨hfin, hcov, ?_, ?_, ?_⟩
  · intro S R hne
    exact descendant_interiors_disjoint n (fanTriangle P q) hd S.property R.property
      (fun he => hne (Subtype.ext he))
  · intro S
    exact ⟨NativeTriangle.descendant_det_ne hd S.property, hp S⟩
  · intro i a b
    refine (refined_slot_iff_descendant_edges P q i n a b).trans ?_
    constructor
    · rintro ⟨ha, hb, S, hS, hE⟩
      exact ⟨ha, hb, ⟨S, hS⟩, hE⟩
    · rintro ⟨ha, hb, S, hE⟩
      exact ⟨ha, hb, S.val, S.property, hE⟩

end Bolza.PaperSkeleton.BersDraft.CutMeshExistRefinementPartition
