/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshExistNumberedInteriorAngles
public import Bolza.PaperSkeleton.BersDraft.CutMeshExistSignedAffineBank
import Bolza.PaperSkeleton.BersDraft.CutMeshExistDevelopedBankGerm
import Bolza.PaperSkeleton.BersDraft.CutTopologyCoreFrontier

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshExistNumberedBoundaryAngles

open Set Filter Metric Topology Model Geodesics MeasureTheory
open CutMeshPolygonMarks CutMeshExistRefinedFaces CutMeshExistRefinedFaceLabels
open CutMeshExistNumberedVertexCovers CutMeshExistNumberedInteriorAngles
open CutMeshExistDevelopedPatchAngles CutMeshExistDevelopedCornersDisjoint CutMeshExistDevelopedBankGerm
open CutMeshExistRefinedGraphCover CutMeshExistSignedLiftCover CutMeshExistSignedAffineBank
open CutTopologyCuffAxes CutTopologyCuffCylinder CutTopologyCutCore
open CutTopologyCoreFrontier
open CutTopologySignedEdgeCopies CutTopologySignedTubeExtension CutTopologyHalfPatches CutTopologyTruncation
open CutTopologyTriangleProjection
open scoped UpperHalfPlane BigOperators

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}
variable {A : CuffAxes c} {D : CuffCollars c} {o : ℍ}
variable {P : MarkedPolygonFamily A D o} {k : Fin P.core.count} {n v : ℕ}

/-- The numbered triangles through a signed cuff vertex fill precisely
the local geodesic half-plane directed into that bank. -/
theorem exists_numberedBoundary_cover (ν : refinedVertexLabels P k n ≃ Fin v) (a : Fin v)
    (b : Fin 3 × Bool) (z : ℍ) (hz : X.projection z ∈ range (c b.1).path)
    (ha : (ν.symm a).val = signedCuffPoint D b.1 b.2 ⟨X.projection z, hz⟩) :
    ∃ (g : NumberedOccurrence ν a → X.group) (θ : Real.Angle) (r : ℝ), 0 < r ∧
      (∀ p, (g p : ℍ ≃ᵢ ℍ) (nativeCorner p.val.1.2.val p.val.2) = z) ∧
      ∀ u ∈ ball z r,
        (∃ p : NumberedOccurrence ν a, u ∈ (g p : ℍ ≃ᵢ ℍ) '' p.val.1.2.val.region) ↔
          u ∈ CutMeshExistNativeStarRegion.starRegion z (some θ) := by
  let I := NumberedOccurrence ν a
  letI facesFinite := refinedFace_finite P k n
  have hzt := cuff_subset_tube D b.1 hz
  have hz0 := (tubeRadius_eq_zero_iff D b.1 ⟨X.projection z, hzt⟩).mpr hz
  have hzD : z ∈ signedLiftDomain D b := ⟨hzt, by rw [hz0]; cases h : b.2 <;> simp [signedValue, h]⟩
  obtain ⟨g, hg, r₀, h₀, hcover⟩ :=
    exists_numberedSigned_cover ν a b ⟨z, hzD⟩ hz ha (numberedVertex_mem_piece ν a)
  obtain ⟨θ, r₁, h₁, hreg⟩ := signedLiftDomain_eq_starRegion_near D b z hz
  have hb : (ν.symm a).val ∈ boundary D b := by
    rw [ha]
    rcases b with ⟨i, b⟩
    exact mem_range_self _
  have hnear : ∀ᶠ u in 𝓝 z, ∀ p : I, u ∈ (g p : ℍ ≃ᵢ ℍ) '' p.val.1.2.val.region →
      u ∈ signedLiftDomain D b :=
    Filter.eventually_all.mpr (fun p => developed_signedLift_germ p.val.1 (g p) z b hb (hg p).2)
  obtain ⟨r₂, h₂, hsub⟩ := Metric.mem_nhds_iff.mp hnear
  refine ⟨g, θ, min r₀ (min r₁ r₂), lt_min h₀ (lt_min h₁ h₂), fun p => (hg p).1, ?_⟩
  intro u hu
  have hu₀ := ball_subset_ball (min_le_left r₀ (min r₁ r₂)) hu
  have hu' := ball_subset_ball (min_le_right r₀ (min r₁ r₂)) hu
  have hu₁ := ball_subset_ball (min_le_left r₁ r₂) hu'
  have hu₂ := ball_subset_ball (min_le_right r₁ r₂) hu'
  constructor
  · rintro ⟨p, hp⟩
    exact (hreg u hu₁).mp (hsub hu₂ p hp)
  · intro h
    let w : signedLiftDomain D b := ⟨u, (hreg u hu₁).mpr h⟩
    obtain ⟨p, hp⟩ := hcover w hu₀
    exact ⟨p, refinedGraph_native_mem hp⟩

/-- The angle sum at any numbered boundary vertex equals π on its
actual signed bank. -/
theorem numberedBoundary_angle_sum (ν : refinedVertexLabels P k n ≃ Fin v) (a : Fin v)
    (b : Fin 3 × Bool) (ha : (ν.symm a).val ∈ boundary D b)
    (patch : RefinedFace P k n → TrianglePatch X)
    (hpatch : ∀ t, (patch t).x = t.2.val.x ∧ (patch t).p = t.2.val.y ∧ (patch t).q = t.2.val.z)
    (hdis : Pairwise (fun s t => AEDisjoint (Model.volume X) (patch s).face (patch t).face)) :
    letI facesFinite := refinedFace_finite P k n
    letI occurrencesFintype := Fintype.ofFinite (NumberedOccurrence ν a)
    (∑ p : NumberedOccurrence ν a, (patch p.val.1).angle p.val.2) = Real.pi := by
  let I := NumberedOccurrence ν a
  letI facesFinite := refinedFace_finite P k n
  letI occurrencesFintype := Fintype.ofFinite I
  obtain ⟨t, ht⟩ := ha
  let y : X.carrier := (D.chart b.1 (CutTopologyCuffCylinder.center, t)).val
  have hy : y ∈ range (c b.1).path := (D.coreTrace b.1).le (mem_range_self t)
  obtain ⟨z, hz⟩ := projection_surjective X y
  have hz' : X.projection z ∈ range (c b.1).path := hz.symm ▸ hy
  have he : signedCuffPoint D b.1 b.2 ⟨X.projection z, hz'⟩ = (ν.symm a).val := by
    unfold signedCuffPoint
    have ht' : (⟨X.projection z, cuff_subset_tube D b.1 hz'⟩ : D.tube b.1) =
        D.chart b.1 (CutTopologyCuffCylinder.center, t) := Subtype.ext hz
    rw [ht', (D.chart b.1).symm_apply_apply]
    exact ht
  obtain ⟨g, θ, r, hr, hg, hcover⟩ := exists_numberedBoundary_cover ν a b z hz' he.symm
  have hc (j : I) : (g j : ℍ ≃ᵢ ℍ) (patchVertex (patch j.val.1) j.val.2) = z :=
    (congrArg (g j : ℍ ≃ᵢ ℍ) (patchVertex_eq_nativeCorner _ _ (hpatch j.val.1) j.val.2)).trans (hg j)
  have hi := developed_corner_interiors_disjoint patch (fun j : I => j.val.1) (fun j => j.val.2)
    g z (fun _ _ h => Subtype.ext h) hdis hc
  have hregions (p : I) : developedTriangle (patch p.val.1) p.val.2 (g p) =
      (g p : ℍ ≃ᵢ ℍ) '' p.val.1.2.val.region :=
    developedTriangle_eq_native_image _ _ (hpatch p.val.1) p.val.2 (g p)
  change (∑ p : I, (patch p.val.1).angle p.val.2) = Real.pi
  refine patch_angle_sum_of_developed_star (fun p : I => patch p.val.1) (fun p => p.val.2)
    (fun p => (g p : ℍ ≃ᵢ ℍ)) z (some θ) hr hc hi (fun u hu => ?_)
  simpa only [hregions] using hcover u hu

/-- Every numbered vertex of the common-depth three-cuff refinement
has the angle sum of its actual topological stratum. -/
theorem numbered_angle_sum (ν : refinedVertexLabels P k n ≃ Fin v) (a : Fin v)
    (patch : RefinedFace P k n → TrianglePatch X)
    (hpatch : ∀ t, (patch t).x = t.2.val.x ∧ (patch t).p = t.2.val.y ∧ (patch t).q = t.2.val.z)
    (hdis : Pairwise (fun s t => AEDisjoint (Model.volume X) (patch s).face (patch t).face)) :
    letI facesFinite := refinedFace_finite P k n
    letI occurrencesFintype := Fintype.ofFinite (NumberedOccurrence ν a)
    letI boundaryDecidable := Classical.propDecidable (∃ b : Fin 3 × Bool, (ν.symm a).val ∈ boundary D b)
    (∑ p : NumberedOccurrence ν a, (patch p.val.1).angle p.val.2) =
      if ∃ b : Fin 3 × Bool, (ν.symm a).val ∈ boundary D b then Real.pi else 2 * Real.pi := by
  classical
  letI facesFinite := refinedFace_finite P k n
  letI occurrencesFintype := Fintype.ofFinite (NumberedOccurrence ν a)
  letI boundaryDecidable := Classical.propDecidable (∃ b : Fin 3 × Bool, (ν.symm a).val ∈ boundary D b)
  change (∑ p : NumberedOccurrence ν a, (patch p.val.1).angle p.val.2) =
    @ite ℝ (∃ b : Fin 3 × Bool, (ν.symm a).val ∈ boundary D b) boundaryDecidable Real.pi (2 * Real.pi)
  by_cases hb : ∃ b : Fin 3 × Bool, (ν.symm a).val ∈ boundary D b
  · rw [if_pos hb]
    obtain ⟨b, hb⟩ := hb
    exact numberedBoundary_angle_sum ν a b hb patch hpatch hdis
  · rw [if_neg hb]
    apply numberedInterior_angle_sum ν a _ patch hpatch hdis
    by_contra hi
    have hk := numberedVertex_mem_piece ν a
    have he : (ν.symm a).val ∈ truncatedCore D := P.core.piece_union.le (mem_iUnion.mpr ⟨k, hk⟩)
    have hf : (ν.symm a).val ∈ frontier (truncatedCore D) := ⟨subset_closure he, hi⟩
    exact hb (mem_iUnion.mp ((truncatedCore_frontier D).le hf))

end Bolza.PaperSkeleton.BersDraft.CutMeshExistNumberedBoundaryAngles
