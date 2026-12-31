/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshExistNumberedVertexCovers
public import Bolza.PaperSkeleton.BersDraft.CutMeshExistDevelopedCornersDisjoint
import Bolza.PaperSkeleton.BersDraft.CutMeshExistNativeTriangleTransport
import all Bolza.PaperSkeleton.BersDraft.CutTopologyCutPieces
import Bolza.ThinPartJunctionCorners
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshExistNumberedInteriorAngles

open Set Metric Topology Model Geodesics MeasureTheory Convexity
open CutMeshCellRealization CutMeshPolygonMarks
open CutMeshExistRefinedFaces CutMeshExistRefinedFaceLabels CutMeshExistRefinedCharacteristic
open CutMeshExistNumberedVertexCovers CutMeshExistDevelopedPatchAngles
open CutMeshExistDevelopedCornersDisjoint CutMeshExistNativeStarRegion CutMeshExistNativeTriangleTransport
open CutMeshEqualityPantsNativeRefinement
open CutTopologyCuffAxes CutTopologyCuffCylinder CutTopologyCutCore CutTopologyCutPieces
open CutTopologyTriangleProjection CutTopologyTruncation
open ThinPartJunctionCorners
open scoped UpperHalfPlane BigOperators

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}
variable {A : CuffAxes c} {D : CuffCollars c} {o : ℍ}
variable {P : MarkedPolygonFamily A D o} {k : Fin P.core.count} {n v : ℕ}

theorem patchVertex_eq_nativeCorner (T : TrianglePatch X) (S : NativeTriangle)
    (h : T.x = S.x ∧ T.p = S.y ∧ T.q = S.z) (i : Fin 3) :
    patchVertex T i = nativeCorner S i := by
  fin_cases i
  · exact h.1
  · exact h.2.1
  · exact h.2.2

theorem developedTriangle_eq_native_image (T : TrianglePatch X) (S : NativeTriangle)
    (h : T.x = S.x ∧ T.p = S.y ∧ T.q = S.z) (i : Fin 3) (g : ℍ ≃ᵢ ℍ) :
    developedTriangle T i g = g '' S.region := by
  unfold developedTriangle
  simp only [patchVertex_eq_nativeCorner T S h]
  rw [← triangle_isometry_image]
  apply congrArg (fun K : Set ℍ => g '' K)
  fin_cases i
  · rfl
  · exact (triangle_cyclic S.x S.y S.z).symm
  · exact ((triangle_cyclic S.x S.y S.z).trans (triangle_cyclic S.y S.z S.x)).symm

theorem numberedVertex_mem_piece (ν : refinedVertexLabels P k n ≃ Fin v) (a : Fin v) :
    (ν.symm a).val ∈ P.core.piece k := by
  obtain ⟨⟨s, i⟩, he⟩ := (ν.symm a).property
  change refinedCornerImage s i = (ν.symm a).val at he
  exact he ▸ (refinedSimplexMap s (StdSimplex.single i)).property

/-- Reindex the corner sum of a numbered mesh by its native face labels.
The formula is the same for any number of cuffs. -/
theorem sum_filtered_corners_eq_occurrences {F : Type*} [Finite F] {f : ℕ}
    (e : Fin f ≃ F) (corner : F → Fin 3 → Fin v) (meshCorner : Fin f → Fin 3 → Fin v)
    (hcorner : ∀ q i, corner (e q) i = meshCorner q i) (a : Fin v)
    (angle : F → Fin 3 → ℝ) :
    letI occurrencesFintype := Fintype.ofFinite {p : F × Fin 3 // corner p.1 p.2 = a}
    (∑ p ∈ (Finset.univ : Finset (Fin f × Fin 3)).filter
        (fun p => meshCorner p.1 p.2 = a), angle (e p.1) p.2) =
      ∑ p : {p : F × Fin 3 // corner p.1 p.2 = a}, angle p.val.1 p.val.2 := by
  let S := {p : Fin f × Fin 3 // meshCorner p.1 p.2 = a}
  let T := {p : F × Fin 3 // corner p.1 p.2 = a}
  letI leftFintype := Fintype.ofFinite S
  letI occurrencesFintype := Fintype.ofFinite T
  let E : S ≃ T := (e.prodCongr (Equiv.refl (Fin 3))).subtypeEquiv (fun p => by
    change meshCorner p.1 p.2 = a ↔ corner (e p.1) p.2 = a
    rw [hcorner])
  calc
    _ = ∑ p : S, angle (e p.val.1) p.val.2 :=
      Finset.sum_subtype (p := fun p : Fin f × Fin 3 => meshCorner p.1 p.2 = a)
        _ (fun p => by simp) (fun p => angle (e p.1) p.2)
    _ = ∑ p : T, angle p.val.1 p.val.2 := E.sum_comp (fun p : T => angle p.val.1 p.val.2)

/-- The full 2π identity over numbered corner occurrences at any interior
vertex of the actual refined cut mesh. -/
theorem numberedInterior_angle_sum (ν : refinedVertexLabels P k n ≃ Fin v) (a : Fin v)
    (ha : (ν.symm a).val ∈ interior (truncatedCore D))
    (patch : RefinedFace P k n → TrianglePatch X)
    (hpatch : ∀ t, (patch t).x = t.2.val.x ∧ (patch t).p = t.2.val.y ∧ (patch t).q = t.2.val.z)
    (hdis : Pairwise (fun s t => AEDisjoint (Model.volume X) (patch s).face (patch t).face)) :
    letI facesFinite := refinedFace_finite P k n
    letI occurrencesFintype := Fintype.ofFinite (NumberedOccurrence ν a)
    (∑ p : NumberedOccurrence ν a, (patch p.val.1).angle p.val.2) = 2 * Real.pi := by
  let I := NumberedOccurrence ν a
  letI facesFinite := refinedFace_finite P k n
  letI occurrencesFintype := Fintype.ofFinite I
  let y := P.core.compression.symm ⟨(ν.symm a).val, ha⟩
  obtain ⟨z, hz⟩ := projection_surjective X y.val
  have hzOff : X.projection z ∈ cuffComplement c := hz.symm ▸ y.property
  have hy : (P.core.compression ⟨X.projection z, hzOff⟩).val = (ν.symm a).val := by
    have he : (⟨X.projection z, hzOff⟩ : cuffComplement c) = y := Subtype.ext hz
    rw [he]
    exact congrArg Subtype.val (P.core.compression.apply_symm_apply ⟨(ν.symm a).val, ha⟩)
  have hk : (P.core.compression ⟨X.projection z, hzOff⟩).val ∈ P.core.piece k :=
    hy.symm ▸ numberedVertex_mem_piece ν a
  have hside : X.projection z ∈ side P.core k :=
    ⟨⟨X.projection z, hzOff⟩, ⟨hk, (P.core.compression ⟨X.projection z, hzOff⟩).property⟩, rfl⟩
  obtain ⟨g, hg, r, hr, hcover⟩ := exists_numberedInterior_cover ν a z hzOff hy.symm hside
  have hc (j : I) : (g j : ℍ ≃ᵢ ℍ) (patchVertex (patch j.val.1) j.val.2) = z :=
    (congrArg (g j : ℍ ≃ᵢ ℍ) (patchVertex_eq_nativeCorner _ _ (hpatch j.val.1) j.val.2)).trans (hg j)
  have hi := developed_corner_interiors_disjoint patch (fun j : I => j.val.1) (fun j => j.val.2)
    g z (fun _ _ he => Subtype.ext he) hdis hc
  change (∑ p : I, (patch p.val.1).angle p.val.2) = 2 * Real.pi
  refine patch_angle_sum_of_developed_star (fun p : I => patch p.val.1) (fun p => p.val.2)
    (fun p => (g p : ℍ ≃ᵢ ℍ)) z none hr hc hi (fun u hu => ⟨fun _ => mem_univ u, ?_⟩)
  intro _
  obtain ⟨p, hp⟩ := hcover u hu
  exact ⟨p, (developedTriangle_eq_native_image _ _ (hpatch p.val.1) p.val.2 _).symm.le hp⟩

end Bolza.PaperSkeleton.BersDraft.CutMeshExistNumberedInteriorAngles
