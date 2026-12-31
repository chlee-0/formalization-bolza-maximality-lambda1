/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshExistRefinedPatchTrace
import Mathlib.MeasureTheory.Measure.AEDisjoint

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshExistRefinedSidePatches

open Set Topology Filter MeasureTheory Model Geodesics
open CutMeshPolygonMarks CutMeshCellRealization CutMeshExistRefinedFaces
open CutMeshExistRefinedCharacteristic CutMeshExistRefinedPatchTrace
open CutMeshEqualityPantsNativeFineFan CutMeshEqualityPantsNativeRefinement
open CutMeshEqualityPantsNativePatchTrace
open CutTopologyCuffAxes CutTopologyCuffCylinder CutTopologyCutCore CutTopologyCutPieces
open CutTopologyTriangleProjection ThinPartFanTriangles
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}
variable {A : CuffAxes c} {D : CuffCollars c} {o : ℍ}

/-- The actual piece's labelled descendants carry the native patches,
the simplex trace, and the two measure fields of the side mesh. -/
theorem exists_refined_side_patches (P : MarkedPolygonFamily A D o) :
    ∃ n : ℕ, ∀ k : Fin P.core.count, ∃ patch : RefinedFace P k n → TrianglePatch X,
      (∀ s, (patch s).x = s.2.val.x ∧ (patch s).p = s.2.val.y ∧ (patch s).q = s.2.val.z) ∧
      (∀ s, (patch s).face =ᵐ[Model.volume X]
        compressionTrace P.core (refinedSimplexMap s '' positiveWeights)) ∧
      Pairwise (fun s t => AEDisjoint (Model.volume X) (patch s).face (patch t).face) ∧
      side P.core k =ᵐ[Model.volume X] ⋃ s, (patch s).face := by
  obtain ⟨n, hn⟩ := exists_finite_native_fan_patches P
  refine ⟨n, fun k => ?_⟩
  have hex (s : RefinedFace P k n) :
      ∃ T : TrianglePatch X, T.x = s.2.val.x ∧ T.p = s.2.val.y ∧ T.q = s.2.val.z := by
    obtain ⟨T, hx, hp, hq, _⟩ := (hn s.1.val).2.2 s.2
    exact ⟨T, hx, hp, hq⟩
  choose patch hx hp hq using hex
  have hface (s : RefinedFace P k n) : (patch s).face = X.projection '' s.2.val.region := by
    change X.projection '' triangle (patch s).x (patch s).p (patch s).q =
      X.projection '' triangle s.2.val.x s.2.val.y s.2.val.z
    rw [hx s, hp s, hq s]
  have hopen (s : RefinedFace P k n) :
      (patch s).face =ᵐ[Model.volume X] X.projection '' interior s.2.val.region := by
    rw [hface s]
    exact projected_triangle_ae_interior X _ _ _ (refinedFace_det_ne s)
  refine ⟨patch, fun s => ⟨hx s, hp s, hq s⟩, ?_, ?_, ?_⟩
  · intro s
    rw [← projected_open_eq_simplex_trace s]
    exact hopen s
  · intro s t hst
    exact (projected_open_disjoint P k n hst).aedisjoint.congr (hopen s) (hopen t)
  · letI facesFinite : Finite (RefinedFace P k n) := refinedFace_finite P k n
    refine (side_ae_projected_open P k n).trans ?_
    have hall : ∀ᵐ y ∂Model.volume X, ∀ s : RefinedFace P k n,
        y ∈ (patch s).face ↔ y ∈ X.projection '' interior s.2.val.region := ae_all_iff.mpr hopen
    filter_upwards [hall] with y hy
    simp only [mem_iUnion]
    exact exists_congr fun s => (hy s).symm

end Bolza.PaperSkeleton.BersDraft.CutMeshExistRefinedSidePatches
