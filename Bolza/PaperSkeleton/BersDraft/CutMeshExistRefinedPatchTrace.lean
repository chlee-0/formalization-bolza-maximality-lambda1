/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshExistRefinedProjection
public import Bolza.PaperSkeleton.BersDraft.CutMeshExistRefinedCharacteristic
import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativePatchTrace
import Mathlib.MeasureTheory.Measure.AEDisjoint

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshExistRefinedPatchTrace

open Set Topology Filter MeasureTheory Model Geodesics
open CutMeshPolygonMarks CutMeshClosedFan CutMeshCellRealization
open CutMeshExistRefinedFaces CutMeshExistRefinedProjection CutMeshExistRefinedCharacteristic
open CutMeshEqualityPantsNativeRefinement CutMeshEqualityPantsNativePatchTrace
open CutTopologyCuffAxes CutTopologyCuffCylinder CutTopologyCutCore CutTopologyCutPieces
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}
variable {A : CuffAxes c} {D : CuffCollars c} {o : ℍ}
variable {P : MarkedPolygonFamily A D o} {k : Fin P.core.count} {n : ℕ}

/-- Pull a set in the compact piece back by the actual cut compression. -/
def compressionTrace (C : CutCore D) {j : Fin C.count} (U : Set (C.piece j)) : Set X.carrier :=
  {y | ∃ hy : y ∈ cuffComplement c, (C.compression ⟨y, hy⟩).val ∈ Subtype.val '' U}

theorem projected_open_eq_trace (s : RefinedFace P k n) :
    X.projection '' interior s.2.val.region =
      compressionTrace P.core (refinedFaceMap s '' refinedOpen s) := by
  rw [projected_face_trace P s.1.val (interior_mono (refinedFace_region_subset s))]
  ext y
  constructor
  · rintro ⟨hy, u, hu, he⟩
    let v : s.2.val.region := ⟨u.val, interior_subset hu⟩
    exact ⟨hy, refinedFaceMap s v, ⟨v, hu, rfl⟩, he⟩
  · rintro ⟨hy, w, ⟨v, hv, he⟩, hw⟩
    exact ⟨hy, parentPoint s v, hv, (congrArg Subtype.val he).trans hw⟩

theorem projected_open_eq_simplex_trace (s : RefinedFace P k n) :
    X.projection '' interior s.2.val.region =
      compressionTrace P.core (refinedSimplexMap s '' positiveWeights) := by
  rw [refinedSimplexMap_open_image, projected_open_eq_trace]

theorem projected_open_disjoint (P : MarkedPolygonFamily A D o) (k : Fin P.core.count) (n : ℕ) :
    Pairwise (fun s t : RefinedFace P k n =>
      Disjoint (X.projection '' interior s.2.val.region) (X.projection '' interior t.2.val.region)) := by
  intro s t hst
  rw [projected_open_eq_trace s, projected_open_eq_trace t]
  apply Set.disjoint_left.mpr
  rintro y ⟨hy, a, ha, hay⟩ ⟨_, b, hb, hby⟩
  have hab : a = b := Subtype.ext (hay.trans hby.symm)
  exact Set.disjoint_left.mp (refinedFace_open_disjoint P k n hst) ha (hab.symm ▸ hb)

theorem side_ae_projected_open (P : MarkedPolygonFamily A D o) (k : Fin P.core.count) (n : ℕ) :
    side P.core k =ᵐ[Model.volume X] ⋃ s : RefinedFace P k n, X.projection '' interior s.2.val.region := by
  letI facesFinite : Finite (RefinedFace P k n) := refinedFace_finite P k n
  have hmem : ∀ᵐ y ∂Model.volume X, ∀ s : RefinedFace P k n,
      y ∈ X.projection '' s.2.val.region ↔ y ∈ X.projection '' interior s.2.val.region :=
    ae_all_iff.mpr (fun s => projected_triangle_ae_interior X _ _ _ (refinedFace_det_ne s))
  filter_upwards [hmem] with y hy
  rw [side_eq_projected_descendants P k n]
  constructor
  · rintro ⟨_, hs⟩
    obtain ⟨s, hs⟩ := mem_iUnion.mp hs
    exact mem_iUnion.mpr ⟨s, (hy s).mp hs⟩
  · intro h
    obtain ⟨s, hs⟩ := mem_iUnion.mp h
    have ht := hs
    rw [projected_open_eq_trace s] at ht
    obtain ⟨hoff, _⟩ := ht
    exact ⟨hoff, mem_iUnion.mpr ⟨s, (hy s).mpr hs⟩⟩

end Bolza.PaperSkeleton.BersDraft.CutMeshExistRefinedPatchTrace
