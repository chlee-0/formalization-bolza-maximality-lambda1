/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutInjectiveLeaves
public import Bolza.TorusTwoHoledCutNumberedAttaching
public import Bolza.PaperSkeleton.BersDraft.CutMeshExistDevelopedPatchAngles
import Mathlib.SetTheory.Cardinal.NatCard

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledCutLabelledFan

open Set Metric Topology MeasureTheory PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft
open CutMeshCellRealization CutTopologyTriangleProjection
open CutMeshExistDevelopedPatchAngles CutMeshExistNativeStarRegion
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutMarkedClipping TorusTwoHoledCutClippedRefinement
open TorusTwoHoledCutCompatibleCore TorusTwoHoledCutClosedPolygon TorusTwoHoledCutClosedLeaf
open TorusTwoHoledCutInjectiveLeaves TorusTwoHoledCutClippedSidePatches TorusTwoHoledCutNativeFanCoverage
open TorusTwoHoledCutSimplexLabels TorusTwoHoledCutNumberedAttaching
open scoped UpperHalfPlane BigOperators

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {A : Collars c}
variable {o : ℍ} {P : MarkedClipping c o} {d : ℕ}

/-- One simultaneous choice of the closed maps and their patch traces
on the actual pieces, with the native refinement indices retained. -/
structure ClosedFaces (C : CompatibleCore A) (P : MarkedClipping c o) (d : ℕ) where
  label : RefinedFace P d → Fin C.core.count
  map : ∀ q : RefinedFace P d, C(FaceDomain, C.core.piece (label q))
  patch : RefinedFace P d → TrianglePatch X
  injective : ∀ q, Function.Injective (map q)
  trace : ∀ q, (patch q).face =ᵐ[PaperSkeleton.Model.volume X] pullToSide C.core (label q) (map q '' positiveWeights)
  cover : (⋃ q, (patch q).face) = univ

theorem exists_closed_faces (C : CompatibleCore A) (P : MarkedClipping c o) :
    ∃ d : ℕ, Nonempty (ClosedFaces C P d) := by
  classical
  obtain ⟨d, patch, hpatch⟩ := exists_clipped_patches P
  choose k hk using exists_polygon_side C.core P
  let G (q : RefinedFace P d) := Classical.choice (exists_closed_polygon C.compression P q.1.1)
  let label (q : RefinedFace P d) := k q.1.1
  let F (q : RefinedFace P d) := simplexMap C q (G q) (label q) (hk q.1.1)
  exact ⟨d, ⟨⟨label, F, patch,
    fun q => simplexMap_injective C q (G q) (label q) (hk q.1.1) (patch q)
      (hpatch q).1 (hpatch q).2.1 (hpatch q).2.2,
    fun q => simplexMap_patch_trace C q (G q) (label q) (hk q.1.1) (patch q)
      (hpatch q).1 (hpatch q).2.1 (hpatch q).2.2,
    clipped_patches_cover P d patch hpatch⟩⟩⟩

abbrev SideFace {C : CompatibleCore A} (F : ClosedFaces C P d) (k : Fin C.core.count) :=
  {q : RefinedFace P d // F.label q = k}

def sideMap {C : CompatibleCore A} (F : ClosedFaces C P d) (k : Fin C.core.count)
    (q : SideFace F k) : C(FaceDomain, C.core.piece k) :=
  cast (congrArg (fun j => C(FaceDomain, C.core.piece j)) q.property) (F.map q.val)

private theorem injective_of_cast {C : CompatibleCore A} {j k : Fin C.core.count}
    (h : j = k) (g : C(FaceDomain, C.core.piece j)) (hg : Function.Injective g) :
    Function.Injective
      (fun t : FaceDomain =>
        (cast (congrArg (fun j => C(FaceDomain, C.core.piece j)) h) g :
          C(FaceDomain, C.core.piece k)) t) := by
  subst k
  exact hg

/-- Number the actual refined leaves of a piece and obtain their
common vertex and edge labels with the closed attaching maps. -/
theorem exists_side_numbering {C : CompatibleCore A} (F : ClosedFaces C P d) (k : Fin C.core.count) :
    ∃ (m : ℕ) (E : Fin m ≃ SideFace F k)
      (N : Numbering (fun j => sideMap F k (E j))), Nonempty (Attaching N) := by
  letI finiteLeaves : Finite (RefinedFace P d) := refinedFace_finite P d
  let E := (Finite.equivFin (SideFace F k)).symm
  let faces (j : Fin (Nat.card (SideFace F k))) := sideMap F k (E j)
  obtain ⟨N⟩ := exists_numbering faces
  have hi (j : Fin (Nat.card (SideFace F k))) : Function.Injective (faces j) :=
    injective_of_cast (C := C) (E j).property (F.map (E j).val) (F.injective (E j).val)
  exact ⟨_, E, N, exists_attaching N hi⟩

abbrev CornerFibre {f v : ℕ} (corner : Fin f → Fin 3 → Fin v) (a : Fin v) :=
  {p : Fin f × Fin 3 // corner p.1 p.2 = a}

/-- Apply the shared π/2π theorem to the fibre of the actual corner
labels. Only the geometric developed star needs to be supplied. -/
theorem vertex_angle_of_developed_star {f v : ℕ}
    (patch : Fin f → TrianglePatch X) (corner : Fin f → Fin 3 → Fin v) (a : Fin v)
    (g : CornerFibre corner a → ℍ ≃ᵢ ℍ) (x : ℍ) (normal : Option Real.Angle) {r : ℝ} (hr : 0 < r)
    (hcenter : ∀ i : CornerFibre corner a, g i (patchVertex (patch i.val.1) i.val.2) = x)
    (hdis : Pairwise (fun (i j : CornerFibre corner a) =>
      Disjoint (interior (developedTriangle (patch i.val.1) i.val.2 (g i)))
        (interior (developedTriangle (patch j.val.1) j.val.2 (g j)))))
    (hcover : ∀ u ∈ ball x r, (∃ i : CornerFibre corner a,
      u ∈ developedTriangle (patch i.val.1) i.val.2 (g i)) ↔ u ∈ starRegion x normal) :
    (∑ p ∈ (Finset.univ : Finset (Fin f × Fin 3)).filter (fun p => corner p.1 p.2 = a),
      (patch p.1).angle p.2) = if normal.isSome then Real.pi else 2 * Real.pi := by
  calc
    _ = ∑ i : CornerFibre corner a, (patch i.val.1).angle i.val.2 := by
      apply Finset.sum_subtype
      intro p
      simp [CornerFibre]
    _ = _ := by
      let patches (i : CornerFibre corner a) : TrianglePatch X := patch i.val.1
      let slots (i : CornerFibre corner a) : Fin 3 := i.val.2
      refine patch_angle_sum_of_developed_star (X := X) (ι := CornerFibre corner a)
        patches slots g x normal (r := r) hr ?_ ?_ ?_
      · exact hcenter
      · exact hdis
      · exact hcover

end Bolza.TorusTwoHoledCutLabelledFan
