/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshExistDevelopedPatchAngles
import Bolza.TorusSideHandlePatchDisjoint
import Bolza.ThinPartJunctionCorners
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshExistDevelopedCornersDisjoint

open Set Topology Model MeasureTheory
open CutTopologyTriangleProjection CutMeshExistDevelopedPatchAngles
open ThinPartJunctionCorners ThinPartTriangleDirections
open Bolza.TorusSideHandlePatchDisjoint
open scoped UpperHalfPlane

variable {X : Surface}

private theorem patchVertex_injective (T : TrianglePatch X) : Function.Injective (patchVertex T) := by
  obtain ⟨h₀, h₁, h₂⟩ := determinant_vertices T.x T.p T.q T.nondegenerate
  intro i j h
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | exact (h₀ h).elim
    | exact (h₀ h.symm).elim
    | exact (h₁ h).elim
    | exact (h₁ h.symm).elim
    | exact (h₂ h).elim
    | exact (h₂ h.symm).elim

private theorem interior_developedTriangle_eq (T : TrianglePatch X) (g : X.group) (i : Fin 3) :
    interior (developedTriangle T i g) = developedInterior T g := by
  let G : ℍ ≃ᵢ ℍ := g
  fin_cases i
  · rfl
  · exact congrArg interior (triangle_cyclic (G T.x) (G T.p) (G T.q)).symm
  · exact congrArg interior (((triangle_cyclic (G T.x) (G T.p) (G T.q)).trans
      (triangle_cyclic (G T.p) (G T.q) (G T.x))).symm)

/-- Deck developments of distinct corner occurrences centered at one lift
have disjoint interiors. For two corners of the same face, centering
forces distinct deck motions. This applies to any cuff count. -/
theorem developed_corner_interiors_disjoint {ι F : Type*}
    (patch : F → TrianglePatch X) (face : ι → F) (slot : ι → Fin 3)
    (g : ι → X.group) (x : ℍ)
    (hocc : Function.Injective fun j => (face j, slot j))
    (hface : Pairwise (fun s t => AEDisjoint (Model.volume X) (patch s).face (patch t).face))
    (hcenter : ∀ j, (g j : ℍ ≃ᵢ ℍ) (patchVertex (patch (face j)) (slot j)) = x) :
    Pairwise (fun j l => Disjoint
      (interior (developedTriangle (patch (face j)) (slot j) (g j)))
      (interior (developedTriangle (patch (face l)) (slot l) (g l)))) := by
  intro j l hne
  rw [interior_developedTriangle_eq, interior_developedTriangle_eq]
  by_cases he : face j = face l
  · have hjl : slot j ≠ slot l := fun h => hne (hocc (Prod.ext he h))
    have hg : g j ≠ g l := by
      intro hg
      have hh := (hcenter j).trans (hcenter l).symm
      rw [← he, ← hg] at hh
      exact hjl (patchVertex_injective _ ((g j : ℍ ≃ᵢ ℍ).injective hh))
    rw [← he]
    exact disjoint_developedInteriors_of_ne (patch (face j)) hg
  · exact disjoint_developedInteriors_of_aedisjoint (patch (face j)) (patch (face l)) (g j) (g l) (hface he)

end Bolza.PaperSkeleton.BersDraft.CutMeshExistDevelopedCornersDisjoint
