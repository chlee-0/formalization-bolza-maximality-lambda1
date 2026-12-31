/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshExistNumberedCuffCycles
public import Bolza.PaperSkeleton.BersDraft.CutMeshExistSignedLiftCover
import Bolza.PaperSkeleton.Straightening.Simplicity

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshExistNumberedVertexLifts

open Set Convexity Model Geodesics
open Straightening.Simplicity (projection_eq_iff_deck)
open Straightening.AxisTranslations (deck_eval_injective)
open CutMeshClosedFan CutMeshCellRealization CutMeshPolygonMarks
open CutMeshExistRefinedFaces CutMeshExistRefinedGraphCover
open CutMeshExistRefinedFaceLabels CutMeshExistRefinedCharacteristic
open CutMeshExistNumberedCuffCycles CutMeshExistSignedLiftCover
open CutTopologyCuffAxes CutTopologyCuffCylinder CutTopologyCutCore CutTopologySignedEdgeCopies
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}
variable {A : CuffAxes c} {D : CuffCollars c} {o : ℍ}
variable {P : MarkedPolygonFamily A D o} {k : Fin P.core.count} {n v : ℕ}

/-- The deck motion centering a native corner on a specified lift is unique.
This only uses the surface cover and is independent of the cuff count. -/
theorem existsUnique_deck_center {u z : ℍ} (h : X.projection u = X.projection z) :
    ∃! g : X.group, (g : ℍ ≃ᵢ ℍ) u = z := by
  obtain ⟨g, hg⟩ := (projection_eq_iff_deck X u z).mp h
  exact ⟨g, hg, fun j hj => deck_eval_injective X u (hj.trans hg.symm)⟩

private theorem refinedCorner_graph (s : RefinedFace P k n) (i : Fin 3) (z : ℍ)
    (g : X.group) (hg : (g : ℍ ≃ᵢ ℍ) (nativeCorner s.2.val i) = z) :
    (z, refinedCornerImage s i) ∈ refinedGraph s g :=
  ⟨refinedSimplexChart s (StdSimplex.single i),
    Prod.ext ((congrArg (g : ℍ ≃ᵢ ℍ) (refinedSimplexChart_corner s i)).trans hg) rfl⟩

/-- Every numbered corner occurrence over a compressed interior point
admits a unique actual deck development to the chosen native lift. -/
theorem numberedInterior_corner_development (ν : refinedVertexLabels P k n ≃ Fin v)
    (a : Fin v) (z : ℍ) (hz : X.projection z ∈ cuffComplement c)
    (ha : (ν.symm a).val = (P.core.compression ⟨X.projection z, hz⟩).val)
    (s : RefinedFace P k n) (i : Fin 3) (hi : numberedRefinedCorner ν s i = a) :
    ∃! g : X.group, (g : ℍ ≃ᵢ ℍ) (nativeCorner s.2.val i) = z ∧
      (z, (ν.symm a).val) ∈ refinedGraph s g := by
  have he : refinedCornerImage s i = (ν.symm a).val :=
    (numberedRefinedCorner_point ν s i).symm.trans (congrArg (fun b => (ν.symm b).val) hi)
  let w := refinedSimplexChart s (StdSimplex.single i)
  have hp := refinedFace_projection_eq_of_compression s w ⟨X.projection z, hz⟩ (he.trans ha)
  have hu : X.projection (nativeCorner s.2.val i) = X.projection z :=
    (congrArg X.projection (refinedSimplexChart_corner s i)).symm.trans hp
  obtain ⟨g, hg, huniq⟩ := existsUnique_deck_center hu
  have hgraph := refinedCorner_graph s i z g hg
  rw [he] at hgraph
  exact ⟨g, ⟨hg, hgraph⟩, fun j hj => huniq j hj.1⟩

/-- Every numbered corner occurrence on a specified signed cuff copy
admits a unique actual deck development to the chosen lift of the cuff. -/
theorem numberedSigned_corner_development (ν : refinedVertexLabels P k n ≃ Fin v)
    (a : Fin v) (b : Fin 3 × Bool) (z : ℍ) (hz : X.projection z ∈ range (c b.1).path)
    (ha : (ν.symm a).val = signedCuffPoint D b.1 b.2 ⟨X.projection z, hz⟩)
    (s : RefinedFace P k n) (i : Fin 3) (hi : numberedRefinedCorner ν s i = a) :
    ∃! g : X.group, (g : ℍ ≃ᵢ ℍ) (nativeCorner s.2.val i) = z ∧
      (z, (ν.symm a).val) ∈ refinedGraph s g := by
  have he : refinedCornerImage s i = (ν.symm a).val :=
    (numberedRefinedCorner_point ν s i).symm.trans (congrArg (fun t => (ν.symm t).val) hi)
  let w := refinedSimplexChart s (StdSimplex.single i)
  have hp := faceMap_projection_eq_of_signed P s.1.val (parentPoint s w) b ⟨X.projection z, hz⟩
    (he.trans ha)
  have hu : X.projection (nativeCorner s.2.val i) = X.projection z :=
    (congrArg X.projection (refinedSimplexChart_corner s i)).symm.trans hp
  obtain ⟨g, hg, huniq⟩ := existsUnique_deck_center hu
  have hgraph := refinedCorner_graph s i z g hg
  rw [he] at hgraph
  exact ⟨g, ⟨hg, hgraph⟩, fun j hj => huniq j hj.1⟩

end Bolza.PaperSkeleton.BersDraft.CutMeshExistNumberedVertexLifts
