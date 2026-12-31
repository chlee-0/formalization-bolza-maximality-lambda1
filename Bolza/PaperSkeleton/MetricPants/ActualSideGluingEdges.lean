/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.ActualHexagons
public import Bolza.HyperbolicPants.Topology

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.ActualSideGluingEdges

open Set Topology Model Theta HyperbolicPants.Gluing
open HyperbolicPolygons.Hexagon HyperbolicPolygons.Area ThinPartFanMeasure
open MetricPants.ActualCollars MetricPants.CutCollarLift MetricPants.CutPieceCover
open MetricPants.SeamLiftData MetricPants.ProjectedSeamDisjoint
open MetricPants.ActualHexagons MetricPants.ActualHexagonsFrontier
open MetricPants.ActualHexagonsWalk MetricPants.ActualHexagonsClosure
open MetricPants.SeamComplementCover MetricPants.SeamChamberOrbits
open MetricPants.LabelledSeamWalk
open scoped UpperHalfPlane

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {A : Collars D} {b : Bool} {z : ℍ}
variable {hz : X.val.projection z ∈ D.side b}
variable {q : Fin 3 ≃ Adjacent A b} {T : ∀ c : Adjacent A b, InwardLift hz c}
variable {S : Fin 3 → SeamLift A b z} {s t : Fin 3 → ℝ} {side : Fin 3 → Bool}

/-- The closed-region inclusion for a lift obtained from the seam cut. -/
def closedPoint (w : ℍ) (G : ChamberHexagon (chamber S w) q T S s t side)
    (p : Piece G.hexagon) : ClosedPiece D b z :=
  ⟨p.val, closure_minimal (chamber_subset_closedPiece S w) isClosed_closure
    (G.region_eq ▸ p.property)⟩

def cutMap (w : ℍ) (G : ChamberHexagon (chamber S w) q T S s t side)
    (p : Piece G.hexagon) : BaseCut D b z :=
  project D b z (closedPoint w G p)

theorem cutMap_continuous (w : ℍ) (G : ChamberHexagon (chamber S w) q T S s t side) :
    Continuous (cutMap w G) :=
  (cutProject_continuous X.val _).comp (continuous_subtypeVal.subtype_mk _)

theorem cutMap_injective (w : ℍ) (G : ChamberHexagon (chamber S w) q T S s t side) :
    Function.Injective (cutMap w G) := by
  intro p p' he
  have h : closedPoint w G p = closedPoint w G p' := G.proj_inj p.property p'.property he
  exact Subtype.ext (congrArg (fun v : ClosedPiece D b z => v.val) h)

theorem range_cutMap (w : ℍ) (G : ChamberHexagon (chamber S w) q T S s t side) :
    range (cutMap w G) = closure (projects D b z (chamber S w)) := by
  letI cutHausdorff : T2Space (BaseCut D b z) := cutPiece_t2 X.val _
  apply Subset.antisymm
  · rintro _ ⟨p, rfl⟩
    exact project_mem_closure S w rfl (closedPoint w G p) (G.region_eq ▸ p.property)
  · apply closure_minimal
    · rintro _ ⟨p, hp, rfl⟩
      change p.val ∈ chamber S w at hp
      have hmem : p.val ∈ region G.hexagon := by
        rw [G.region_eq]
        exact subset_closure hp
      refine ⟨⟨p.val, hmem⟩, ?_⟩
      exact congrArg (project D b z) (Subtype.ext rfl)
    · exact (isCompact_range (cutMap_continuous w G)).isClosed

/-- The labelled walk parametrizes the whole closed side of the actual
hexagon, with the same initial and terminal vertices. -/
theorem side_range {Ω : Set ℍ} (G : ChamberHexagon Ω q T S s t side)
    (hst : ∀ i, s i < t i) (hts : ∀ i, t i < s i + 1)
    (he : ∀ i, IsEmbedding (projectedSegment (S i))) (j : Fin 6) :
    G.hexagon.side j = range (G.cyclic.located.walk.path j) := by
  rw [G.cyclic.located.range_path hst hts he j]
  change spoke (G.hexagon.vertex j) (G.hexagon.vertex (j + 1)) = _
  rw [G.vertex_eq, spoke_eq_range]

theorem edge_cutMap (w : ℍ) (G : ChamberHexagon (chamber S w) q T S s t side)
    (hst : ∀ i, s i < t i) (hts : ∀ i, t i < s i + 1)
    (he : ∀ i, IsEmbedding (projectedSegment (S i)))
    (j : Fin 6) (v : unitInterval) (p : Piece G.hexagon)
    (hp : p.val = G.cyclic.located.walk.path j v) :
    cutMap w G p = walkEdge q T S s t side j v := by
  have hp' : closedPoint w G p = G.cyclic.located.walk.edge j v := Subtype.ext hp
  exact (congrArg (project D b z) hp').trans (G.cyclic.located.walk.projects_edge j v)

theorem side_point {Ω : Set ℍ} (G : ChamberHexagon Ω q T S s t side)
    (hst : ∀ i, s i < t i) (hts : ∀ i, t i < s i + 1)
    (he : ∀ i, IsEmbedding (projectedSegment (S i))) (j : Fin 6) (v : unitInterval) :
    G.cyclic.located.walk.path j v ∈ G.hexagon.side j :=
  (side_range G hst hts he j).symm ▸ mem_range_self v

end Bolza.PaperSkeleton.MetricPants.ActualSideGluingEdges
