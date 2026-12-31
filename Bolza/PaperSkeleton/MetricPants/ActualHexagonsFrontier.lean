/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.ActualHexagonsChord
public import Bolza.PaperSkeleton.MetricPants.ActualHexagonsEdges

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.ActualHexagonsFrontier

open Set Topology Model Theta HyperbolicPants.Gluing HyperbolicPolygons.Lines
open MetricPants.ActualCollars MetricPants.CutCollarLift MetricPants.CutPieceCover
open MetricPants.SeamLiftData MetricPants.SeamLiftTranslate MetricPants.ProjectedSeamDisjoint
open MetricPants.ActualLiftedSeamChambers MetricPants.LabelledSeamWalk MetricPants.AlternatingSixEdges
open MetricPants.LiftedSupports MetricPants.SignedCuffPeriodCut MetricPants.SignedCuffWalkArc
open MetricPants.ActualHexagonsWalk MetricPants.ActualHexagonsEdges MetricPants.ActualHexagonsChord
open ThinPartNativeHalfspaces
open scoped UpperHalfPlane

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {A : Collars D} {b : Bool} {z : ℍ}
variable {hz : X.val.projection z ∈ D.side b}

structure ChamberFrontier (Ω : Set ℍ) (q : Fin 3 ≃ Adjacent A b)
    (T : ∀ c : Adjacent A b, InwardLift hz c) (S : Fin 3 → SeamLift A b z)
    (s t : Fin 3 → ℝ) (side : Fin 3 → Bool) where
  walk : LiftedWalk D b z Ω (walkVertex S) (walkEdge q T S s t side)
  seamDeck : Fin 3 → PieceStabilizer D b z
  cuffDeck : Fin 3 → PieceStabilizer D b z
  seam_eq : ∀ i, walk.edge (seamIndex i) = (translate (S i) (seamDeck i)).segment
  cuff_eq : ∀ i, walk.edge (cuffIndex i) =
    (moveClosed X.val _ (cuffDeck i)).comp (rawCuffArc (T (q i)) (s i) (t i) (side i))

variable {Ω : Set ℍ} {q : Fin 3 ≃ Adjacent A b} {T : ∀ c : Adjacent A b, InwardLift hz c}
variable {S : Fin 3 → SeamLift A b z} {s t : Fin 3 → ℝ} {side : Fin 3 → Bool}

def ChamberFrontier.seam (B : ChamberFrontier Ω q T S s t side) (i : Fin 3) : SeamLift A b z :=
  translate (S i) (B.seamDeck i)

def ChamberFrontier.line (B : ChamberFrontier Ω q T S s t side) : Fin 6 → GeodesicLine :=
  alternate (fun i => (B.seam i).startLine) (fun i => (B.seam i).line)

theorem locateWalk (W : LiftedWalk D b z Ω (walkVertex S) (walkEdge q T S s t side)) :
    Nonempty (ChamberFrontier Ω q T S s t side) := by
  classical
  choose g hg using seam_edge_translate W
  choose k hk using cuff_edge_translate W
  exact ⟨⟨W, g, k, hg, hk⟩⟩

theorem ChamberFrontier.cuff_path_translated_axis (B : ChamberFrontier Ω q T S s t side)
    (i : Fin 3) (v : unitInterval) :
    B.walk.path (cuffIndex i) v ∈ (translateAxis (T (q i)).boundary (B.cuffDeck i)).axis := by
  change (B.walk.edge (cuffIndex i) v).val ∈ _
  rw [B.cuff_eq]
  exact mem_image_of_mem _ (rawPoint_zero (T (q i)) (cuffWalkParameter (s i) (t i) (side i) v))

theorem ChamberFrontier.cuff_axis_eq (B : ChamberFrontier Ω q T S s t side) (i : Fin 3) :
    (translateAxis (T (q i)).boundary (B.cuffDeck i)).axis = (B.seam i).startAxis.axis := by
  have hf : B.walk.path (cuffIndex i) 1 ∈ (B.seam i).startAxis.axis := by
    change (B.walk.edge (cuffIndex i) 1).val ∈ _
    rw [B.walk.joins]
    change (B.walk.edge (seamIndex i) 0).val ∈ _
    rw [B.seam_eq]
    exact (B.seam i).segment_start
  exact axes_eq_of_common_point _ _ (B.cuff_path_translated_axis i 1) hf

theorem ChamberFrontier.cuff_path_axis (B : ChamberFrontier Ω q T S s t side)
    (i : Fin 3) (v : unitInterval) :
    B.walk.path (cuffIndex i) v ∈ (B.seam i).startAxis.axis :=
  B.cuff_axis_eq i ▸ B.cuff_path_translated_axis i v

theorem ChamberFrontier.path_on_line (B : ChamberFrontier Ω q T S s t side)
    (j : Fin 6) (v : unitInterval) : B.walk.path j v ∈ (B.line j).carrier := by
  rcases cuff_or_seam j with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rw [ChamberFrontier.line, alternate_cuff, (B.seam i).start_carrier]
    exact B.cuff_path_axis i v
  · rw [ChamberFrontier.line, alternate_seam]
    change (B.walk.edge (seamIndex i) v).val ∈ _
    rw [B.seam_eq]
    exact (B.seam i).segment_on_line v

theorem ChamberFrontier.path_end (B : ChamberFrontier Ω q T S s t side) (j : Fin 6) :
    B.walk.path j 1 = B.walk.vertex (j + 1) :=
  congrArg Subtype.val (B.walk.joins j)

theorem ChamberFrontier.range_path (B : ChamberFrontier Ω q T S s t side)
    (hst : ∀ i, s i < t i) (hts : ∀ i, t i < s i + 1)
    (he : ∀ i, IsEmbedding (projectedSegment (S i))) (j : Fin 6) :
    range (B.walk.path j) = range (pathPoint (B.walk.vertex j) (B.walk.vertex (j + 1))) := by
  have h := range_eq_chord (B.line j) (B.walk.path j)
    (B.walk.path_injective j (walkEdge_injective q S T s t side hst hts he j)) (B.path_on_line j)
  rw [B.path_end j] at h
  exact h

theorem ChamberFrontier.frontier_eq (B : ChamberFrontier Ω q T S s t side)
    (hst : ∀ i, s i < t i) (hts : ∀ i, t i < s i + 1)
    (he : ∀ i, IsEmbedding (projectedSegment (S i))) :
    frontier Ω = ⋃ j, range (pathPoint (B.walk.vertex j) (B.walk.vertex (j + 1))) := by
  simp_rw [← B.range_path hst hts he]
  ext x
  constructor
  · intro hx
    obtain ⟨j, v, hv⟩ := B.walk.covers x hx
    exact mem_iUnion.mpr ⟨j, v, hv⟩
  · intro hx
    obtain ⟨j, v, rfl⟩ := mem_iUnion.mp hx
    exact B.walk.on_frontier j v

end Bolza.PaperSkeleton.MetricPants.ActualHexagonsFrontier
