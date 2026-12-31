/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.ActualHexagonsWalk

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.ActualHexagonsEdges

open Set Topology Model Theta HyperbolicPants.Gluing
open MetricPants.ActualCollars MetricPants.CutCollarLift MetricPants.SeamLiftData
open MetricPants.CutPieceCover MetricPants.SeamLiftTranslate MetricPants.ProjectedSeamDisjoint
open MetricPants.SeamComplementCover MetricPants.ActualLiftedSeamChambers
open MetricPants.LabelledSeamWalk MetricPants.AlternatingSixEdges
open MetricPants.SignedCuffPeriodCut MetricPants.SignedCuffWalkArc
open MetricPants.ActualHexagonsClosure MetricPants.ActualHexagonsWalk
open scoped UpperHalfPlane

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {A : Collars D} {b : Bool} {z : ℍ}
variable {hz : X.val.projection z ∈ D.side b}

variable {Ω : Set ℍ} {q : Fin 3 ≃ Adjacent A b} {T : ∀ c : Adjacent A b, InwardLift hz c}
variable {S : Fin 3 → SeamLift A b z} {s t : Fin 3 → ℝ} {side : Fin 3 → Bool}

theorem seam_edge_translate (W : LiftedWalk D b z Ω (walkVertex S) (walkEdge q T S s t side))
    (i : Fin 3) :
    ∃ k : PieceStabilizer D b z, W.edge (seamIndex i) = (translate (S i) k).segment := by
  have hproj (v : unitInterval) :
      project D b z (W.edge (seamIndex i) v) = projectedSegment (S i) v := by
    simpa only [walkEdge, alternate_seam] using W.projects_edge (seamIndex i) v
  obtain ⟨k, hk⟩ := (cutProject_eq_iff X.val _ ((S i).segment 0) (W.edge (seamIndex i) 0)).mp
    (hproj 0).symm
  let B := translate (S i) k
  have he : project D b z ∘ B.segment = project D b z ∘ W.edge (seamIndex i) := by
    funext v
    exact (cutProject_moveClosed X.val _ k ((S i).segment v)).trans (hproj v).symm
  have heq := (cutProject_covering X.val _).eq_of_comp_eq B.segment.continuous
    (W.edge (seamIndex i)).continuous he 0 (Subtype.ext hk)
  exact ⟨k, ContinuousMap.ext (fun v => (congrFun heq v).symm)⟩

theorem rawCuffPoint_continuous {c : Adjacent A b} (B : InwardLift hz c) :
    Continuous (rawPoint B 0) := by
  have hpair : Continuous (fun θ : ℝ => ((0 : ℝ), θ)) := continuous_const.prodMk continuous_id
  have hraw : Continuous (fun x : ℝ × ℝ => rawPoint B x.1 x.2) := rawPoint_continuous B
  have hcomp : Continuous ((fun x : ℝ × ℝ => rawPoint B x.1 x.2) ∘
      (fun θ : ℝ => ((0 : ℝ), θ))) := hraw.comp hpair
  exact hcomp.congr (fun θ => rfl)

theorem cuffWalkParameter_continuous (s t : ℝ) (bit : Bool) :
    Continuous (cuffWalkParameter s t bit) := by
  unfold cuffWalkParameter
  fun_prop

def rawCuffArc {c : Adjacent A b} (B : InwardLift hz c) (s t : ℝ) (bit : Bool) :
    C(unitInterval, ClosedPiece D b z) := by
  let path : unitInterval → ℍ := rawPoint B 0 ∘ cuffWalkParameter s t bit
  have hpath : Continuous path := by
    change Continuous (rawPoint B 0 ∘ cuffWalkParameter s t bit)
    exact (rawCuffPoint_continuous B).comp (cuffWalkParameter_continuous s t bit)
  have hclosed (v : unitInterval) : path v ∈ ClosedPiece D b z :=
    (B.boundary.incident (rawPoint_zero B (cuffWalkParameter s t bit v))).1
  exact ⟨fun v => ⟨path v, hclosed v⟩, hpath.subtype_mk hclosed⟩

private theorem rawCuffArc_projects {c : Adjacent A b} (B : InwardLift hz c)
    (s t : ℝ) (bit : Bool) (v : unitInterval) :
    project D b z (rawCuffArc B s t bit v) = cuffWalkArc B s t bit v := rfl

theorem cuff_edge_translate (W : LiftedWalk D b z Ω (walkVertex S) (walkEdge q T S s t side))
    (i : Fin 3) :
    ∃ k : PieceStabilizer D b z,
      W.edge (cuffIndex i) =
        (moveClosed X.val _ k).comp (rawCuffArc (T (q i)) (s i) (t i) (side i)) := by
  let P := rawCuffArc (T (q i)) (s i) (t i) (side i)
  have hproj (v : unitInterval) :
      project D b z (W.edge (cuffIndex i) v) = project D b z (P v) := by
    have hw : project D b z (W.edge (cuffIndex i) v) =
        cuffWalkArc (T (q i)) (s i) (t i) (side i) v := by
      simpa only [walkEdge, alternate_cuff] using W.projects_edge (cuffIndex i) v
    exact hw.trans (rawCuffArc_projects (T (q i)) (s i) (t i) (side i) v).symm
  obtain ⟨k, hk⟩ := (cutProject_eq_iff X.val _ (P 0) (W.edge (cuffIndex i) 0)).mp (hproj 0).symm
  let Q := (moveClosed X.val _ k).comp P
  have he : project D b z ∘ Q = project D b z ∘ W.edge (cuffIndex i) := by
    funext v
    exact (cutProject_moveClosed X.val _ k (P v)).trans (hproj v).symm
  have heq := (cutProject_covering X.val _).eq_of_comp_eq Q.continuous
    (W.edge (cuffIndex i)).continuous he 0 (Subtype.ext hk)
  exact ⟨k, ContinuousMap.ext (fun v => (congrFun heq v).symm)⟩

end Bolza.PaperSkeleton.MetricPants.ActualHexagonsEdges
