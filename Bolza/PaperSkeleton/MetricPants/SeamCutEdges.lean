/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.SignedCuffPeriodCut
public import Bolza.PaperSkeleton.MetricPants.ProjectedSeamDisjoint

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.SeamCutEdges

open Set Topology Model Theta
open MetricPants.ActualCollars MetricPants.LiftedSides MetricPants.CutPieceCover MetricPants.CutArcLift
open MetricPants.CutCollarLift MetricPants.SignedCuffPeriodCut MetricPants.SeamLiftData
open MetricPants.SeamLiftTranslate MetricPants.ProjectedSeamDisjoint
open scoped UpperHalfPlane

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {A : Collars D} {b : Bool} {z : ℍ}
variable {hz : X.val.projection z ∈ D.side b}

/-- The two feet on the same signed cuff are distinct and divide its
native period into the two arcs used in the two boundary walks. -/
theorem successive_seams_split_cuff (S T : SeamLift A b z) {q : Adjacent A b}
    (B : InwardLift hz q) (hS : cuffLabel hz S.endAxis = q) (hT : cuffLabel hz T.startAxis = q)
    (hd : Disjoint (range (projectedSegment S)) (range (projectedSegment T))) :
    ∃ s t : ℝ, s < t ∧ t < s + 1 ∧
        boundaryAt B s = projectedSegment S 1 ∧ boundaryAt B t = projectedSegment T 0 ∧
      signedBoundary hz q \ {projectedSegment S 1, projectedSegment T 0} =
        boundaryAt B '' Ioo s t ∪ boundaryAt B '' Ioo t (s + 1) := by
  have he : projectedSegment S 1 ∈ signedBoundary hz q :=
    (projects_into_signed_boundary_iff hz q (S.segment 1)).mpr ⟨S.endAxis, hS, S.segment_end⟩
  have hb : projectedSegment T 0 ∈ signedBoundary hz q :=
    (projects_into_signed_boundary_iff hz q (T.segment 0)).mpr ⟨T.startAxis, hT, T.segment_start⟩
  exact signed_cuff_split_at_feet B he hb
    (fun h => (disjoint_left.mp hd) (mem_range_self 1) ⟨0, h.symm⟩)

/-- Two lifts of the same parametrized seam have equal native endpoint
distance. This applies after reversing a boundary walk's seam direction
when needed. -/
theorem distance_eq_of_same_projected_seam (S T : SeamLift A b z)
    (h : projectedSegment S = projectedSegment T) :
    dist (S.segment 0).val (S.segment 1).val = dist (T.segment 0).val (T.segment 1).val := by
  let C := piece X.val (D.side b) z
  obtain ⟨k, hk⟩ := (cutProject_eq_iff X.val C (S.segment 0) (T.segment 0)).mp (congrFun h 0)
  let F := (moveClosed X.val C k).comp S.segment
  have hF₀ : F 0 = T.segment 0 := Subtype.ext hk
  have hF : cutProject X.val C ∘ F = cutProject X.val C ∘ T.segment := by
    funext t
    exact (cutProject_moveClosed X.val C k (S.segment t)).trans (congrFun h t)
  have hFT := (cutProject_covering X.val C).eq_of_comp_eq F.continuous T.segment.continuous hF 0 hF₀
  have hd : ∀ t, (k.val : ℍ ≃ᵢ ℍ) (S.segment t).val = (T.segment t).val :=
    fun t => congrArg (fun u : closure C => u.val) (congrFun hFT t)
  rw [← hd 0, ← hd 1, (k.val : ℍ ≃ᵢ ℍ).dist_eq]

end Bolza.PaperSkeleton.MetricPants.SeamCutEdges
