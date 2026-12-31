/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.AlternatingSixEdges
public import Bolza.PaperSkeleton.MetricPants.SignedCuffWalkArc
public import Bolza.PaperSkeleton.MetricPants.SignedSeamBandFeet
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.LabelledSeamWalk

open Set Topology Model Theta
open HyperbolicPants.Gluing
open MetricPants.ActualCollars MetricPants.CutClosedCollar MetricPants.CutCollarLift MetricPants.CutArcLift
open MetricPants.SeamLiftData MetricPants.ProjectedSeamDisjoint MetricPants.SignedSeamBandFeet
open MetricPants.SignedCuffPeriodCut MetricPants.SignedCuffWalkArc MetricPants.AlternatingSixEdges
open scoped UpperHalfPlane

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {A : Collars D} {b : Bool} {z : ℍ}
variable {hz : X.val.projection z ∈ D.side b}

def incoming (S : Fin 3 → SeamLift A b z) (i : Fin 3) : Cut A b z :=
  projectedSegment (S (i - 1)) 1

def outgoing (S : Fin 3 → SeamLift A b z) (i : Fin 3) : Cut A b z :=
  projectedSegment (S i) 0

def walkVertex (S : Fin 3 → SeamLift A b z) : Fin 6 → Cut A b z :=
  alternate (incoming S) (outgoing S)

def walkEdge (q : Fin 3 ≃ Adjacent A b) (T : ∀ c : Adjacent A b, InwardLift hz c)
    (S : Fin 3 → SeamLift A b z) (s t : Fin 3 → ℝ) (side : Fin 3 → Bool) :
    Fin 6 → unitInterval → Cut A b z :=
  alternate (fun i => cuffWalkArc (T (q i)) (s i) (t i) (side i)) (fun i => projectedSegment (S i))

variable (q : Fin 3 ≃ Adjacent A b) (S : Fin 3 → SeamLift A b z)

theorem incoming_signed (hEnd : ∀ i, cuffLabel hz (S i).endAxis = q (i + 1)) (i : Fin 3) :
    incoming S i ∈ signedBoundary hz (q i) := by
  have h := projectedSegment_end_mem_signed (hz := hz) (S (i - 1))
  rw [hEnd (i - 1), sub_add_cancel] at h
  exact h

theorem outgoing_signed (hStart : ∀ i, cuffLabel hz (S i).startAxis = q i) (i : Fin 3) :
    outgoing S i ∈ signedBoundary hz (q i) := by
  have h := projectedSegment_start_mem_signed (hz := hz) (S i)
  rw [hStart i] at h
  exact h

private theorem signed_idx_eq {i j : Fin 3} {p : Cut A b z}
    (hi : p ∈ signedBoundary hz (q i)) (hj : p ∈ signedBoundary hz (q j)) : i = j := by
  by_contra h
  exact disjoint_left.mp (signedBoundary_disjoint hz (fun e => h (q.injective e))) hi hj

theorem prev_ne (i : Fin 3) : i - 1 ≠ i := by
  fin_cases i <;> decide +kernel

private theorem incoming_ne_outgoing
    (hStart : ∀ i, cuffLabel hz (S i).startAxis = q i)
    (hEnd : ∀ i, cuffLabel hz (S i).endAxis = q (i + 1))
    (hdis : Pairwise fun i j => Disjoint (range (projectedSegment (S i))) (range (projectedSegment (S j))))
    (i j : Fin 3) : incoming S i ≠ outgoing S j := by
  intro he
  have hij : i = j := signed_idx_eq q (incoming_signed q S hEnd i) (he.symm ▸ outgoing_signed q S hStart j)
  subst j
  exact (disjoint_left.mp (hdis (prev_ne i))) (mem_range_self 1) ⟨0, he.symm⟩

theorem walkVertex_injective
    (hStart : ∀ i, cuffLabel hz (S i).startAxis = q i)
    (hEnd : ∀ i, cuffLabel hz (S i).endAxis = q (i + 1))
    (hdis : Pairwise fun i j => Disjoint (range (projectedSegment (S i))) (range (projectedSegment (S j)))) :
    Function.Injective (walkVertex S) := by
  intro i j h
  rcases cuff_or_seam i with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
    rcases cuff_or_seam j with ⟨c, rfl⟩ | ⟨c, rfl⟩ <;>
    simp only [walkVertex, alternate_cuff, alternate_seam] at h
  · exact congrArg cuffIndex
      (signed_idx_eq q (incoming_signed q S hEnd a) (h.symm ▸ incoming_signed q S hEnd c))
  · exact (incoming_ne_outgoing q S hStart hEnd hdis a c h).elim
  · exact (incoming_ne_outgoing q S hStart hEnd hdis c a h.symm).elim
  · exact congrArg seamIndex
      (signed_idx_eq q (outgoing_signed q S hStart a) (h.symm ▸ outgoing_signed q S hStart c))

variable (T : ∀ c : Adjacent A b, InwardLift hz c)
variable (s t : Fin 3 → ℝ) (side : Fin 3 → Bool)

theorem walkEdge_start (hs : ∀ i, boundaryAt (T (q i)) (s i) = incoming S i) (j : Fin 6) :
    walkEdge q T S s t side j 0 = walkVertex S j := by
  rcases cuff_or_seam j with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · simpa only [walkEdge, walkVertex, alternate_cuff, cuffWalkArc_start] using hs i
  · simp only [walkEdge, walkVertex, alternate_seam, outgoing]

theorem walkEdge_end (ht : ∀ i, boundaryAt (T (q i)) (t i) = outgoing S i) (j : Fin 6) :
    walkEdge q T S s t side j 1 = walkVertex S (j + 1) := by
  rcases cuff_or_seam j with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · change walkEdge q T S s t side (cuffIndex i) 1 = walkVertex S (seamIndex i)
    simpa only [walkEdge, walkVertex, alternate_cuff, alternate_seam, cuffWalkArc_end] using ht i
  · rw [seamIndex_next]
    simp only [walkEdge, walkVertex, alternate_cuff, alternate_seam, incoming, add_sub_cancel_right]

theorem walkEdge_injective (hst : ∀ i, s i < t i) (hts : ∀ i, t i < s i + 1)
    (he : ∀ i, IsEmbedding (projectedSegment (S i))) (j : Fin 6) :
    Function.Injective (walkEdge q T S s t side j) := by
  rcases cuff_or_seam j with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · simpa only [walkEdge, alternate_cuff] using cuffWalkArc_injective (T (q i)) (hst i) (hts i) (side i)
  · simpa only [walkEdge, alternate_seam] using (he i).injective

theorem walkEdge_continuous (he : ∀ i, IsEmbedding (projectedSegment (S i))) (j : Fin 6) :
    Continuous (walkEdge q T S s t side j) := by
  rcases cuff_or_seam j with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · simpa only [walkEdge, alternate_cuff] using cuffWalkArc_continuous (T (q i)) (s i) (t i) (side i)
  · simpa only [walkEdge, alternate_seam] using (he i).continuous

private theorem cuff_meets_seam_only_at_ends
    (hst : ∀ i, s i < t i) (hts : ∀ i, t i < s i + 1)
    (hStart : ∀ i, cuffLabel hz (S i).startAxis = q i)
    (hEnd : ∀ i, cuffLabel hz (S i).endAxis = q (i + 1))
    (hs : ∀ i, boundaryAt (T (q i)) (s i) = incoming S i)
    (ht : ∀ i, boundaryAt (T (q i)) (t i) = outgoing S i)
    (i j : Fin 3) (u v : unitInterval)
    (h : cuffWalkArc (T (q i)) (s i) (t i) (side i) u = projectedSegment (S j) v) :
    (u = 0 ∨ u = 1) ∧ (v = 0 ∨ v = 1) := by
  have hv : projectedSegment (S j) v ∈ signedBoundary hz (q i) :=
    h ▸ cuffWalkArc_mem (T (q i)) (s i) (t i) (side i) u
  rcases (projectedSegment_mem_signed_iff (hz := hz) (q := q i) (S j) v).mp hv with
    ⟨rfl, hj⟩ | ⟨rfl, hj⟩
  · have hij : i = j := q.injective (hj.trans (hStart j))
    subst i
    have hh : cuffWalkArc (T (q j)) (s j) (t j) (side j) u =
        cuffWalkArc (T (q j)) (s j) (t j) (side j) 1 :=
      h.trans ((cuffWalkArc_end (T (q j)) (s j) (t j) (side j)).trans (ht j)).symm
    exact ⟨Or.inr (cuffWalkArc_injective (T (q j)) (hst j) (hts j) (side j) hh), Or.inl rfl⟩
  · have hij : i = j + 1 := q.injective (hj.trans (hEnd j))
    have hi : i - 1 = j := by rw [hij, add_sub_cancel_right]
    have hx : incoming S i = projectedSegment (S j) 1 := by rw [incoming, hi]
    have hh : cuffWalkArc (T (q i)) (s i) (t i) (side i) u =
        cuffWalkArc (T (q i)) (s i) (t i) (side i) 0 :=
      h.trans ((cuffWalkArc_start (T (q i)) (s i) (t i) (side i)).trans ((hs i).trans hx)).symm
    exact ⟨Or.inl (cuffWalkArc_injective (T (q i)) (hst i) (hts i) (side i) hh), Or.inr rfl⟩

theorem walkEdge_cross
    (hst : ∀ i, s i < t i) (hts : ∀ i, t i < s i + 1)
    (hStart : ∀ i, cuffLabel hz (S i).startAxis = q i)
    (hEnd : ∀ i, cuffLabel hz (S i).endAxis = q (i + 1))
    (hs : ∀ i, boundaryAt (T (q i)) (s i) = incoming S i)
    (ht : ∀ i, boundaryAt (T (q i)) (t i) = outgoing S i)
    (hdis : Pairwise fun i j => Disjoint (range (projectedSegment (S i))) (range (projectedSegment (S j))))
    {i j : Fin 6} {u v : unitInterval} (hij : i ≠ j)
    (h : walkEdge q T S s t side i u = walkEdge q T S s t side j v) : u = 0 ∨ u = 1 := by
  rcases cuff_or_seam i with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
    rcases cuff_or_seam j with ⟨c, rfl⟩ | ⟨c, rfl⟩ <;>
    simp only [walkEdge, alternate_cuff, alternate_seam] at h
  · have hac : q a ≠ q c := fun e => hij (congrArg cuffIndex (q.injective e))
    exact (disjoint_left.mp (signedBoundary_disjoint hz hac)
      (cuffWalkArc_mem (T (q a)) (s a) (t a) (side a) u)
      (h.symm ▸ cuffWalkArc_mem (T (q c)) (s c) (t c) (side c) v)).elim
  · exact (cuff_meets_seam_only_at_ends q S T s t side hst hts hStart hEnd hs ht a c u v h).1
  · exact (cuff_meets_seam_only_at_ends q S T s t side hst hts hStart hEnd hs ht c a v u h.symm).2
  · have hac : a ≠ c := fun e => hij (congrArg seamIndex e)
    exact ((disjoint_left.mp (hdis hac)) (mem_range_self u) ⟨v, h.symm⟩).elim

end Bolza.PaperSkeleton.MetricPants.LabelledSeamWalk
