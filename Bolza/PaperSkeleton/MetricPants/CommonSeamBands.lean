/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.NarrowSeamBand
import Mathlib.Data.Finset.Lattice.Fold

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.CommonSeamBands

open Set Topology Model Theta
open MetricPants.ActualCollars MetricPants.EndComparison
open MetricPants.CutCollarLift MetricPants.CutClosedCollar MetricPants.ClosedCollarWidth
open MetricPants.SeamLiftData MetricPants.ProjectedSeamDisjoint
open MetricPants.SignedSeamBandFeet MetricPants.NarrowSeamBand
open scoped UpperHalfPlane

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {A : Collars D} {b : Bool} {z : ℍ}
variable {hz : X.val.projection z ∈ D.side b}

/-- Choose a single width for all three seams and all three signed
cuffs. A point in a band lies on a seam exactly when its angular
coordinate belongs to an incident foot on that signed cuff. -/
theorem exists_common_exact_seam_bands (q : Fin 3 ≃ Adjacent A b)
    (T : ∀ c : Adjacent A b, InwardLift hz c) (S : Fin 3 → SeamLift A b z)
    (hS : ∀ i, IsEmbedding (projectedSegment (S i)))
    (hStart : ∀ i, cuffLabel hz (S i).startAxis = q i)
    (hEnd : ∀ i, cuffLabel hz (S i).endAxis = q (i + 1)) :
    ∃ (R : Width) (hR : R.val < A.width),
      ∀ (i : Fin 3) (c : Adjacent A b) (u : Icc (0 : ℝ) R.val × UnitAddCircle),
        closedCollar (T c) hR u ∈ range (projectedSegment (S i)) ↔
          (c = q i ∧ collarFoot (T c) R hR u.2 = projectedSegment (S i) 0) ∨
          (c = q (i + 1) ∧ collarFoot (T c) R hR u.2 = projectedSegment (S i) 1) := by
  let B : Width := ⟨A.width / 2, half_pos A.positive⟩
  have hB : B.val < A.width := half_lt_self A.positive
  have hne (i : Fin 3) : cuffLabel hz (S i).startAxis ≠ cuffLabel hz (S i).endAxis := by
    rw [hStart i, hEnd i]
    exact fun h => ReferenceArcAttachment.ne_next i (q.injective h)
  have hlocal (k : Fin 3 × Fin 3) := exists_narrowBand_seam_iff (T (q k.2)) B hB
    (S k.1) (hS k.1) (hne k.1)
  choose d hd htrace using hlocal
  let bound (k : Fin 3 × Fin 3) : ℝ := (d k).val
  let lower : ℝ := Finset.univ.inf' Finset.univ_nonempty bound
  have hpositive : 0 < lower :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ => (d k).property
  let R : Width := ⟨lower, hpositive⟩
  have hle (k : Fin 3 × Fin 3) : R.val ≤ (d k).val := by
    change lower ≤ bound k
    exact Finset.inf'_le bound (Finset.mem_univ k)
  have hRB : R.val < B.val := (hle (0, 0)).trans_lt (hd (0, 0))
  have hR : R.val < A.width := hRB.trans hB
  refine ⟨R, hR, fun i c u => ?_⟩
  obtain ⟨j, rfl⟩ := q.surjective c
  let v := widenCoord hRB.le u
  have hv : v.1.val ≤ (d (i, j)).val := u.1.property.2.trans (hle (i, j))
  have hband : closedCollar (T (q j)) hB v = closedCollar (T (q j)) hR u :=
    closedCollar_widen (T (q j)) hR hB hRB.le u
  have hfoot : collarFoot (T (q j)) B hB v.2 = collarFoot (T (q j)) R hR u.2 :=
    collarFoot_widen (T (q j)) R B hR hB hRB.le u.2
  have h := htrace (i, j) v hv
  rw [hband, hfoot] at h
  refine h.trans ?_
  rw [collarFoot_mem_projectedSegment_iff, hStart i, hEnd i]

end Bolza.PaperSkeleton.MetricPants.CommonSeamBands
