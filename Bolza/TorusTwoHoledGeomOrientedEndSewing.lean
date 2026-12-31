/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledGeomVertexDarts
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsDisk
public import Bolza.TorusSideHandleSlotOrientation
import all Bolza.TorusTwoHoledCutDirectedEndpoints
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledGeomOrientedEndSewing

open Set Topology Convexity
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshEqualityPantsDisk
open TorusTwoHoledCutCappedParity TorusTwoHoledCutOrientedSlots TorusTwoHoledCutDirectedEndpoints
open TorusTwoHoledGeomVertexDarts
open TorusSideHandleSlotOrientation

variable {Y : Type} [TopologicalSpace Y] {v e f b : ℕ}
variable {K : CWComplex (univ : Set Y)} {M : SurfaceMesh v e f b}

private theorem slotPoint_at_start (R : CellRealization K M) (O : OrientedSlots M)
    (sense : Fin f → ℤ) (hface : ∀ q, O.facePositive q = if sense q = 1 then true else false)
    (p : Fin f × Fin 3) :
    slotPoint R p (StdSimplex.single (startEndpoint (sense p.1) (R.edgeParameter p.1 p.2))) =
      ⟨p.1, StdSimplex.single (firstCorner O p)⟩ := by
  have h := endpointIndex_image (R.edgeParameter p.1 p.2) (if sense p.1 = 1 then 0 else 1)
  change (R.edgeParameter p.1 p.2) (StdSimplex.single (if sense p.1 = 1 then 0 else 1)) =
    StdSimplex.single (startEndpoint (sense p.1) (R.edgeParameter p.1 p.2)) at h
  rw [slotPoint, ← h, Homeomorph.symm_apply_apply, StdSimplex.map_single]
  by_cases hc : sense p.1 = 1 <;> simp [hc, firstCorner, hface, sideCorner]

private theorem slotPoint_at_end (R : CellRealization K M) (O : OrientedSlots M)
    (sense : Fin f → ℤ) (hface : ∀ q, O.facePositive q = if sense q = 1 then true else false)
    (p : Fin f × Fin 3) :
    slotPoint R p (StdSimplex.single (endEndpoint (sense p.1) (R.edgeParameter p.1 p.2))) =
      ⟨p.1, StdSimplex.single (lastCorner O p)⟩ := by
  have h := endpointIndex_image (R.edgeParameter p.1 p.2) (if sense p.1 = 1 then 1 else 0)
  change (R.edgeParameter p.1 p.2) (StdSimplex.single (if sense p.1 = 1 then 1 else 0)) =
    StdSimplex.single (endEndpoint (sense p.1) (R.edgeParameter p.1 p.2)) at h
  rw [slotPoint, ← h, Homeomorph.symm_apply_apply, StdSimplex.map_single]
  by_cases hc : sense p.1 = 1 <;> simp [hc, lastCorner, hface, sideCorner]

private theorem finTwo_cases (j a b : Fin 2) (h : a ≠ b) : j = a ∨ j = b := by
  fin_cases j <;> fin_cases a <;> fin_cases b <;> simp_all

/-- Sewing two interior edge occurrences identifies their actual
endpoint indices. Opposite attaching signs give a step of the vertex
successor, including when the edge has a repeated vertex label. -/
theorem sewn_endpoints_sameCycle (R : CellRealization K M) (O : OrientedSlots M)
    (sense : Fin f → ℤ) (hsense : ∀ q, sense q ^ 2 = 1)
    (hface : ∀ q, O.facePositive q = if sense q = 1 then true else false)
    (p q : Fin f × Fin 3) (he : M.faceEdge p.1 p.2 = M.faceEdge q.1 q.2) (hne : p ≠ q)
    (hc : faceSlotSign R sense p + faceSlotSign R sense q = 0) (j : Fin 2) :
    ∃ i l : Fin 3,
      slotPoint R p (StdSimplex.single j) = ⟨p.1, StdSimplex.single i⟩ ∧
      slotPoint R q (StdSimplex.single j) = ⟨q.1, StdSimplex.single l⟩ ∧
      (faceNext O * edgeReversal e).SameCycle (cornerDart O p.1 i) (cornerDart O q.1 l) := by
  let E := R.edgeParameter p.1 p.2
  let G := R.edgeParameter q.1 q.2
  have hstart : startEndpoint (sense p.1) E = endEndpoint (sense q.1) G :=
    endpoints_of_opposite (sense q.1) (sense p.1) (hsense q.1) (hsense p.1) G E
      ((add_comm _ _).trans hc)
  have hend : startEndpoint (sense q.1) G = endEndpoint (sense p.1) E :=
    endpoints_of_opposite (sense p.1) (sense q.1) (hsense p.1) (hsense q.1) E G hc
  rcases finTwo_cases j (startEndpoint (sense p.1) E) (endEndpoint (sense p.1) E)
    (endpoints_ne (sense p.1) E) with hj | hj
  · refine ⟨firstCorner O p, lastCorner O q, ?_, ?_, ?_⟩
    · rw [hj]
      exact slotPoint_at_start R O sense hface p
    · rw [hj, hstart]
      exact slotPoint_at_end R O sense hface q
    · rw [cornerDart_first, cornerDart_last, ← paired_triangleDarts O he hne]
      exact vertexStep_sameCycle O (triangleDart O p)
  · refine ⟨lastCorner O p, firstCorner O q, ?_, ?_, ?_⟩
    · rw [hj]
      exact slotPoint_at_end R O sense hface p
    · rw [hj, ← hend]
      exact slotPoint_at_start R O sense hface q
    · rw [cornerDart_last, cornerDart_first, ← paired_triangleDarts O he.symm hne.symm]
      exact (vertexStep_sameCycle O (triangleDart O q)).symm

end Bolza.TorusTwoHoledGeomOrientedEndSewing
