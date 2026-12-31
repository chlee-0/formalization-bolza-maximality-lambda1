/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusSideHandleSlotDevelopment
public import Bolza.TorusSideHandleTreeSignRatio
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusSideHandlePairedDevelopment

open Set Topology PaperSkeleton.Model
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshDualTree
open PaperSkeleton.BersDraft.CutMeshTriangleBoundary (openSpoke)
open ThinPartFanTriangles (triangle)
open ThinPartTriangleSquare (determinant)
open ThinPartNativeHalfspaces (coordinates interpolate coordinates_interpolate)
open TorusSideHandleSlotDevelopment TorusSideHandleSlotOrientation TorusSideHandleTreeSigns
open TorusSideHandleTriangleSigns TorusSideHandleTreeSignRatio TorusSideHandleFaceRamps
open scoped UpperHalfPlane

private theorem exists_point_openSpoke (x y : ℍ) : ∃ w, w ∈ openSpoke x y := by
  let t : ℝ := 1 / 2
  have ht : t ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num [t], by norm_num [t]⟩
  have ht0 : 0 ≤ t := ht.1.le
  have ht1 : t ≤ 1 := ht.2.le
  refine ⟨interpolate x y t ht0 ht1, ?_⟩
  change coordinates (interpolate x y t ht0 ht1) ∈ openSegment ℝ (coordinates x) (coordinates y)
  rw [openSegment_eq_image]
  exact ⟨t, ht, (coordinates_interpolate x y t ht0 ht1).symm⟩

variable {Y : Type} [TopologicalSpace Y] {v e f b : ℕ}
variable {K : CWComplex (univ : Set Y)} {M : SurfaceMesh v e f b}

/-- The local geometric data needed for one comparison of two actual
slots. The two translated triangles use the same ordered edge. -/
structure PairedDevelopment (X : Surface) (R : CellRealization K M)
    (V : Fin f → Fin 3 → ℍ) (p q : Fin f × Fin 3) where
  x : ℍ
  y : ℍ
  left : SlotDevelopment X (R.edgeParameter p.1 p.2) (V p.1) p.2 x y
  right : SlotDevelopment X (R.edgeParameter q.1 q.2) (V q.1) q.2 x y
  disjointInteriors : Disjoint (interior (triangle x y left.apex)) (interior (triangle x y right.apex))

/-- The affine sign of each chosen ordered face lift. -/
def faceSign (V : Fin f → Fin 3 → ℍ) (q : Fin f) : ℤ :=
  triangleSign (V q 0) (V q 1) (V q 2)

theorem faceSign_sq (V : Fin f → Fin 3 → ℍ) (q : Fin f) : faceSign V q ^ 2 = 1 :=
  triangleSign_sq _ _ _

/-- The slot signs obtained from actual developed triangles cancel after
the common-edge alignment. The face choices are independent of the edge. -/
theorem PairedDevelopment.cancel {X : Surface} {R : CellRealization K M}
    {V : Fin f → Fin 3 → ℍ} {p q : Fin f × Fin 3} (P : PairedDevelopment X R V p q)
    (hp : determinant (V p.1 0) (V p.1 1) (V p.1 2) ≠ 0)
    (hq : determinant (V q.1 0) (V q.1 1) (V q.1 2) ≠ 0) :
    faceSlotSign R (faceSign V) p + faceSlotSign R (faceSign V) q = 0 := by
  obtain ⟨hD₁, hsign₁⟩ := P.left.sign_from_edge hp
  obtain ⟨hD₂, hsign₂⟩ := P.right.sign_from_edge hq
  obtain ⟨w, hw⟩ := exists_point_openSpoke P.x P.y
  change triangleSign (V p.1 0) (V p.1 1) (V p.1 2) * attachingDirection (R.edgeParameter p.1 p.2) +
    triangleSign (V q.1 0) (V q.1 1) (V q.1 2) * attachingDirection (R.edgeParameter q.1 q.2) = 0
  rw [hsign₁, hsign₂]
  exact triangleSigns_cancel_of_disjoint hD₁ hD₂ hw P.disjointInteriors

/-- The cancellation proved in an aligned chart is independent of the
order in which the two slots of the interior edge are presented. -/
theorem PairedDevelopment.cancelsAt {X : Surface} {R : CellRealization K M}
    {V : Fin f → Fin 3 → ℍ} {p q : Fin f × Fin 3} (P : PairedDevelopment X R V p q)
    (hV : ∀ r, determinant (V r 0) (V r 1) (V r 2) ≠ 0) {a : Fin e}
    (hslots : edgeSlots M.faceEdge a = {p, q}) : CancelsAt R (faceSign V) a := by
  have hpair := P.cancel (hV p.1) (hV q.1)
  intro s t hs ht hne
  simp only [hslots, Finset.mem_insert, Finset.mem_singleton] at hs ht
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · exact (hne rfl).elim
  · exact hpair
  · rw [add_comm]
    exact hpair
  · exact (hne rfl).elim

/-- Face lifts compatible on the dual tree can check an additional edge
by comparing just the two aligned triangles at that edge. -/
theorem PairedDevelopment.cancelsAt_treeSigns {X : Surface} {R : CellRealization K M}
    {V : Fin f → Fin 3 → ℍ} {p q : Fin f × Fin 3} (P : PairedDevelopment X R V p q)
    (hV : ∀ r, determinant (V r 0) (V r 1) (V r 2) ≠ 0) {edges : Finset (Fin e)}
    (T : DualTree M Finset.univ edges) (hT : ∀ d ∈ edges, CancelsAt R (faceSign V) d)
    {a : Fin e} (hslots : edgeSlots M.faceEdge a = {p, q}) : CancelsAt R (treeSigns R T) a :=
  cancelsAt_treeSigns_of_compatible R T (faceSign V) (faceSign_sq V) hT a (P.cancelsAt hV hslots)

end Bolza.TorusSideHandlePairedDevelopment
