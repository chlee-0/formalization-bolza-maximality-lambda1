/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutDirectedEndpoints
public import Bolza.TorusTwoHoledCutOrientedSlots

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledCutDartEndpoints

open Topology
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization
open TorusTwoHoledCutOrientedSlots TorusTwoHoledCutDirectedEndpoints

variable {Y : Type} [TopologicalSpace Y] {v e f b : ℕ}
variable {K : CWComplex (Set.univ : Set Y)} {M : SurfaceMesh v e f b}

/-- A face dart starts at the endpoint selected by its orientation and
the actual attaching homeomorphism. -/
theorem face_dart_tail (R : CellRealization K M) (O : OrientedSlots M) (sense : Fin f → ℤ)
    (hface : ∀ q, O.facePositive q = if sense q = 1 then true else false)
    {p : Fin e × Bool} {q : Fin f} {i : Fin 3} (hp : O.slot p = Sum.inl (q, i)) :
    tail O p = R.edgeCorner (M.faceEdge q i) (startEndpoint (sense q) (R.edgeParameter q i)) := by
  by_cases hs : sense q = 1
  · simpa [tail, hp, hface, hs, startEndpoint, sideCorner] using corner_eq_edgeCorner R q i 0
  · simpa [tail, hp, hface, hs, startEndpoint, sideCorner] using corner_eq_edgeCorner R q i 1

/-- The next dart of the same face starts at the end of the original
dart, in both choices of face orientation. -/
theorem face_dart_head (R : CellRealization K M) (O : OrientedSlots M) (sense : Fin f → ℤ)
    (hface : ∀ q, O.facePositive q = if sense q = 1 then true else false)
    {p : Fin e × Bool} {q : Fin f} {i : Fin 3} (hp : O.slot p = Sum.inl (q, i)) :
    tail O (faceNext O p) = R.edgeCorner (M.faceEdge q i)
      (endEndpoint (sense q) (R.edgeParameter q i)) := by
  have hn := next_slot O p
  rw [hp] at hn
  by_cases hs : sense q = 1
  · have he : O.slot (faceNext O p) = Sum.inl (q, i + 1) := by simpa [hface, hs] using hn
    simpa [tail, he, hface, hs, endEndpoint, sideCorner] using corner_eq_edgeCorner R q i 1
  · have he : O.slot (faceNext O p) = Sum.inl (q, i - 1) := by simpa [hface, hs] using hn
    simpa [tail, he, hface, hs, endEndpoint, sideCorner, sub_add_cancel] using
      corner_eq_edgeCorner R q i 0

end Bolza.TorusTwoHoledCutDartEndpoints
