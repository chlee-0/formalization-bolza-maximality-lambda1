/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutOrientedSlots
public import Bolza.TorusTwoHoledCutIndexedMesh
import Bolza.TorusTwoHoledCutOrbitCount
import Bolza.TorusTwoHoledCutCycleTransport

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledCutVertexOrbits

open PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft.CutMeshBase
open TorusTwoHoledCutCappedParity TorusTwoHoledCutOrientedSlots
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutIndexedMesh
open TorusTwoHoledCutOrbitCount TorusTwoHoledCutCycleTransport
open scoped BigOperators

variable {v e f b : ℕ} {M : SurfaceMesh v e f b}

private theorem edgeReversal_twice (p : Fin e × Bool) :
    edgeReversal e (edgeReversal e p) = p := by
  rcases p with ⟨a, d⟩
  cases d <;> rfl

/-- At a consistently oriented edge, reversing the dart interchanges
its start with its end. Thus the vertex successor preserves the start. -/
theorem tail_eq_of_sameCycle (O : OrientedSlots M)
    (hrev : ∀ p, tail O (edgeReversal e p) = tail O (faceNext O p))
    {x y : Fin e × Bool} (h : (faceNext O * edgeReversal e).SameCycle x y) :
    tail O x = tail O y := by
  apply label_eq_of_sameCycle _ h
  intro p
  change tail O (faceNext O (edgeReversal e p)) = tail O p
  rw [← hrev (edgeReversal e p), edgeReversal_twice]

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {A : Collars c}
variable {D : Core A} {k : Fin D.count}

private theorem corner_occurs (T : RealizedPiece D k) (a : Fin T.v) :
    ∃ q i, T.mesh.corner q i = a := by
  by_contra h
  have hempty : (Finset.univ : Finset (Fin T.f × Fin 3)).filter
      (fun p => T.mesh.corner p.1 p.2 = a) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    exact h ⟨p.1, p.2, (Finset.mem_filter.mp hp).2⟩
  have ha := T.vertexAngle a
  rw [hempty, Finset.sum_empty] at ha
  have hpi := Real.pi_pos
  split at ha
  · exact hpi.ne' ha.symm
  · exact (mul_pos zero_lt_two hpi).ne' ha.symm

/-- The positive angle sum at each realized vertex supplies a triangle
corner there. Either orientation has an outgoing side at that corner. -/
theorem tail_surjective (T : RealizedPiece D k) (O : OrientedSlots T.mesh) :
    Function.Surjective (tail O) := by
  intro a
  obtain ⟨q, i, hi⟩ := corner_occurs T a
  by_cases hq : O.facePositive q = true
  · refine ⟨O.slot.symm (Sum.inl (q, i)), ?_⟩
    simpa [tail, hq] using hi
  · have hq' : O.facePositive q = false := by
      cases hs : O.facePositive q
      · rfl
      · exact (hq hs).elim
    refine ⟨O.slot.symm (Sum.inl (q, i - 1)), ?_⟩
    simpa [tail, hq', sub_add_cancel] using hi

/-- Once the oriented successor walks around each vertex link, its
orbits count the actual vertex labels of the mesh. -/
theorem vertex_orbit_count (T : RealizedPiece D k) (O : OrientedSlots T.mesh)
    (hrev : ∀ p, tail O (edgeReversal T.e p) = tail O (faceNext O p))
    (hlink : ∀ p q, tail O p = tail O q → (faceNext O * edgeReversal T.e).SameCycle p q) :
    orbitCount (faceNext O * edgeReversal T.e) = T.v := by
  simpa only [Fintype.card_fin] using
    orbitCount_eq_card (faceNext O * edgeReversal T.e) (tail O) (tail_surjective T O)
      (fun p q => ⟨tail_eq_of_sameCycle O hrev, hlink p q⟩)

end Bolza.TorusTwoHoledCutVertexOrbits
