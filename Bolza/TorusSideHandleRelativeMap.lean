/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.Model
public import Bolza.TorusSideHandleFaceRamps
public import Bolza.TorusSideHandleHandleLabels
import Bolza.TorusSideHandleFaceCover

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusSideHandleRelativeMap

open Set Topology PaperSkeleton.Model
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshDualTree
open TorusSideHandleCirclePasting TorusSideHandleFaceRamps
open TorusSideHandleSignedSlots TorusSideHandleHandleLabels TorusSideHandlePrimalLabels
open TorusSideHandleMeshCounts

/-- The realized single-cuff core consumed by the winding construction.
Its boundary label images cover the frontier of the compact core. -/
structure SingleCuffCore (X : Surface) (U : Set X.carrier) where
  core : Set X.carrier
  compact_core : IsCompact core
  in_side : core ⊆ U
  cells : CWComplex (univ : Set ↥core)
  v : ℕ
  e : ℕ
  f : ℕ
  mesh : SurfaceMesh v e f 1
  realized : CellRealization cells mesh
  euler : (v : ℤ) - e + f = -1
  dimension : ∀ d, IsEmpty (cells.cell (d + 3))
  corner_incidence : ∀ a : Fin v, ∃ p : Fin f × Fin 3, mesh.corner p.1 p.2 = a
  frontier_cover : ∀ z ∈ frontier core, ∃ a ∈ mesh.boundaryEdges, ∃ t : EdgeDomain,
    (realized.edgeMap a t).val = z

theorem SingleCuffCore.face_cover {X : Surface} {U : Set X.carrier} (S : SingleCuffCore X U) :
    ∀ z : S.core, ∃ q t, S.realized.faceMap q t = z :=
  TorusSideHandleFaceCover.face_cover_of_dimension_and_corners S.realized S.dimension S.corner_incidence

/-- A circle map on a closed core extends by zero if it vanishes on the
frontier where the two closed domains meet. -/
theorem exists_extend_circle_zero {Y : Type*} [TopologicalSpace Y] {C : Set Y} (hC : IsClosed C)
    (F : C(↥C, UnitAddCircle)) (hfrontier : ∀ x : C, x.val ∈ frontier C → F x = 0) :
    ∃ G : C(Y, UnitAddCircle), (∀ x : C, G x.val = F x) ∧ ∀ x ∉ C, G x = 0 := by
  classical
  let g (x : Y) : UnitAddCircle := if hx : x ∈ C then F ⟨x, hx⟩ else 0
  have hcore (x : C) : g x.val = F x := by
    dsimp only [g]
    rw [dif_pos x.property]
  have hout (x : Y) (hx : x ∉ C) : g x = 0 := by
    dsimp only [g]
    rw [dif_neg hx]
  have hgOn : ContinuousOn g C := by
    apply continuousOn_iff_continuous_restrict.mpr
    apply F.continuous.congr
    intro x
    change F x = g x.val
    exact (hcore x).symm
  have hzero : EqOn g (fun _ => 0) (interior C)ᶜ := by
    intro x hx
    by_cases hxC : x ∈ C
    · exact (hcore ⟨x, hxC⟩).trans (hfrontier ⟨x, hxC⟩ ⟨subset_closure hxC, hx⟩)
    · exact hout x hxC
  have ho : ContinuousOn g (interior C)ᶜ := continuousOn_const.congr hzero
  have hc := hgOn.union_of_isClosed ho hC isOpen_interior.isClosed_compl
  have hcover : C ∪ (interior C)ᶜ = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hx : x ∈ interior C
    · exact Or.inl (interior_subset hx)
    · exact Or.inr hx
  rw [hcover, continuousOn_univ] at hc
  exact ⟨⟨g, hc⟩, hcore, hout⟩

/-- An oriented realized side mesh gives a relative circle map with a unit
ramp on a handle label. Its primal labels and all points outside the side
have circle value zero. -/
theorem exists_relative_circle_map {X : Surface} {U : Set X.carrier} (S : SingleCuffCore X U)
    (O : SlotOrientation S.mesh) (direction : Fin S.f → ℤ) (hnz : ∀ q, direction q ≠ 0)
    (hdir : ∀ q i, O.sign (q, i) = direction q * attachingDirection (S.realized.edgeParameter q i)) :
    ∃ (dualEdges treeEdges : Finset (Fin S.e)) (a : Fin S.e) (G : C(X.carrier, UnitAddCircle)),
      DualTree S.mesh Finset.univ dualEdges ∧
      RootedLabels S.mesh.ends ((S.mesh.cycle 0).vertex 0) Finset.univ treeEdges ∧
      a ∈ retained S.mesh dualEdges \ treeEdges ∧
      (∀ x ∉ U, G x = 0) ∧ (∀ i, G (S.realized.vertexPoint i).val = 0) ∧
      (∀ d ∈ treeEdges, ∀ s : EdgeDomain, G (S.realized.edgeMap d s).val = 0) ∧
      ∀ s : EdgeDomain, G (S.realized.edgeMap a s).val = edgeRamp 1 s := by
  obtain ⟨dualEdges, treeEdges, a, w, hdual, htree, ha, _, hunit, hwTree, hwBoundary, hwclosed⟩ :=
    exists_handle_label_weight S.mesh O S.euler
  obtain ⟨F, hverts, hedges⟩ := exists_circle_map_of_closed_weights S.realized O direction hnz hdir
    w hwclosed S.face_cover
  have hfrontier (x : S.core) (hx : x.val ∈ frontier S.core) : F x = 0 := by
    obtain ⟨d, hd, s, he⟩ := S.frontier_cover x.val hx
    have he' : S.realized.edgeMap d s = x := Subtype.ext he
    rw [← he', hedges, hwBoundary d hd]
    simp [edgeRamp]
  obtain ⟨G, hGcore, hGout⟩ := exists_extend_circle_zero S.compact_core.isClosed F hfrontier
  refine ⟨dualEdges, treeEdges, a, G, hdual, htree, ha, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact hGout x (fun hxC => hx (S.in_side hxC))
  · intro i
    exact (hGcore (S.realized.vertexPoint i)).trans (hverts i)
  · intro d hd s
    rw [hGcore, hedges, hwTree d hd]
    simp [edgeRamp]
  · intro s
    rw [hGcore, hedges, hunit]

end Bolza.TorusSideHandleRelativeMap
