/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsClosedRelation
import Mathlib.Topology.Separation.Regular

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsHausdorffSewing

open Set Function Topology
open CutMeshBase CutMeshCellRealization CutMeshEqualityPantsDisk
open CutMeshEqualityPantsSewnFibres CutMeshEqualityPantsClosedRelation

variable {A B : Type} [TopologicalSpace A] [CompactSpace A] [T2Space A] [TopologicalSpace B]

private theorem closedMap_of_kernel {q : A → B} (hq : IsQuotientMap q)
    (hker : IsClosed {z : A × A | q z.1 = q z.2}) : IsClosedMap q := by
  intro S hS
  apply hq.isCoinducing.isClosed_preimage.mp
  have he : q ⁻¹' (q '' S) = Prod.snd '' ({z : A × A | q z.1 = q z.2} ∩ Prod.fst ⁻¹' S) := by
    ext x
    constructor
    · rintro ⟨y, hy, he⟩
      exact ⟨(y, x), ⟨he, hy⟩, rfl⟩
    · rintro ⟨⟨y, z⟩, ⟨hyz, hy⟩, rfl⟩
      exact ⟨y, hy, hyz⟩
  rw [he]
  exact ((hker.inter (hS.preimage continuous_fst)).isCompact.image continuous_snd).isClosed

private theorem fibre_closed {q : A → B} (hq : IsQuotientMap q)
    (hker : IsClosed {z : A × A | q z.1 = q z.2}) (b : B) :
    IsClosed (q ⁻¹' {b}) := by
  obtain ⟨a, rfl⟩ := hq.surjective b
  exact hker.preimage (continuous_id.prodMk (continuous_const (y := a)))

private theorem quotient_t2_of_closed_kernel {q : A → B} (hq : IsQuotientMap q)
    (hker : IsClosed {z : A × A | q z.1 = q z.2}) : T2Space B := by
  refine ⟨?_⟩
  intro x y hxy
  have hdis : Disjoint (q ⁻¹' {x}) (q ⁻¹' {y}) := by
    apply disjoint_left.mpr
    intro a hx hy
    exact hxy ((mem_singleton_iff.mp hx).symm.trans (mem_singleton_iff.mp hy))
  obtain ⟨U, V, hU, hV, hx, hy, hd⟩ :=
    normal_separation (fibre_closed hq hker x) (fibre_closed hq hker y) hdis
  have hc := closedMap_of_kernel hq hker
  refine ⟨(q '' Uᶜ)ᶜ, (q '' Vᶜ)ᶜ, (hc _ hU.isClosed_compl).isOpen_compl,
    (hc _ hV.isClosed_compl).isOpen_compl, ?_, ?_, ?_⟩
  · rintro ⟨a, ha, hax⟩
    exact ha (hx (mem_singleton_iff.mpr hax))
  · rintro ⟨a, ha, hay⟩
    exact ha (hy (mem_singleton_iff.mpr hay))
  · apply disjoint_left.mpr
    intro b hb hb'
    obtain ⟨a, rfl⟩ := hq.surjective b
    exact (disjoint_left.mp hd) (by by_contra ha; exact hb ⟨a, ha, rfl⟩)
      (by by_contra ha; exact hb' ⟨a, ha, rfl⟩)

/-- The compact quotient of the closed triangles by all their interior
side identifications is Hausdorff. -/
theorem fully_sewn_t2 {Y : Type} [TopologicalSpace Y] {v e f b : ℕ}
    {K : CWComplex (univ : Set Y)} {M : SurfaceMesh v e f b} (R : CellRealization K M) :
    T2Space (TreeCut R (interiorLabels M)) := by
  letI facePointsHausdorff : T2Space (FacePoints f) := facePoints_t2 f
  exact quotient_t2_of_closed_kernel (q := sewnClass R)
    isQuotientMap_quot_mk (sewn_kernel_closed R)

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsHausdorffSewing
