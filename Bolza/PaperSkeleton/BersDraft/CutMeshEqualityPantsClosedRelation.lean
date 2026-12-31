/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsSewnFibres
import all Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsSewnFibres
import Mathlib.Topology.Compactness.Compact

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsClosedRelation

open Set Topology Convexity
open CutMeshBase CutMeshCellRealization CutMeshEqualityPantsDisk
open CutMeshEqualityPantsCellStrata CutMeshEqualityPantsSewnFibres

variable {Y : Type} [TopologicalSpace Y] {v e f b : ℕ}
variable {K : CWComplex (univ : Set Y)} {M : SurfaceMesh v e f b}

local instance faceDomainT2 : T2Space FaceDomain :=
  (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin 3)).t2Space

theorem facePoints_t2 (f : ℕ) : T2Space (FacePoints f) :=
  inferInstance

def sewnClass (R : CellRealization K M) (p : FacePoints f) :
    TreeCut R (interiorLabels M) :=
  Quot.mk (sideIdentification R (interiorLabels M)) p

def corners (f : ℕ) : Set (FacePoints f) :=
  range (fun p : Fin f × Fin 3 => ⟨p.1, StdSimplex.single p.2⟩)

theorem corners_finite (f : ℕ) : (corners f).Finite :=
  finite_range _

private theorem class_eq_implies_point_eq (R : CellRealization K M) {x y : FacePoints f}
    (h : sewnClass R x = sewnClass R y) : facePoint R x = facePoint R y :=
  congrArg (cutPoint R (interiorLabels M)) h

private theorem sides_eq_or_pair (R : CellRealization K M) {p q : Fin f × Fin 3}
    {s t : EdgeDomain} (hs : s ∈ positiveWeights) (ht : t ∈ positiveWeights)
    (he : M.faceEdge p.1 p.2 = M.faceEdge q.1 q.2)
    (h : facePoint R (slotPoint R p s) = facePoint R (slotPoint R q t)) :
    slotPoint R p s = slotPoint R q t ∨
      sideIdentification R (interiorLabels M) (slotPoint R p s) (slotPoint R q t) := by
  rw [facePoint_slotPoint, facePoint_slotPoint, ← he] at h
  obtain rfl := R.edgeInjOn _ hs ht h
  by_cases hb : M.faceEdge p.1 p.2 ∈ M.boundaryEdges
  · left
    rw [same_boundary_slot he hb]
  · right
    exact ⟨p, q, s, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hb⟩, he, rfl, rfl⟩

/-- Away from corners, representatives with the same realized point use
a single side pair or the same point of one face. -/
theorem facePoint_eq_cases (R : CellRealization K M) {x y : FacePoints f}
    (hxy : facePoint R x = facePoint R y) :
    x = y ∨ sideIdentification R (interiorLabels M) x y ∨ (x ∈ corners f ∧ y ∈ corners f) := by
  obtain ⟨l, hx⟩ := exists_cellStratum R x
  obtain ⟨m, hy⟩ := exists_cellStratum R y
  have he := stratum_label_eq R hx hy hxy
  cases hx <;> cases hy <;> try solve
    | have hdim := congrArg (fun l : CellLabel K => l.1) he
      simp at hdim
  next q i r j =>
    exact Or.inr (Or.inr ⟨⟨(q, i), rfl⟩, ⟨(r, j), rfl⟩⟩)
  next p s hs q t ht =>
    rcases sides_eq_or_pair R hs ht
      (R.edgeCell.injective (eq_of_heq (Sigma.mk.inj_iff.mp he).2)) hxy with hp | hp
    · exact Or.inl hp
    · exact Or.inr (Or.inl hp)
  next q s hs r t ht =>
    have hqr := R.faceCell.injective (eq_of_heq (Sigma.mk.inj_iff.mp he).2)
    subst r
    obtain rfl := R.faceInjOn q hs ht hxy
    exact Or.inl rfl

private theorem slotPoint_continuous (R : CellRealization K M) (p : Fin f × Fin 3) :
    Continuous (slotPoint R p) :=
  continuous_sigmaMk.comp ((StdSimplex.continuous_map (R := ℝ) (sideCorner p.2)).comp
    (R.edgeParameter p.1 p.2).symm.continuous)

private theorem sideRelation_compact (R : CellRealization K M) :
    IsCompact {z : FacePoints f × FacePoints f | sideIdentification R (interiorLabels M) z.1 z.2} := by
  let good := {p : (Fin f × Fin 3) × (Fin f × Fin 3) //
    M.faceEdge p.1.1 p.1.2 ∈ interiorLabels M ∧
      M.faceEdge p.1.1 p.1.2 = M.faceEdge p.2.1 p.2.2}
  let P (p : good) (t : EdgeDomain) := (slotPoint R p.val.1 t, slotPoint R p.val.2 t)
  have he : {z : FacePoints f × FacePoints f | sideIdentification R (interiorLabels M) z.1 z.2} =
      ⋃ p : good, range (P p) := by
    ext z
    constructor
    · rintro ⟨p, q, t, hp, hq, h₁, h₂⟩
      exact mem_iUnion.mpr ⟨⟨(p, q), hp, hq⟩, t, Prod.ext h₁.symm h₂.symm⟩
    · intro hz
      obtain ⟨p, t, rfl⟩ := mem_iUnion.mp hz
      exact ⟨p.val.1, p.val.2, t, p.property.1, p.property.2, rfl, rfl⟩
  rw [he]
  exact isCompact_iUnion (fun p =>
    isCompact_range ((slotPoint_continuous R p.val.1).prodMk (slotPoint_continuous R p.val.2)))

/-- The sewn equivalence relation is closed. The only extra pairs beyond
the diagonal and individual seam pairs lie in a finite corner set. -/
theorem sewn_kernel_closed (R : CellRealization K M) :
    IsClosed {z : FacePoints f × FacePoints f | sewnClass R z.1 = sewnClass R z.2} := by
  let V : Set (FacePoints f × FacePoints f) :=
    {z | sewnClass R z.1 = sewnClass R z.2 ∧ (z.1 ∈ corners f ∧ z.2 ∈ corners f)}
  let C (p : (Fin f × Fin 3) × (Fin f × Fin 3)) : FacePoints f × FacePoints f :=
    (⟨p.1.1, StdSimplex.single p.1.2⟩, ⟨p.2.1, StdSimplex.single p.2.2⟩)
  have hV : V.Finite := (finite_range C).subset (by
    intro z hz
    obtain ⟨p, hp⟩ := hz.2.1
    obtain ⟨q, hq⟩ := hz.2.2
    exact ⟨(p, q), Prod.ext hp hq⟩)
  have he : {z : FacePoints f × FacePoints f | sewnClass R z.1 = sewnClass R z.2} =
      ({z : FacePoints f × FacePoints f | z.1 = z.2} ∪
       {z | sideIdentification R (interiorLabels M) z.1 z.2}) ∪ V := by
    ext z
    constructor
    · intro hz
      rcases facePoint_eq_cases R (class_eq_implies_point_eq R hz) with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr ⟨hz, h⟩
    · rintro ((h | h) | h)
      · exact congrArg (sewnClass R) h
      · exact Quot.sound h
      · exact h.1
  rw [he]
  exact ((isClosed_eq continuous_fst continuous_snd).union (sideRelation_compact R).isClosed).union
    hV.isClosed

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsClosedRelation
