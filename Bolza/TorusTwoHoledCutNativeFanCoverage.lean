/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutIndexedFanRealization
import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsSimplexSides
import Mathlib.MeasureTheory.Measure.AEDisjoint

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledCutNativeFanCoverage

open Set Topology MeasureTheory
open PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutTopologyTriangleProjection
open PaperSkeleton.BersDraft.CutMeshEqualityPantsSimplexSides (face_positive_or_side)
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutIndexedSimplexData

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {A : Collars c}
variable {D : Core A} {k : Fin D.count} {v e f b : ℕ} {M : SurfaceMesh v e f b}

/-- Pull a set in the compact piece back to the original open side
through the recorded collar compression. -/
def pullToSide (D : Core A) (k : Fin D.count) (U : Set (D.piece k)) : Set X.carrier :=
  {x | ∃ hx : x ∈ D.side k, (D.compress k ⟨x, hx⟩).val ∈ Subtype.val '' U}

private theorem pulled_disjoint {U V : Set (D.piece k)} (h : Disjoint U V) :
    Disjoint (pullToSide D k U) (pullToSide D k V) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨hx, u, hu, he⟩ ⟨hy, w, hw, hf⟩
  have huw : u = w := Subtype.ext (he.trans hf.symm)
  exact Set.disjoint_left.mp h hu (huw.symm ▸ hw)

/-- The native triangle patches are pairwise disjoint almost everywhere
because the actual open simplex cells are disjoint. -/
theorem native_face_disjoint (F : SimplexData (Y := D.piece k) M) (patch : Fin f → TrianglePatch X)
    (htrace : ∀ q, (patch q).face =ᵐ[PaperSkeleton.Model.volume X]
      pullToSide D k (F.faceMap q '' positiveWeights)) :
    Pairwise (fun q r => AEDisjoint (PaperSkeleton.Model.volume X) (patch q).face (patch r).face) := by
  intro q r hqr
  have hn : (⟨2, q⟩ : Σ d, CellIndex v e f d) ≠ ⟨2, r⟩ := by
    intro h
    exact hqr (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
  have hd : Disjoint (F.faceMap q '' positiveWeights) (F.faceMap r '' positiveWeights) :=
    F.disjointOpen (mem_univ _) (mem_univ _) hn
  exact ((pulled_disjoint hd).aedisjoint).congr (htrace q) (htrace r)

/-- Closed simplex coverage becomes almost-everywhere open triangle
coverage once the finitely many transported edge traces are null. -/
theorem native_side_cover (F : SimplexData (Y := D.piece k) M) (patch : Fin f → TrianglePatch X)
    (htrace : ∀ q, (patch q).face =ᵐ[PaperSkeleton.Model.volume X]
      pullToSide D k (F.faceMap q '' positiveWeights))
    (hnull : ∀ a, PaperSkeleton.Model.volume X (pullToSide D k (range (F.edgeMap a))) = 0) :
    D.side k =ᵐ[PaperSkeleton.Model.volume X] ⋃ q, (patch q).face := by
  have hedge : ∀ᵐ x ∂(PaperSkeleton.Model.volume X),
      ∀ a, x ∉ pullToSide D k (range (F.edgeMap a)) := by
    apply ae_all_iff.mpr
    intro a
    apply ae_iff.mpr
    simpa only [not_not, setOf_mem_eq] using hnull a
  have hfaces : ∀ᵐ x ∂(PaperSkeleton.Model.volume X),
      ∀ q, x ∈ (patch q).face ↔ x ∈ pullToSide D k (F.faceMap q '' positiveWeights) :=
    ae_all_iff.mpr htrace
  filter_upwards [hedge, hfaces] with x havoid hmem
  constructor
  · intro hx
    let z := D.compress k ⟨x, hx⟩
    have hz : (⟨z.val, interior_subset z.property⟩ : D.piece k) ∈ ⋃ q, range (F.faceMap q) := by
      rw [F.coverClosed]
      exact mem_univ _
    obtain ⟨q, t, ht⟩ := mem_iUnion.mp hz
    rcases face_positive_or_side t with hpos | ⟨i, s, rfl⟩
    · exact mem_iUnion.mpr ⟨q, (hmem q).mpr ⟨hx, F.faceMap q t, ⟨t, hpos, rfl⟩,
        congrArg Subtype.val ht⟩⟩
    · have he := (F.faceSide q i s).symm.trans ht
      exact (havoid (M.faceEdge q i) ⟨hx, F.edgeMap (M.faceEdge q i) (F.edgeParameter q i s),
        mem_range_self _, congrArg Subtype.val he⟩).elim
  · intro hx
    obtain ⟨q, hq⟩ := mem_iUnion.mp hx
    obtain ⟨hx', _⟩ := (hmem q).mp hq
    exact hx'

end Bolza.TorusTwoHoledCutNativeFanCoverage
