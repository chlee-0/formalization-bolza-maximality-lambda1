/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutMeshForest
import Bolza.TorusTwoHoledCutFourHoled
import Bolza.TorusTwoHoledCutMeshDefect
import Lean.Elab.Tactic.Omega

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaSingleDoublePiece

open Set PaperSkeleton.Model PaperSkeleton.Geodesics
open CutMeshBase CutMeshDualTree CutMeshEqualityPantsForest
open CutTopologyCoreEuler (eulerCount)
open TorusTwoHoledCutPieces TorusTwoHoledCutMeshCore TorusTwoHoledCutMeshEuler
open TorusTwoHoledCutFourHoled

variable {S : GenusTwo} {c₀ α : SimpleGeodesic S.val}

private theorem side_subset (D : Pieces c₀ α) (k : Fin D.count) :
    D.side k ⊆ (range c₀.path ∪ range α.path)ᶜ := by
  intro x hx
  rw [← D.cover]
  exact mem_iUnion.mpr ⟨k, hx⟩

/-- The connected complement is the sole open component of any
realization of this double cut. -/
theorem count_one_of_connected (D : Pieces c₀ α)
    (hc : IsPreconnected (range c₀.path ∪ range α.path)ᶜ) : D.count = 1 := by
  classical
  let k := D.incident (0, false)
  let V := ⋃ j : {j : Fin D.count // j ≠ k}, D.side j.val
  have hV : IsOpen V := isOpen_iUnion fun j => D.sideOpen j.val
  have hdis : Disjoint (D.side k) V := by
    apply disjoint_left.mpr
    intro x hx hxV
    obtain ⟨j, hj⟩ := mem_iUnion.mp hxV
    exact disjoint_left.mp (D.sideDisjoint (Ne.symm j.property)) hx hj
  have hs : (range c₀.path ∪ range α.path)ᶜ ⊆ D.side k ∪ V := by
    intro x hx
    rw [← D.cover] at hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    by_cases he : j = k
    · subst j
      exact Or.inl hj
    · exact Or.inr (mem_iUnion.mpr ⟨⟨j, he⟩, hj⟩)
  have hfull : (range c₀.path ∪ range α.path)ᶜ ⊆ D.side k := by
    rcases hc.subset_or_subset (D.sideOpen k) hV hdis hs with h | h
    · exact h
    · obtain ⟨x, hx⟩ := (D.sideConnected k).nonempty
      exact (disjoint_left.mp hdis hx (h (side_subset D k hx))).elim
  have hall (j : Fin D.count) : j = k := by
    by_contra hn
    obtain ⟨x, hx⟩ := (D.sideConnected j).nonempty
    exact disjoint_left.mp (D.sideDisjoint hn) hx (hfull (side_subset D j hx))
  have hk := k.isLt
  by_contra h
  have hn : 1 < D.count := by omega
  have he : (⟨0, by omega⟩ : Fin D.count) = ⟨1, hn⟩ :=
    (hall ⟨0, by omega⟩).trans (hall ⟨1, hn⟩).symm
  exact Nat.zero_ne_one (congrArg Fin.val he)

/-- A one-piece realization has the whole compact collar truncation
as its compact piece. -/
theorem piece_eq_core (D : Pieces c₀ α) (hcount : D.count = 1) (k : Fin D.count) :
    D.piece k = core D.collars := by
  rw [← D.compactCover]
  ext x
  constructor
  · intro hx
    exact mem_iUnion.mpr ⟨k, hx⟩
  · intro hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    have he : j = k := Fin.ext (by have hjlt := j.isLt; have hklt := k.isLt; omega)
    rwa [← he]

/-- Apply the dual-tree forest argument using the connected double
cut directly. No individual cuff-complement hypothesis is needed. -/
theorem four_bank_forest_of_connected (D : Pieces c₀ α) (T : ∀ k, PieceMesh D k)
    (hEven : ∀ k, Even (eulerCount (T k).cw + (boundaryCount D.incident k : ℤ)))
    (hc : IsPreconnected (range c₀.path ∪ range α.path)ᶜ) (k : Fin D.count) :
    boundaryCount D.incident k = 4 ∧
      ∃ removed : Finset (Fin (T k).e),
        DualTree (T k).mesh Finset.univ removed ∧
        (primal (T k).mesh.ends (forestEdges (T k).mesh removed)).IsAcyclic := by
  let E := eulerPieces D T hEven
  have he : E.count = 1 := count_one_of_connected D hc
  obtain ⟨hg, hb⟩ := genus_zero_four_banks E he k
  have hf := E.eulerFormula k
  rw [hg, hb] at hf
  have hχ : eulerCount (T k).cw = -2 := by
    change eulerCount (T k).cw = _ at hf
    omega
  have hb' : boundaryCount D.incident k = 4 := hb
  rw [TorusTwoHoledCutMeshDefect.euler_eq_mesh_counts (T k)] at hχ
  have hcounts : ((T k).v : ℤ) - ((T k).e : ℤ) + ((T k).f : ℤ) +
      (boundaryCount D.incident k : ℤ) = 2 := by omega
  obtain ⟨removed, R⟩ := exists_dualTree (T k).mesh
  exact ⟨hb', removed, R, forest_acyclic R hcounts⟩

end Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaSingleDoublePiece
