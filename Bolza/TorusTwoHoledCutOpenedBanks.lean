/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshBoundary
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Lean.Elab.Tactic.Omega

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledCutOpenedBanks

open Set SimpleGraph
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshPrimal
open PaperSkeleton.BersDraft.CutMeshBoundary

variable {v e f : ℕ}

/-- An opened bank edge is a step between consecutive vertices of that bank. -/
theorem exists_opened_bank_slot (M : SurfaceMesh v e f 2) {a : Fin e}
    (ha : a ∈ M.boundaryEdges \ closingEdges M) :
    ∃ (i : Fin 2) (j : Fin (M.cycle i).length), (M.cycle i).edge j.castSucc = a := by
  obtain ⟨hb, hn⟩ := Finset.mem_sdiff.mp ha
  obtain ⟨i, j, hj⟩ := (M.boundaryCover a).mp hb
  have hlast : j ≠ Fin.last (M.cycle i).length := by
    rintro rfl
    unfold closingEdges at hn
    exact hn (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hj⟩)
  obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.mpr hlast
  exact ⟨i, k, hj⟩

theorem opened_bank_no_loop (M : SurfaceMesh v e f 2) {a : Fin e}
    (ha : a ∈ M.boundaryEdges \ closingEdges M) (x : Fin v) : M.ends a ≠ s(x, x) := by
  obtain ⟨i, j, rfl⟩ := exists_opened_bank_slot M ha
  intro h
  rw [(M.cycle i).along j] at h
  obtain ⟨h₀, h₁⟩ := (Sym2.eq_iff.mp h).elim id id
  have hval := congrArg Fin.val ((M.cycle i).vertex_injective (h₀.trans h₁.symm))
  change j.val = j.val + 1 at hval
  omega

theorem opened_bank_labels_injective (M : SurfaceMesh v e f 2) :
    InjOn M.ends (↑(M.boundaryEdges \ closingEdges M) : Set (Fin e)) := by
  intro a ha d hd he
  obtain ⟨i, j, rfl⟩ := exists_opened_bank_slot M ha
  obtain ⟨k, l, rfl⟩ := exists_opened_bank_slot M hd
  rw [(M.cycle i).along j, (M.cycle k).along l] at he
  have hik : i = k := by
    by_contra hne
    rcases Sym2.eq_iff.mp he with ⟨h, _⟩ | ⟨h, _⟩
    · exact Set.disjoint_left.mp (M.cycleVertices hne) (mem_range_self j.castSucc)
        ⟨l.castSucc, h.symm⟩
    · exact Set.disjoint_left.mp (M.cycleVertices hne) (mem_range_self j.castSucc)
        ⟨l.succ, h.symm⟩
  subst k
  rcases Sym2.eq_iff.mp he with ⟨h, _⟩ | ⟨h₀, h₁⟩
  · exact congrArg (M.cycle i).edge ((M.cycle i).vertex_injective h)
  · have h₀' := congrArg Fin.val ((M.cycle i).vertex_injective h₀)
    have h₁' := congrArg Fin.val ((M.cycle i).vertex_injective h₁)
    change j.val = l.val + 1 at h₀'
    change j.val + 1 = l.val at h₁'
    omega

private abbrev bankSize (M : SurfaceMesh v e f 2) (i : Fin 2) :=
  (M.cycle i).length + 1

private def vertexCode (M : SurfaceMesh v e f 2) (x : Fin v) : ℕ := by
  classical
  exact if h₀ : x ∈ range (M.cycle 0).vertex then (Classical.choose h₀).val
    else if h₁ : x ∈ range (M.cycle 1).vertex then bankSize M 0 + (Classical.choose h₁).val
    else bankSize M 0 + bankSize M 1 + x.val

private theorem vertexCode_zero (M : SurfaceMesh v e f 2) (j : Fin (bankSize M 0)) :
    vertexCode M ((M.cycle 0).vertex j) = j.val := by
  let h : (M.cycle 0).vertex j ∈ range (M.cycle 0).vertex := mem_range_self j
  rw [vertexCode, dif_pos h, (M.cycle 0).vertex_injective (Classical.choose_spec h)]

private theorem vertexCode_one (M : SurfaceMesh v e f 2) (j : Fin (bankSize M 1)) :
    vertexCode M ((M.cycle 1).vertex j) = bankSize M 0 + j.val := by
  let h : (M.cycle 1).vertex j ∈ range (M.cycle 1).vertex := mem_range_self j
  have hn : (M.cycle 1).vertex j ∉ range (M.cycle 0).vertex :=
    fun h₀ => Set.disjoint_left.mp (M.cycleVertices (by decide +kernel : (0 : Fin 2) ≠ 1)) h₀ h
  rw [vertexCode, dif_neg hn, dif_pos h, (M.cycle 1).vertex_injective (Classical.choose_spec h)]

private theorem vertexCode_bounds (M : SurfaceMesh v e f 2) (x : Fin v) :
    vertexCode M x < bankSize M 0 + bankSize M 1 + v := by
  unfold vertexCode
  split
  · rename_i h
    have hslot := (Classical.choose h).isLt
    simp only [bankSize]
    omega
  · split
    · rename_i h
      have hslot := (Classical.choose h).isLt
      simp only [bankSize]
      omega
    · exact Nat.add_lt_add_left x.isLt _

private theorem vertexCode_injective (M : SurfaceMesh v e f 2) :
    Function.Injective (vertexCode M) := by
  intro x y hxy
  classical
  by_cases hx₀ : x ∈ range (M.cycle 0).vertex
  · by_cases hy₀ : y ∈ range (M.cycle 0).vertex
    · simp only [vertexCode, dif_pos hx₀, dif_pos hy₀] at hxy
      have h : Classical.choose hx₀ = Classical.choose hy₀ := Fin.ext hxy
      exact (Classical.choose_spec hx₀).symm.trans
        ((congrArg (M.cycle 0).vertex h).trans (Classical.choose_spec hy₀))
    · have hb := (Classical.choose hx₀).isLt
      simp only [vertexCode, dif_pos hx₀, dif_neg hy₀] at hxy
      split at hxy <;> simp only [bankSize] at hxy <;> omega
  · by_cases hy₀ : y ∈ range (M.cycle 0).vertex
    · have hb := (Classical.choose hy₀).isLt
      simp only [vertexCode, dif_neg hx₀, dif_pos hy₀] at hxy
      split at hxy <;> simp only [bankSize] at hxy <;> omega
    · by_cases hx₁ : x ∈ range (M.cycle 1).vertex
      · by_cases hy₁ : y ∈ range (M.cycle 1).vertex
        · simp only [vertexCode, dif_neg hx₀, dif_neg hy₀, dif_pos hx₁, dif_pos hy₁] at hxy
          have h : Classical.choose hx₁ = Classical.choose hy₁ := Fin.ext (Nat.add_left_cancel hxy)
          exact (Classical.choose_spec hx₁).symm.trans
            ((congrArg (M.cycle 1).vertex h).trans (Classical.choose_spec hy₁))
        · simp only [vertexCode, dif_neg hx₀, dif_neg hy₀, dif_pos hx₁, dif_neg hy₁] at hxy
          have hb := (Classical.choose hx₁).isLt
          simp only [bankSize] at hxy
          omega
      · by_cases hy₁ : y ∈ range (M.cycle 1).vertex
        · simp only [vertexCode, dif_neg hx₀, dif_neg hy₀, dif_neg hx₁, dif_pos hy₁] at hxy
          have hb := (Classical.choose hy₁).isLt
          simp only [bankSize] at hxy
          omega
        · simp only [vertexCode, dif_neg hx₀, dif_neg hy₀, dif_neg hx₁, dif_neg hy₁] at hxy
          exact Fin.ext (Nat.add_left_cancel hxy)

/-- Removing the closing edge of each bank leaves two disjoint paths. -/
theorem opened_banks_acyclic (M : SurfaceMesh v e f 2) :
    (primal M.ends (M.boundaryEdges \ closingEdges M)).IsAcyclic := by
  let N := bankSize M 0 + bankSize M 1 + v
  let E (x : Fin v) : Fin N := ⟨vertexCode M x, vertexCode_bounds M x⟩
  let g : primal M.ends (M.boundaryEdges \ closingEdges M) →g pathGraph N :=
    ⟨E, by
      intro x y h
      obtain ⟨⟨a, ha, he⟩, _⟩ := primal_adj.mp h
      obtain ⟨i, j, hj⟩ := exists_opened_bank_slot M ha
      have hp := ((M.cycle i).along j).symm.trans ((congrArg M.ends hj).trans he)
      have hstep : (pathGraph N).Adj (E ((M.cycle i).vertex j.castSucc))
          (E ((M.cycle i).vertex j.succ)) := by
        apply pathGraph_adj.mpr
        left
        change vertexCode M ((M.cycle i).vertex j.castSucc) + 1 =
          vertexCode M ((M.cycle i).vertex j.succ)
        have hi : i = 0 ∨ i = 1 := by omega
        rcases hi with rfl | rfl
        · simp only [vertexCode_zero] <;> rfl
        · simp only [vertexCode_one, Nat.add_assoc] <;> rfl
      rcases Sym2.eq_iff.mp hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hstep
      · exact hstep.symm⟩
  exact IsAcyclic.comap g (fun _ _ h => vertexCode_injective M (congrArg Fin.val h))
    (isAcyclic_pathGraph N)

end Bolza.TorusTwoHoledCutOpenedBanks
