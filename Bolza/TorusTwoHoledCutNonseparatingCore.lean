/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusSideHandleIndexedPartition
public import Bolza.TorusSideHandleIndexedDefect
public import Bolza.TorusTwoHoledCutIndexedBands
import Bolza.PaperSkeleton.BersDraft.NullTrace
import Bolza.PaperSkeleton.BersDraft.CutTopologySideArea
import Bolza.PaperSkeleton.GenusArea
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledCutNonseparatingCore

open Set Topology MeasureTheory PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft.CutTopologySideArea (native_volume_ne_top)
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutIndexedMesh TorusTwoHoledCutIndexedBands
open TorusSideHandleIndexedPartition TorusSideHandleIndexedDefect
open scoped BigOperators

variable {S : GenusTwo} {ξ : SimpleGeodesic S.val}
variable {A : Collars (fun _ : Fin 1 => ξ)} (D : Core A)

private theorem unique_side (h : IsPreconnected (range ξ.path)ᶜ) (k : Fin D.count) :
    ∀ j, j = k := by
  obtain ⟨x, hx⟩ := (D.sideConnected k).nonempty
  let V := ⋃ i : {i : Fin D.count // i ≠ k}, D.side i.val
  have hsub : D.side k ⊆ (range ξ.path)ᶜ := side_cover D ▸ subset_iUnion D.side k
  have hopen : IsOpen V := isOpen_iUnion (fun i => D.sideOpen i.val)
  have hdis : Disjoint (D.side k) V := by
    apply Set.disjoint_left.mpr
    intro y hy hv
    obtain ⟨i, hi⟩ := mem_iUnion.mp hv
    exact Set.disjoint_left.mp (D.sideDisjoint i.property) hi hy
  have hcov : (range ξ.path)ᶜ ⊆ D.side k ∪ V := by
    intro y hy
    rw [← side_cover D] at hy
    obtain ⟨i, hi⟩ := mem_iUnion.mp hy
    by_cases he : i = k
    · exact Or.inl (he ▸ hi)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨i, he⟩, hi⟩)
  have hk := h.subset_left_of_subset_union (D.sideOpen k) hopen hdis hcov ⟨x, hsub hx, hx⟩
  intro j
  by_contra hn
  obtain ⟨y, hy⟩ := (D.sideConnected j).nonempty
  have hc : y ∈ (range ξ.path)ᶜ := (side_cover D) ▸ mem_iUnion.mpr ⟨j, hy⟩
  exact Set.disjoint_left.mp (D.sideDisjoint hn) hy (hk hc)

theorem nonseparating_piece_data (h : IsPreconnected (range ξ.path)ᶜ) {k : Fin D.count}
    (T : RealizedPiece D k) :
    boundaryCount D.incident k = 2 ∧ (T.v : ℤ) - T.e + T.f = -2 ∧
      D.piece k ⊆ (range ξ.path)ᶜ := by
  letI : Subsingleton (Fin D.count) :=
    ⟨fun i j => (unique_side D h k i).trans (unique_side D h k j).symm⟩
  have hb : boundaryCount D.incident k = 2 := by
    have he : (∑ j, boundaryCount D.incident j) = boundaryCount D.incident k := by
      apply Finset.sum_eq_single k
      · intro j _ hne
        exact (hne (Subsingleton.elim j k)).elim
      · intro hk
        exact (hk (Finset.mem_univ k)).elim
    simpa only [he, Nat.one_mul] using (boundaryCount_sum D.incident)
  have hside : D.side k = (range ξ.path)ᶜ := by
    rw [← side_cover D]
    refine Set.Subset.antisymm (subset_iUnion D.side k) (iUnion_subset fun i x hx => ?_)
    exact (Subsingleton.elim i k) ▸ hx
  have hsub : D.piece k ⊆ (range ξ.path)ᶜ := by
    have hc : D.piece k ⊆ truncatedCore A := D.compactCover ▸ subset_iUnion D.piece k
    have hclear : clearAt A 0 = (range ξ.path)ᶜ := by
      rw [clearAt_zero, ← D.cover, side_cover D]
    rw [← hclear]
    exact hc.trans (core_subset_clearAt_zero A)
  let μ := PaperSkeleton.Model.volume S.val
  have hmeasure : μ (range ξ.path) = 0 := PaperSkeleton.BersDraft.NullTrace.simpleGeodesic_trace_null ξ
  have htrace : MeasurableSet (range ξ.path) := (isCompact_range ξ.path.continuous).isClosed.measurableSet
  have harea : μ.real (D.side k) = 4 * Real.pi := by
    change (μ (D.side k)).toReal = _
    rw [hside, measure_compl (μ := μ) htrace (native_volume_ne_top S.val _), hmeasure, tsub_zero]
    change area S.val = _
    rw [PaperSkeleton.GenusArea.area_of_genus S.val 2 S.property]
    norm_num
  have he := area_eq_neg_two_pi_mul_mesh_euler T
  rw [harea] at he
  have hf : (-2 * Real.pi) ≠ 0 := mul_ne_zero (by norm_num) Real.pi_pos.ne'
  have he' : (-2 * Real.pi) * (((T.v : ℤ) - T.e + T.f : ℤ) : ℝ) =
      (-2 * Real.pi) * (-2 : ℝ) := by
    rw [← he]
    ring
  exact ⟨hb, by exact_mod_cast mul_left_cancel₀ hf he', hsub⟩

end Bolza.TorusTwoHoledCutNonseparatingCore
