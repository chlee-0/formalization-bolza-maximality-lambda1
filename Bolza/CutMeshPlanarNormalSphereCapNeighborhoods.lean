/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalSphereCapPosition
public import Bolza.CutMeshPlanarNormalCapRounding
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalSphereCapNeighborhoods

open Set Metric Topology
open CutMeshPlanarNormalSphereCapInversion CutMeshPlanarNormalSphereCapPosition CutMeshPlanarNormalCapRounding

/-- The centers used in the target finite and exterior charts. -/
def capMark (i : Fin 3) : OnePoint ℂ :=
  if i = 0 then OnePoint.infty else if i = 1 then includeComplex (-1) else includeComplex 1

/-- Move the three round caps into prescribed neighborhoods of the target
marks, keeping the exterior and finite round-cap descriptions. -/
theorem exists_place_round_caps (c : Fin 3 → ℂ) (R : Fin 3 → ℝ)
    (hr : ∀ i, 0 < R i)
    (hdis : Pairwise (fun i j => Disjoint (closedBall (c i) (R i)) (closedBall (c j) (R j))))
    (U : Fin 3 → Set (OnePoint ℂ)) (ho : ∀ i, IsOpen (U i)) (hU : ∀ i, capMark i ∈ U i) :
    let A := fun i => includeComplex '' closedBall (c i) (R i)
    ∃ H : OnePoint ℂ ≃ₜ OnePoint ℂ,
      (∀ i, H '' A i ⊆ U i ∧ capMark i ∈ interior (H '' A i)) ∧
      (∃ (p : ℂ) (s : ℝ), 0 < s ∧ H '' A 0 = (includeComplex '' ball p s)ᶜ) ∧
      ∀ i, i ≠ 0 → ∃ (p : ℂ) (s : ℝ), 0 < s ∧ H '' A i = includeComplex '' closedBall p s := by
  classical
  have hc : Function.Injective c := by
    intro i j h
    by_contra hne
    have hj : c i ∈ closedBall (c j) (R j) := by
      rw [h]
      exact mem_closedBall_self (hr j).le
    exact (Set.disjoint_left.mp (hdis hne)) (mem_closedBall_self (hr i).le) hj
  have havoid (i : Fin 3) (hi : i ≠ 0) : R i < ‖c i - c 0‖ := by
    have hn : c 0 ∉ closedBall (c i) (R i) := fun h =>
      (Set.disjoint_left.mp (hdis hi.symm)) (mem_closedBall_self (hr 0).le) h
    rwa [mem_closedBall, dist_comm, dist_eq_norm, not_le] at hn
  obtain ⟨F, h0, h1, h2, hf⟩ := exists_round_cap_position_map c hc
  have hmark (i : Fin 3) : F (includeComplex (c i)) = capMark i := by
    fin_cases i
    · exact h0
    · change F (includeComplex (c 1)) = capMark 1
      have hn : (1 : Fin 3) ≠ 0 := by decide +kernel
      simpa only [capMark, if_neg hn, if_pos rfl, if_true] using h1
    · change F (includeComplex (c 2)) = capMark 2
      have hn : (2 : Fin 3) ≠ 0 := by decide +kernel
      have hn' : (2 : Fin 3) ≠ 1 := by decide +kernel
      simpa only [capMark, if_neg hn, if_neg hn'] using h2
  have hcoe : IsOpenEmbedding includeComplex := OnePoint.isOpenEmbedding_coe
  let G := F ∘ includeComplex
  have hδ (i : Fin 3) : ∃ d : ℝ, 0 < d ∧ ball (c i) d ⊆ G ⁻¹' U i := by
    have hm : c i ∈ G ⁻¹' U i := by
      change F (includeComplex (c i)) ∈ U i
      rw [hmark i]
      exact hU i
    exact Metric.isOpen_iff.mp ((ho i).preimage (F.continuous.comp hcoe.continuous)) _ hm
  choose d hd hnear using hδ
  let r (i : Fin 3) := min (R i) (d i / 2)
  have hr' (i : Fin 3) : 0 < r i := lt_min (hr i) (half_pos (hd i))
  have hrr (i : Fin 3) : r i ≤ R i := min_le_left _ _
  obtain ⟨E, he⟩ := exists_shrink_three_caps c R r hr hr' hrr hdis
  let H := E.onePointCongr.trans F
  have hH (i : Fin 3) : H '' (includeComplex '' closedBall (c i) (R i)) =
      F '' (includeComplex '' closedBall (c i) (r i)) := by
    change (F ∘ E.onePointCongr) '' (includeComplex '' closedBall (c i) (R i)) = _
    have hmid : E.onePointCongr '' (includeComplex '' closedBall (c i) (R i)) =
        includeComplex '' closedBall (c i) (r i) := by
      rw [image_image]
      change (includeComplex ∘ E) '' closedBall (c i) (R i) = _
      rw [image_comp, he i]
    rw [image_comp, hmid]
  obtain ⟨hout, hin⟩ := hf r hr' (fun i hi => (hrr i).trans_lt (havoid i hi))
  refine ⟨H, ?_, ?_, ?_⟩
  · intro i
    rw [hH i]
    refine ⟨?_, ?_⟩
    · rw [← image_comp]
      exact image_subset_iff.mpr ((closedBall_subset_ball ((min_le_right _ _).trans_lt
        (half_lt_self (hd i)))).trans (hnear i))
    · rw [← hmark i, ← F.image_interior]
      exact mem_image_of_mem F (hcoe.isOpenMap.image_interior_subset _
        (mem_image_of_mem includeComplex
          ((interior_maximal ball_subset_closedBall isOpen_ball) (mem_ball_self (hr' i)))))
  · rw [hH 0]
    exact hout
  · intro i hi
    rw [hH i]
    exact hin i hi

end Bolza.CutMeshPlanarNormalSphereCapNeighborhoods
