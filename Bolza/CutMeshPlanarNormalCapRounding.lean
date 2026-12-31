/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalCapDisjointTransport
public import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalCapRounding

open Set Metric Topology
open CutMeshPlanarNormalCapDisjointTransport

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]

private theorem triple_neighborhoods (S : Fin 3 → Set V) (hc : ∀ i, IsCompact (S i))
    (hd : Pairwise (fun i j => Disjoint (S i) (S j))) :
    ∃ ε : ℝ, 0 < ε ∧ Pairwise (fun i j => Disjoint (cthickening ε (S i)) (cthickening ε (S j))) := by
  obtain ⟨a, ha, h01⟩ := (hd (by decide +kernel : (0 : Fin 3) ≠ 1)).exists_cthickenings (hc 0) (hc 1).isClosed
  obtain ⟨b, hb, h02⟩ := (hd (by decide +kernel : (0 : Fin 3) ≠ 2)).exists_cthickenings (hc 0) (hc 2).isClosed
  obtain ⟨c, hc', h12⟩ := (hd (by decide +kernel : (1 : Fin 3) ≠ 2)).exists_cthickenings (hc 1) (hc 2).isClosed
  let ε := min a (min b c)
  have hea : ε ≤ a := min_le_left _ _
  have heb : ε ≤ b := (min_le_right a (min b c)).trans (min_le_left _ _)
  have hec : ε ≤ c := (min_le_right a (min b c)).trans (min_le_right _ _)
  have H01 := h01.mono (cthickening_mono hea (S 0)) (cthickening_mono hea (S 1))
  have H02 := h02.mono (cthickening_mono heb (S 0)) (cthickening_mono heb (S 2))
  have H12 := h12.mono (cthickening_mono hec (S 1)) (cthickening_mono hec (S 2))
  refine ⟨ε, lt_min ha (lt_min hb hc'), ?_⟩
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact H01
  · exact H02
  · exact H01.symm
  · exact (hij rfl).elim
  · exact H12
  · exact H02.symm
  · exact H12.symm
  · exact (hij rfl).elim

private theorem closed_ball_in_interior {S : Set V} {x : V} (hx : x ∈ interior S) :
    ∃ r : ℝ, 0 < r ∧ closedBall x r ⊆ S := by
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  exact ⟨r / 2, half_pos hr, (closedBall_subset_ball (half_lt_self hr)).trans (hsub.trans interior_subset)⟩

private theorem exists_resize_three_caps (S : Fin 3 → Set V) (c : Fin 3 → V) (r : Fin 3 → ℝ)
    (hc : ∀ i, IsCompact (S i)) (hv : ∀ i, Convex ℝ (S i)) (hi : ∀ i, c i ∈ interior (S i))
    (hd : Pairwise (fun i j => Disjoint (S i) (S j)))
    (hr : ∀ i, 0 < r i) (hrs : ∀ i, closedBall (c i) (r i) ⊆ S i) :
    ∃ E : V ≃ₜ V, ∀ i, E '' S i = closedBall (c i) (r i) := by
  obtain ⟨ε, hε, hdis⟩ := triple_neighborhoods S hc hd
  let U := fun i => cthickening ε (S i)
  have hUc (i : Fin 3) : IsCompact (U i) :=
    isCompact_of_isClosed_isBounded isClosed_cthickening (hc i).isBounded.cthickening
  have hUv (i : Fin 3) : Convex ℝ (U i) := (hv i).cthickening ε
  have hscope (i : Fin 3) : S i ⊆ interior (U i) :=
    (self_subset_thickening hε _).trans (interior_maximal (thickening_subset_cthickening ε _) isOpen_thickening)
  let T := fun i => closedBall (c i) (r i)
  have hTi (i : Fin 3) : c i ∈ interior (T i) := by
    exact (interior_maximal ball_subset_closedBall isOpen_ball) (mem_ball_self (hr i))
  exact exists_disjoint_supported_cap_transport S T U c hdis hc
    (fun i => isCompact_closedBall (c i) (r i)) hUc hv (fun i => convex_closedBall (c i) (r i))
    hUv hi hTi hscope (fun i => (hrs i).trans (hscope i))

/-- Shrink three disjoint round caps to any smaller positive radii
at their original centers. -/
theorem exists_shrink_three_caps (c : Fin 3 → V) (R r : Fin 3 → ℝ)
    (hR : ∀ i, 0 < R i) (hr : ∀ i, 0 < r i) (hle : ∀ i, r i ≤ R i)
    (hd : Pairwise (fun i j => Disjoint (closedBall (c i) (R i)) (closedBall (c j) (R j)))) :
    ∃ E : V ≃ₜ V, ∀ i, E '' closedBall (c i) (R i) = closedBall (c i) (r i) :=
  exists_resize_three_caps (fun i => closedBall (c i) (R i)) c r
    (fun i => isCompact_closedBall (c i) (R i)) (fun i => convex_closedBall (c i) (R i))
    (fun i => (interior_maximal ball_subset_closedBall isOpen_ball) (mem_ball_self (hR i)))
    hd hr (fun i => closedBall_subset_closedBall (hle i))

/-- Round three disjoint compact convex caps simultaneously. The centers
are prescribed interior points of the original caps. -/
theorem exists_round_three_caps (S : Fin 3 → Set V) (c : Fin 3 → V)
    (hc : ∀ i, IsCompact (S i)) (hv : ∀ i, Convex ℝ (S i)) (hi : ∀ i, c i ∈ interior (S i))
    (hd : Pairwise (fun i j => Disjoint (S i) (S j))) :
    ∃ (E : V ≃ₜ V) (r : Fin 3 → ℝ), ∀ i, 0 < r i ∧ E '' S i = closedBall (c i) (r i) := by
  classical
  have hb (i : Fin 3) := closed_ball_in_interior (hi i)
  choose r hr hrs using hb
  obtain ⟨E, hE⟩ := exists_resize_three_caps S c r hc hv hi hd hr hrs
  exact ⟨E, r, fun i => ⟨hr i, hE i⟩⟩

end Bolza.CutMeshPlanarNormalCapRounding
