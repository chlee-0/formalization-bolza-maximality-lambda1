/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalCapDisjointTransport
public import Mathlib.Analysis.Normed.Module.Convex
import all Bolza.CutMeshPlanarNormalCapRounding
import all Bolza.CutMeshPlanarNormalChordNeighborhoods
import Mathlib.Tactic.Choose

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFiniteCapRounding

open Set Metric Topology
open CutMeshPlanarNormalCapDisjointTransport
open CutMeshPlanarNormalCapRounding (closed_ball_in_interior)
open CutMeshPlanarNormalChordNeighborhoods (common_positive_radius)

variable {ι V : Type*} [Finite ι] [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]

private theorem disjoint_supports (S : ι → Set V) (hc : ∀ i, IsCompact (S i))
    (hd : Pairwise fun i j => Disjoint (S i) (S j)) :
    ∃ ε : ℝ, 0 < ε ∧ Pairwise fun i j => Disjoint (cthickening ε (S i)) (cthickening ε (S j)) := by
  classical
  let J := {ij : ι × ι // ij.1 ≠ ij.2}
  have hsep (ij : J) : ∃ ε : ℝ, 0 < ε ∧
      Disjoint (cthickening ε (S ij.val.1)) (cthickening ε (S ij.val.2)) :=
    (hd ij.property).exists_cthickenings (hc ij.val.1) (hc ij.val.2).isClosed
  choose r hr hrd using hsep
  obtain ⟨ε, hε, _, hle⟩ := common_positive_radius r hr
  refine ⟨ε, hε, fun i j hij => ?_⟩
  let ij : J := ⟨(i, j), hij⟩
  exact (hrd ij).mono (cthickening_mono (hle ij).le _) (cthickening_mono (hle ij).le _)

/-- Replace any finite set of disjoint convex caps by contained round
caps, preserving the index and the chosen center of each cap. -/
theorem exists_resize_finite_caps (S : ι → Set V) (c : ι → V) (r : ι → ℝ)
    (hc : ∀ i, IsCompact (S i)) (hv : ∀ i, Convex ℝ (S i))
    (hi : ∀ i, c i ∈ interior (S i)) (hd : Pairwise fun i j => Disjoint (S i) (S j))
    (hr : ∀ i, 0 < r i) (hrs : ∀ i, closedBall (c i) (r i) ⊆ S i) :
    ∃ E : V ≃ₜ V, ∀ i, E '' S i = closedBall (c i) (r i) := by
  obtain ⟨ε, hε, hdis⟩ := disjoint_supports S hc hd
  let U := fun i => cthickening ε (S i)
  have hUc (i : ι) : IsCompact (U i) :=
    isCompact_of_isClosed_isBounded isClosed_cthickening (hc i).isBounded.cthickening
  have hUv (i : ι) : Convex ℝ (U i) := (hv i).cthickening ε
  have hscope (i : ι) : S i ⊆ interior (U i) :=
    (self_subset_thickening hε _).trans (interior_maximal (thickening_subset_cthickening ε _) isOpen_thickening)
  let T := fun i => closedBall (c i) (r i)
  have hTi (i : ι) : c i ∈ interior (T i) :=
    (interior_maximal ball_subset_closedBall isOpen_ball) (mem_ball_self (hr i))
  exact exists_disjoint_supported_cap_transport S T U c hdis hc
    (fun i => isCompact_closedBall (c i) (r i)) hUc hv (fun i => convex_closedBall (c i) (r i))
    hUv hi hTi hscope (fun i => (hrs i).trans (hscope i))

/-- Round the caps with any prescribed strictly positive upper bounds
on their radii. -/
theorem exists_round_finite_caps (S : ι → Set V) (c : ι → V) (b : ι → ℝ)
    (hc : ∀ i, IsCompact (S i)) (hv : ∀ i, Convex ℝ (S i))
    (hi : ∀ i, c i ∈ interior (S i)) (hd : Pairwise fun i j => Disjoint (S i) (S j))
    (hb : ∀ i, 0 < b i) :
    ∃ (E : V ≃ₜ V) (r : ι → ℝ), ∀ i,
      0 < r i ∧ r i ≤ b i ∧ E '' S i = closedBall (c i) (r i) := by
  classical
  choose R hR hsub using fun i => closed_ball_in_interior (hi i)
  let r (i : ι) := min (R i) (b i)
  have hr (i : ι) : 0 < r i := lt_min (hR i) (hb i)
  obtain ⟨E, hE⟩ := exists_resize_finite_caps S c r hc hv hi hd hr
    (fun i => (closedBall_subset_closedBall (min_le_left _ _)).trans (hsub i))
  exact ⟨E, r, fun i => ⟨hr i, min_le_right _ _, hE i⟩⟩

end Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFiniteCapRounding
