/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

namespace Bolza.Q1BDeckActionInstances.MetricTransport

open Metric Set

private theorem eval_mem_closedBall {X : Type*} [MetricSpace X] {f : X → X}
    (hf : Isometry f) {z x : X} {r s : ℝ} (hx : x ∈ closedBall z r)
    (hfx : f x ∈ closedBall z s) : f z ∈ closedBall z (r + s) := by
  apply mem_closedBall.mpr
  calc
    dist (f z) z ≤ dist (f z) (f x) + dist (f x) z := dist_triangle _ _ _
    _ = dist x z + dist (f x) z := by rw [hf.dist_eq, dist_comm z x]
    _ ≤ r + s := add_le_add (mem_closedBall.mp hx) (mem_closedBall.mp hfx)

/-- Isometries that move one compact set to meet another send a fixed
evaluation point into a common closed ball. -/
theorem eval_transporters_subset_closedBall {A X : Type*} [MetricSpace X]
    (act : A → X → X) (hact : ∀ a, Isometry (act a))
    {K L : Set X} (hK : IsCompact K) (hL : IsCompact L) (z : X) :
    ∃ R : ℝ, (fun a => act a z) '' {a | (act a '' K ∩ L).Nonempty} ⊆ closedBall z R := by
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall z
  obtain ⟨s, hs⟩ := hL.isBounded.subset_closedBall z
  refine ⟨r + s, ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  change (act a '' K ∩ L).Nonempty at ha
  rcases ha with ⟨_, ⟨x, hx, rfl⟩, hLx⟩
  exact eval_mem_closedBall (hact a) (hr hx) (hs hLx)

end Bolza.Q1BDeckActionInstances.MetricTransport
