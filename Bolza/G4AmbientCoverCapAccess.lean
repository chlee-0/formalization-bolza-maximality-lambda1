/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4AmbientCoverCapJoin
public import Mathlib.Topology.Connected.Basic
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Connected.Clopen

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AmbientCoverCapAccess

open Set Metric Topology
open G4AmbientCoverCapJoin (exists_simple_join)

/-- Two ports can be joined inside a set, allowing a port to be
used twice without introducing a constant cap piece. -/
def Joined (S : Set ℂ) (x y : ℂ) : Prop :=
  x = y ∨ ∃ p : Path x y, Function.Injective p ∧ range p ⊆ S

theorem Joined.mono {S T : Set ℂ} {x y : ℂ} (h : Joined S x y) (hST : S ⊆ T) :
    Joined T x y := by
  rcases h with h | ⟨p, hp, hs⟩
  · exact Or.inl h
  · exact Or.inr ⟨p, hp, hs.trans hST⟩

theorem Joined.trans {S : Set ℂ} {x y z : ℂ} (hxy : Joined S x y) (hyz : Joined S y z) :
    Joined S x z := by
  rcases hxy with rfl | ⟨p, hp, hps⟩
  · exact hyz
  rcases hyz with rfl | ⟨q, hq, hqs⟩
  · exact Or.inr ⟨p, hp, hps⟩
  by_cases hxz : x = z
  · exact Or.inl hxz
  · obtain ⟨r, hr, hsub⟩ := exists_simple_join p q hp hq hxz
    exact Or.inr ⟨r, hr, hsub.trans (union_subset hps hqs)⟩

private theorem segment_joined {S : Set ℂ} {x y : ℂ} (hS : Convex ℝ S)
    (hx : x ∈ S) (hy : y ∈ S) : Joined S x y := by
  by_cases he : x = y
  · exact Or.inl he
  · exact Or.inr ⟨Path.segment x y, Path.segment_injective_of_ne he,
      (Path.range_segment x y).subset.trans (hS.segment_subset hx hy)⟩

private theorem open_cap_access {U : Set ℂ} (hU : IsOpen U) (a : ℂ) :
    IsOpen {x ∈ U | Joined U a x} := by
  apply Metric.isOpen_iff.mpr
  intro x hx
  obtain ⟨r, hr, hs⟩ := Metric.isOpen_iff.mp hU x hx.1
  refine ⟨r, hr, fun y hy => ⟨hs hy, hx.2.trans ?_⟩⟩
  exact (segment_joined (convex_ball _ _) (mem_ball_self hr) hy).mono hs

private theorem open_cap_inaccessible {U : Set ℂ} (hU : IsOpen U) (a : ℂ) :
    IsOpen {x ∈ U | ¬ Joined U a x} := by
  apply Metric.isOpen_iff.mpr
  intro x hx
  obtain ⟨r, hr, hs⟩ := Metric.isOpen_iff.mp hU x hx.1
  refine ⟨r, hr, fun y hy => ⟨hs hy, fun h => hx.2 (h.trans ?_)⟩⟩
  exact (segment_joined (convex_ball _ _) hy (mem_ball_self hr)).mono hs

/-- Membership in one open planar chamber supplies a simple cap
connector entirely within that chamber. -/
theorem joined_of_mem_component {U : Set ℂ} (hU : IsOpen U) {x y : ℂ}
    (hx : x ∈ U) (hy : y ∈ connectedComponentIn U x) : Joined U x y := by
  classical
  let A := {v ∈ U | Joined U x v}
  let B := {v ∈ U | ¬ Joined U x v}
  have hA : IsOpen A := open_cap_access hU x
  have hB : IsOpen B := open_cap_inaccessible hU x
  have hAB : Disjoint A B := disjoint_left.mpr (fun _ ha hb => hb.2 ha.2)
  have hcover : connectedComponentIn U x ⊆ A ∪ B := by
    intro w hw
    have hwU := connectedComponentIn_subset U x hw
    by_cases h : Joined U x w
    · exact Or.inl ⟨hwU, h⟩
    · exact Or.inr ⟨hwU, h⟩
  have hsub := isPreconnected_connectedComponentIn.subset_left_of_subset_union
    hA hB hAB hcover
    ⟨x, mem_connectedComponentIn hx, hx, Or.inl rfl⟩
  exact (hsub hy).2

end Bolza.G4AmbientCoverCapAccess
