/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4AmbientCoverCapLocalAccess
import all Bolza.G4AmbientCoverCapRelativeComponent
import Bolza.G4AmbientCoverCapGate
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Convex

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AmbientCoverCapFiniteLocal

open Set Metric Topology PaperSkeleton.Model
open G4AmbientCoverCapAccess (Joined joined_of_mem_component)
open G4AmbientCoverCapGate (isOpen_cap_complement)
open G4AmbientCoverCapLocalAccess (exists_local_cap_access cap_complement_dense_in_band)
open G4AmbientCoverCapRelativeComponent (joined_reverse)

/-- In a small neighborhood within an arbitrary cap band, a connector
between the center and a nearby point uses only its endpoints as
possible moving-trace contacts. -/
theorem exists_local_endpoint_connector {X : Surface} {x : X.carrier}
    (p : Path x x) (hp : InjOn p {t : unitInterval | (t : ℝ) < 1})
    {O W : Set ℂ} (hO : IsOpen O) (F : O → X.carrier) (hF : IsOpenEmbedding F)
    (hW : IsOpen W) (hWO : W ⊆ O) {z : ℂ} (hz : z ∈ W) :
    let M := (Subtype.val : O → ℂ) '' (F ⁻¹' range p)
    ∃ N : Set ℂ, IsOpen N ∧ z ∈ N ∧ N ⊆ W ∧
      ∀ y ∈ N, Joined ((W \ M) ∪ {z, y}) z y := by
  let M := (Subtype.val : O → ℂ) '' (F ⁻¹' range p)
  have hopen : IsOpen (W \ M) := isOpen_cap_complement hO hW hWO F hF.continuous
    (isCompact_range p.continuous).isClosed
  by_cases hzM : z ∈ M
  · obtain ⟨u, hu, rfl⟩ := hzM
    obtain ⟨N, hN, huN, hNW, hjoin⟩ := exists_local_cap_access p hp hO F hF hW hz hu
    refine ⟨N, hN, huN, hNW, ?_⟩
    intro y hy
    have hleft : ({u.val} : Set ℂ) ⊆ {u.val, y} :=
      fun _ h => Or.inl (mem_singleton_iff.mp h)
    by_cases hyM : y ∈ M
    · obtain ⟨v, hv, rfl⟩ := hyM
      obtain ⟨V, hV, hvV, _, hj⟩ := exists_local_cap_access p hp hO F hF hW (hNW hy) hv
      have hvcl : v.val ∈ closure (W \ M) :=
        cap_complement_dense_in_band p hp hO F hF hW (hNW hy)
      obtain ⟨w, hw, hwM⟩ := _root_.mem_closure_iff.mp hvcl (N ∩ V) (hN.inter hV) ⟨hy, hvV⟩
      have hright : ({v.val} : Set ℂ) ⊆ {u.val, v.val} := fun _ h => Or.inr h
      exact ((hjoin w hw.1 hwM.2).mono (union_subset_union Subset.rfl hleft)).trans
        ((joined_reverse (hj w hw.2 hwM.2)).mono (union_subset_union Subset.rfl hright))
    · exact (hjoin y hy hyM).mono (union_subset_union Subset.rfl hleft)
  · have hzU : z ∈ W \ M := ⟨hz, hzM⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen z hzU
    refine ⟨ball z r, isOpen_ball, mem_ball_self hr, fun _ hw => (hball hw).1, ?_⟩
    intro y hy
    have hconn := (convex_ball z r).isPreconnected.subset_connectedComponentIn
      (mem_ball_self hr) hball hy
    exact (joined_of_mem_component hopen hzU hconn).mono subset_union_left

end Bolza.G4AmbientCoverCapFiniteLocal
