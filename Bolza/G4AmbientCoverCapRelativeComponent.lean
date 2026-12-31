/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4AmbientCoverCapAccess
import Mathlib.Topology.Connected.Clopen

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AmbientCoverCapRelativeComponent

open Set Topology
open G4AmbientCoverCapAccess (Joined)

private theorem joined_reverse {S : Set ℂ} {x y : ℂ} (h : Joined S x y) : Joined S y x := by
  rcases h with h | ⟨p, hp, hsub⟩
  · exact Or.inl h.symm
  · exact Or.inr ⟨p.symm, hp.comp unitInterval.symm_involutive.injective, by
      rwa [Path.symm_range]⟩

/-- If each point admits simple connectors to its relative neighbors,
connected-component membership already gives a simple connector. -/
theorem joined_of_relative_component {S : Set ℂ}
    (hlocal : ∀ z ∈ S, ∃ N : Set ℂ, IsOpen N ∧ z ∈ N ∧
      ∀ w ∈ N ∩ S, Joined S z w)
    {x y : ℂ} (hx : x ∈ S) (hy : y ∈ connectedComponentIn S x) : Joined S x y := by
  classical
  let xS : S := ⟨x, hx⟩
  let A : Set S := {z | Joined S x z.val}
  have hAo : IsOpen A := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    obtain ⟨N, hN, hzN, hjoin⟩ := hlocal z.val z.property
    have hV := (hN.preimage (continuous_subtypeVal : Continuous (Subtype.val : S → ℂ))).mem_nhds
      (show z ∈ (Subtype.val : S → ℂ) ⁻¹' N from hzN)
    exact Filter.mem_of_superset hV (fun w hw => (show Joined S x z.val from hz).trans
      (hjoin w.val ⟨hw, w.property⟩))
  have hBo : IsOpen Aᶜ := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    obtain ⟨N, hN, hzN, hjoin⟩ := hlocal z.val z.property
    have hV := (hN.preimage (continuous_subtypeVal : Continuous (Subtype.val : S → ℂ))).mem_nhds
      (show z ∈ (Subtype.val : S → ℂ) ⁻¹' N from hzN)
    refine Filter.mem_of_superset hV (fun w hw hwA => hz ?_)
    exact (show Joined S x w.val from hwA).trans (joined_reverse (hjoin w.val ⟨hw, w.property⟩))
  have hsub : connectedComponent xS ⊆ A :=
    isPreconnected_connectedComponent.subset_left_of_subset_union hAo hBo disjoint_compl_right
      (fun _ _ => Classical.em _) ⟨xS, mem_connectedComponent, Or.inl rfl⟩
  rw [connectedComponentIn_eq_image hx] at hy
  obtain ⟨w, hw, rfl⟩ := hy
  exact hsub hw

end Bolza.G4AmbientCoverCapRelativeComponent
