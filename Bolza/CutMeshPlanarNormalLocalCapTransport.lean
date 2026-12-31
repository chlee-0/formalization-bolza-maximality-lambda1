/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalLocalCapMap

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalLocalCapTransport

open Set Topology Bornology
open scoped Pointwise
open CutMeshPlanarNormalCapGauge CutMeshPlanarNormalLocalCapMap

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Transport nested caps without moving any point outside the support interior. -/
def localCapHomeomorph (U S T : CenteredBody V)
    (hS : S.carrier ⊆ interior U.carrier) (hT : T.carrier ⊆ interior U.carrier) : V ≃ₜ V where
  toFun := localCapMap U S T
  invFun := localCapMap U T S
  left_inv := localCapMap_reverse U S T hS hT
  right_inv := localCapMap_reverse U T S hT hS
  continuous_toFun := localCapMap_continuous U S T hS
  continuous_invFun := localCapMap_continuous U T S hT

private def centered (S : Set V) (c : V) (hS : IsCompact S) (hv : Convex ℝ S) (hc : c ∈ interior S) :
    CenteredBody V := by
  let H := Homeomorph.addLeft (-c)
  have hK : IsCompact (H '' S) := hS.image H.continuous
  refine ⟨H '' S, ?_, hK.isClosed, ?_, NormedSpace.isVonNBounded_of_isBounded ℝ hK.isBounded⟩
  · change Convex ℝ ((-c) +ᵥ S)
    exact hv.vadd (-c)
  · apply mem_interior_iff_mem_nhds.mp
    rw [← H.image_interior S]
    exact ⟨c, hc, neg_add_cancel c⟩

private theorem mem_homeomorph_image_iff (H : V ≃ₜ V) {S : Set V} {x : V} :
    H x ∈ H '' S ↔ x ∈ S := by
  constructor
  · rintro ⟨y, hy, he⟩
    exact H.injective he ▸ hy
  · exact mem_image_of_mem H

/-- Transport compact convex caps with a common interior point within
an enclosing compact convex neighborhood. The map fixes the frontier
and the exterior of the enclosing neighborhood. -/
theorem exists_supported_cap_transport {S T U : Set V} (hS : IsCompact S) (hT : IsCompact T)
    (hU : IsCompact U) (hvS : Convex ℝ S) (hvT : Convex ℝ T) (hvU : Convex ℝ U)
    {c : V} (hcS : c ∈ interior S) (hcT : c ∈ interior T)
    (hSU : S ⊆ interior U) (hTU : T ⊆ interior U) :
    ∃ E : V ≃ₜ V, E '' S = T ∧ ∀ x ∉ interior U, E x = x := by
  let H := Homeomorph.addLeft (-c)
  let U₀ := centered U c hU hvU (hSU (interior_subset hcS))
  let S₀ := centered S c hS hvS hcS
  let T₀ := centered T c hT hvT hcT
  have h₁ : S₀.carrier ⊆ interior U₀.carrier := by
    change H '' S ⊆ interior (H '' U)
    rw [← H.image_interior U]
    exact image_mono hSU
  have h₂ : T₀.carrier ⊆ interior U₀.carrier := by
    change H '' T ⊆ interior (H '' U)
    rw [← H.image_interior U]
    exact image_mono hTU
  let F := localCapHomeomorph U₀ S₀ T₀ h₁ h₂
  let E := H.trans (F.trans H.symm)
  have he (x : V) : H (E x) = localCapMap U₀ S₀ T₀ (H x) := H.apply_symm_apply (F (H x))
  have hmem (x : V) : E x ∈ T ↔ x ∈ S := by
    rw [← mem_homeomorph_image_iff H (S := T), ← mem_homeomorph_image_iff H (S := S), he]
    exact localCapMap_mem_iff U₀ S₀ T₀ h₁ h₂ (H x)
  refine ⟨E, ?_, ?_⟩
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (hmem x).mpr hx
    · intro hy
      exact ⟨E.symm y, (hmem _).mp (by rwa [E.apply_symm_apply]), E.apply_symm_apply y⟩
  · intro x hx
    apply H.injective
    rw [he]
    apply localCapMap_fix U₀ S₀ T₀ h₁
    change H x ∉ interior (H '' U)
    rw [← H.image_interior U]
    exact fun hy => hx ((mem_homeomorph_image_iff H).mp hy)

end Bolza.CutMeshPlanarNormalLocalCapTransport
