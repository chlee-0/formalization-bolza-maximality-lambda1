/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4TorusSidesIsolatedTangency
import Mathlib.Topology.Constructions

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4TorusSidesContactGerm

open Set Metric Topology PaperSkeleton.Model
open G4TorusSidesIsolatedTangency (OneSidedContact)

private theorem oneSided_of_local_eq {X : Surface} {K K' L U : Set X.carrier}
    {z : X.carrier} (hU : IsOpen U) (hz : z ∈ U)
    (he : ∀ w ∈ U, w ∈ K ↔ w ∈ K') (h : OneSidedContact K L z) :
    OneSidedContact K' L z := by
  obtain ⟨W, f, a, b, ℓ, c, n, hW, hzW, hf, hfB, ha, hb, hab, h₀, h₁, hn, htrace, hside⟩ := h
  let i : (W ∩ U : Set X.carrier) → W := Set.inclusion inter_subset_left
  have hi : IsOpenEmbedding i := by
    apply IsOpenEmbedding.of_comp _ hW.isOpenEmbedding_subtypeVal
    exact (hW.inter hU).isOpenEmbedding_subtypeVal
  refine ⟨W ∩ U, f ∘ i, a, b, ℓ, c, n, hW.inter hU, ⟨hzW, hz⟩, hf.comp hi, ?_,
    ha, hb, hab, h₀, h₁, hn, ?_, ?_⟩
  · rintro _ ⟨w, rfl⟩
    exact hfB (mem_range_self (i w))
  · intro w
    exact (he w.val w.property.2).symm.trans (htrace (i w))
  · intro w hw
    exact hside (i w) hw

/-- An ambient map fixed in an open neighborhood preserves the
one-sided classification at that contact. -/
theorem oneSided_iff_of_fixed_near {X : Surface} {K L U : Set X.carrier}
    {z : X.carrier} (F : X.carrier ≃ₜ X.carrier) (hU : IsOpen U) (hz : z ∈ U)
    (hfix : ∀ w ∈ U, F w = w) :
    OneSidedContact (F '' K) L z ↔ OneSidedContact K L z := by
  have he (w : X.carrier) (hw : w ∈ U) : w ∈ F '' K ↔ w ∈ K := by
    constructor
    · rintro ⟨v, hv, hvw⟩
      have heq := F.injective (hvw.trans (hfix w hw).symm)
      rwa [heq] at hv
    · intro hwK
      exact ⟨w, hwK, hfix w hw⟩
  exact ⟨oneSided_of_local_eq hU hz he, oneSided_of_local_eq hU hz (fun w hw => (he w hw).symm)⟩

end Bolza.G4TorusSidesContactGerm
