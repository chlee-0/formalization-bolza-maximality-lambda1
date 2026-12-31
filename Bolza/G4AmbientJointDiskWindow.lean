/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

@[expose] public section
set_option autoImplicit false

namespace Bolza.G4AmbientJointDiskWindow

open Set Topology

/-- Shrink the given neighborhood so the two marks stay in prescribed
open parameter windows. A finite set of unwanted common contacts can
be removed at the same time if it misses the closed region. -/
theorem exists_open_joint_window (F G : C(ℝ, ℂ))
    (hF : ∀ {K : Set ℂ}, IsCompact K → IsCompact (F ⁻¹' K))
    (hG : ∀ {K : Set ℂ}, IsCompact K → IsCompact (G ⁻¹' K))
    {A U S : Set ℂ} (hU : IsOpen U) (hAU : A ⊆ U) (hS : S.Finite)
    (hAS : Disjoint A S) {I J : Set ℝ} (hI : IsOpen I) (hJ : IsOpen J)
    (hAI : F ⁻¹' A ⊆ I) (hAJ : G ⁻¹' A ⊆ J) :
    ∃ V : Set ℂ, IsOpen V ∧ A ⊆ V ∧ V ⊆ U \ S ∧
      F ⁻¹' V ⊆ I ∧ G ⁻¹' V ⊆ J := by
  have hFp : IsProperMap F := by
    refine isProperMap_iff_isCompact_preimage.mpr ⟨F.continuous, ?_⟩
    intro K hK
    exact hF (K := K) hK
  have hGp : IsProperMap G := by
    refine isProperMap_iff_isCompact_preimage.mpr ⟨G.continuous, ?_⟩
    intro K hK
    exact hG (K := K) hK
  let B := (F '' Iᶜ ∪ G '' Jᶜ) ∪ S
  have hB : IsClosed B :=
    ((hFp.isClosedMap _ hI.isClosed_compl).union (hGp.isClosedMap _ hJ.isClosed_compl)).union
      hS.isClosed
  refine ⟨U \ B, hU.sdiff hB, ?_, fun z hz => ⟨hz.1, fun h => hz.2 (Or.inr h)⟩, ?_, ?_⟩
  · intro z hz
    refine ⟨hAU hz, ?_⟩
    rintro ((⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | hzS)
    · exact ht (hAI (show t ∈ F ⁻¹' A from hz))
    · exact ht (hAJ (show t ∈ G ⁻¹' A from hz))
    · exact disjoint_left.mp hAS hz hzS
  · intro t ht
    by_contra hn
    exact ht.2 (Or.inl (Or.inl ⟨t, hn, rfl⟩))
  · intro t ht
    by_contra hn
    exact ht.2 (Or.inl (Or.inr ⟨t, hn, rfl⟩))

end Bolza.G4AmbientJointDiskWindow
