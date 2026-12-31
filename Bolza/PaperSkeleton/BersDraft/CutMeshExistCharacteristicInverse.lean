/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Topology.CWComplex.Classical.Basic
import Mathlib.Topology.Compactness.Compact

@[expose] public section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshExistCharacteristicInverse

open Set Topology

/-- A continuous extension over a compact cell domain gives continuity of
the open-cell inverse when an open-cell fiber has no extra boundary points. -/
theorem continuousOn_inverse_of_compact {Z Y : Type} [TopologicalSpace Z] [TopologicalSpace Y]
    [T2Space Y] (p : PartialEquiv Z Y) {D : Set Z} (hD : IsCompact D)
    (hsrc : p.source ⊆ D) (hc : ContinuousOn p D)
    (hfiber : ∀ u ∈ D, ∀ v ∈ p.source, p u = p v → u = v) :
    ContinuousOn p.symm p.target := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  rw [continuous_iff_isClosed]
  intro S hS
  letI domainCompact : CompactSpace D := isCompact_iff_compactSpace.mp hD
  let f : D → Y := fun z => p z.val
  have hf : Continuous f := hc.domRestrict
  let T : Set Y := f '' (Subtype.val ⁻¹' S : Set D)
  have hT : IsClosed T := hf.isClosedMap _ (hS.preimage continuous_subtypeVal)
  have he : p.target.domRestrict p.symm ⁻¹' S = (Subtype.val : p.target → Y) ⁻¹' T := by
    ext y
    change p.symm y.val ∈ S ↔ y.val ∈ T
    have hy := p.map_target y.property
    have hpy := p.right_inv y.property
    constructor
    · intro hs
      exact ⟨⟨p.symm y.val, hsrc hy⟩, hs, hpy⟩
    · rintro ⟨z, hz, hzy⟩
      have h : z.val = p.symm y.val :=
        hfiber z.val z.property (p.symm y.val) hy (hzy.trans hpy.symm)
      change z.val ∈ S at hz
      exact h ▸ hz
  rw [he]
  exact hT.preimage continuous_subtypeVal

end Bolza.PaperSkeleton.BersDraft.CutMeshExistCharacteristicInverse
