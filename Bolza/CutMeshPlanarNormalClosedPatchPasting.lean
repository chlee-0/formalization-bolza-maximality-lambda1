/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Topology.LocallyFinite

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalClosedPatchPasting

open Set

/-- Paste continuous maps on a finite family of closed patches. The
equation records the full restriction on each patch. -/
theorem exists_closed_patch_paste {ι X Y : Type*} [Finite ι]
    [TopologicalSpace X] [TopologicalSpace Y]
    (P : ι → Set X) (hP : ∀ i, IsClosed (P i))
    (f : ∀ i, P i → Y) (hf : ∀ i, Continuous (f i))
    (hagree : ∀ i j (x : X) (hi : x ∈ P i) (hj : x ∈ P j), f i ⟨x, hi⟩ = f j ⟨x, hj⟩) :
    ∃ g : (⋃ i, P i) → Y, Continuous g ∧
      ∀ i (x : P i), g ⟨x.val, mem_iUnion.mpr ⟨i, x.property⟩⟩ = f i x := by
  classical
  let U := ⋃ i, P i
  have hex (x : U) : ∃ i, x.val ∈ P i := mem_iUnion.mp x.property
  let g (x : U) := f (Classical.choose (hex x)) ⟨x.val, Classical.choose_spec (hex x)⟩
  have hg (i : ι) (x : U) (hx : x.val ∈ P i) : g x = f i ⟨x.val, hx⟩ :=
    hagree _ _ _ (Classical.choose_spec (hex x)) hx
  refine ⟨g, ?_, fun i x => hg i _ x.property⟩
  let Q (i : ι) : Set U := Subtype.val ⁻¹' P i
  have hQ : (⋃ i, Q i) = univ := eq_univ_of_forall fun x => mem_iUnion.mpr (hex x)
  have hcont : ContinuousOn g (⋃ i, Q i) := by
    apply (locallyFinite_of_finite Q).continuousOn_iUnion
      (fun i => (hP i).preimage continuous_subtypeVal)
    intro i
    apply continuousOn_iff_continuous_restrict.mpr
    let k (x : Q i) : P i := ⟨x.val.val, x.property⟩
    have hk : Continuous k := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
    exact ((hf i).comp hk).congr (fun x => (hg i x.val x.property).symm)
  rwa [hQ, continuousOn_univ] at hcont

end Bolza.CutMeshPlanarNormalClosedPatchPasting
