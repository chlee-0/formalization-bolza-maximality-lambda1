/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Path

public section
set_option autoImplicit false

namespace Bolza.G4PushOffTube

open Set Filter Topology

/-- Compact injective neighborhoods with a restriction at the branch ends.
On the regular middle the restriction can be dropped. At a branch end
the local test only compares points belonging to the chosen bank. -/
theorem exists_relative_injective_tube {Y Z : Type*} [TopologicalSpace Y]
    [TopologicalSpace Z] [T2Space Z] {f : Y → Z} (hf : Continuous f)
    {K S : Set Y} (hK : IsCompact K) (hKf : InjOn f K)
    (hlocal : ∀ x ∈ K, ∃ U ∈ 𝓝 x, InjOn f (U ∩ S)) :
    ∃ U, IsOpen U ∧ K ⊆ U ∧ InjOn f (U ∩ S) := by
  let R : Set (Y × Y) := {p | p.1 ∈ S → p.2 ∈ S → f p.1 = f p.2 → p.1 = p.2}
  have hp (x y : Y) (hx : x ∈ K) (hy : y ∈ K) : R ∈ (𝓝 x) ×ˢ (𝓝 y) := by
    by_cases he : x = y
    · subst y
      obtain ⟨U, hU, hi⟩ := hlocal x hx
      exact mem_of_superset (prod_mem_prod hU hU)
        (fun _ hUprod hS₁ hS₂ hEq => hi ⟨hUprod.1, hS₁⟩ ⟨hUprod.2, hS₂⟩ hEq)
    · have ho : IsOpen {p : Y × Y | f p.1 ≠ f p.2} :=
        isOpen_ne_fun (hf.comp continuous_fst) (hf.comp continuous_snd)
      have hm : (x, y) ∈ {p : Y × Y | f p.1 ≠ f p.2} := fun hEq => he (hKf hx hy hEq)
      have hO := ho.mem_nhds hm
      rw [nhds_prod_eq] at hO
      exact mem_of_superset hO (fun _ hz _ _ hEq => (hz hEq).elim)
  have hR : R ∈ (𝓝ˢ K) ×ˢ (𝓝ˢ K) :=
    hK.mem_nhdsSet_prod_of_forall fun x hx =>
      hK.mem_prod_nhdsSet_of_forall fun y hy => hp x y hx hy
  obtain ⟨U, hU, V, hV, hUV⟩ := Filter.mem_prod_iff.mp hR
  refine ⟨interior (U ∩ V), isOpen_interior, ?_, ?_⟩
  · intro x hx
    exact mem_interior_iff_mem_nhds.mpr (mem_nhdsSet_iff_forall.mp (inter_mem hU hV) x hx)
  · intro x hx y hy hEq
    exact hUV (show (x, y) ∈ U ×ˢ V from
      ⟨(interior_subset hx.1).1, (interior_subset hy.1).2⟩) hx.2 hy.2 hEq

/-- Joint continuity keeps the whole moving leg in any open neighborhood
of its limiting leg. The unit interval is compact. -/
theorem eventually_range_subset {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {F : Y × unitInterval → Z} (hF : Continuous F) {q : Y} {U : Set Z}
    (hU : IsOpen U) (hq : range (fun t : unitInterval => F (q, t)) ⊆ U) :
    ∀ᶠ w in 𝓝 q, range (fun t : unitInterval => F (w, t)) ⊆ U := by
  have hK : IsCompact (univ : Set unitInterval) := isCompact_univ
  have hmem : F ⁻¹' U ∈ (𝓝 q) ×ˢ (𝓝ˢ (univ : Set unitInterval)) := by
    apply hK.mem_prod_nhdsSet_of_forall
    intro t _
    rw [← nhds_prod_eq]
    exact (hU.preimage hF).mem_nhds (hq (mem_range_self t))
  obtain ⟨V, hV, W, hW, hVW⟩ := Filter.mem_prod_iff.mp hmem
  refine mem_of_superset hV ?_
  rintro w hw _ ⟨t, rfl⟩
  have ht : t ∈ W := mem_of_mem_nhds (mem_nhdsSet_iff_forall.mp hW t (mem_univ t))
  exact hVW (show (w, t) ∈ V ×ˢ W from ⟨hw, ht⟩)

end Bolza.G4PushOffTube
