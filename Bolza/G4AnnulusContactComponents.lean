/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Compactness.Compact

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AnnulusContactComponents

open Set Metric

theorem contact_component_open {V : Set ℝ} (hV : IsOpen V) (t : ℝ) :
    IsOpen (connectedComponentIn V t) := by
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp
    (hV.mem_nhds (connectedComponentIn_subset V t hy))
  have hb : IsPreconnected (ball y r) := by rw [Real.ball_eq_Ioo]; exact isPreconnected_Ioo
  rw [connectedComponentIn_eq hy]
  exact Filter.mem_of_superset (ball_mem_nhds y hr)
    (hb.subset_connectedComponentIn (mem_ball_self hr) hsub)

/-- A compact contact parameter set meets just finitely many
components of its open parameter neighborhood. The components are
selected as sets, so any repeated representative gives one member. -/
theorem exists_finite_contact_components {T V : Set ℝ} (hT : IsCompact T)
    (hV : IsOpen V) (hTV : T ⊆ V) :
    ∃ F : Finset (Set ℝ),
      (∀ A ∈ F, ∃ t ∈ T, A = connectedComponentIn V t) ∧
      (∀ A ∈ F, ∀ B ∈ F, A ≠ B → Disjoint A B) ∧
      T ⊆ ⋃ A ∈ F, A := by
  classical
  let U (t : T) := connectedComponentIn V t.val
  have hU : T ⊆ ⋃ t, U t := by
    intro t ht
    exact mem_iUnion.mpr ⟨⟨t, ht⟩, mem_connectedComponentIn (hTV ht)⟩
  obtain ⟨s, hs⟩ := hT.elim_finite_subcover U (fun t => contact_component_open hV t.val) hU
  refine ⟨s.image U, ?_, ?_, ?_⟩
  · intro A hA
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hA
    exact ⟨t.val, t.property, rfl⟩
  · intro A hA B hB hn
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hB
    exact disjoint_left.mpr fun _ hzA hzB =>
      hn ((connectedComponentIn_eq hzA).trans (connectedComponentIn_eq hzB).symm)
  · intro t ht
    obtain ⟨i, hi, hti⟩ := mem_iUnion₂.mp (hs ht)
    exact mem_iUnion₂.mpr ⟨U i, Finset.mem_image_of_mem U hi, hti⟩

end Bolza.G4AnnulusContactComponents
