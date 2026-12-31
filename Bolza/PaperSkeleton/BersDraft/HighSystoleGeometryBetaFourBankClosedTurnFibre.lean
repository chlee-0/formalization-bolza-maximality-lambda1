/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PeakMarkedChart.AnnularSlit
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.IntermediateValue

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankClosedTurnFibre

open Set Topology
open PeakMarkedChart.AnnularSlit (angle angle_eq_iff)

variable {I Z : Type} [Finite I]

private theorem eq_on_closed_interval_cover (A : I → Set unitInterval)
    (hA : ∀ j, IsClosed (A j)) (hcover : ∀ x, x ∈ ⋃ j, A j)
    (H : unitInterval → Z) {x y : unitInterval} (hxy : x ≤ y)
    (hlocal : ∀ j a b, a ∈ A j ∩ Icc x y → b ∈ A j ∩ Icc x y → H a = H b) : H x = H y := by
  classical
  let Good (j : I) := ∃ z, z ∈ A j ∩ Icc x y ∧ H z = H x
  let U := ⋃ j : {j // Good j}, A j.val
  let V := ⋃ j : {j // ¬ Good j}, A j.val
  have hu (z : unitInterval) (hz : z ∈ Icc x y) (h : z ∈ U) : H z = H x := by
    obtain ⟨j, hj⟩ := mem_iUnion.mp h
    obtain ⟨w, hw, he⟩ := j.property
    exact (hlocal j.val z w ⟨hj, hz⟩ hw).trans he
  have hcover' : Icc x y ⊆ U ∪ V := by
    intro z hz
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hcover z)
    by_cases he : Good j
    · exact Or.inl (mem_iUnion.mpr ⟨⟨j, he⟩, hj⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨j, he⟩, hj⟩)
  have hdis : Icc x y ∩ (U ∩ V) = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro z ⟨hz, hzU, hzV⟩
    obtain ⟨j, hj⟩ := mem_iUnion.mp hzV
    exact j.property ⟨z, ⟨hj, hz⟩, hu z hz hzU⟩
  have hx : x ∈ Icc x y := left_mem_Icc.mpr hxy
  have hy : y ∈ Icc x y := right_mem_Icc.mpr hxy
  have hxU : x ∈ U := by
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hcover x)
    exact mem_iUnion.mpr ⟨⟨j, x, ⟨hj, hx⟩, rfl⟩, hj⟩
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp (isPreconnected_Icc : IsPreconnected (Icc x y))
      U V (isClosed_iUnion_of_finite fun j => hA j.val) (isClosed_iUnion_of_finite fun j => hA j.val)
      hcover' hdis with h | h
  · exact (hu y hy (h hy)).symm
  · have he : x ∈ Icc x y ∩ (U ∩ V) := ⟨hx, hxU, h hx⟩
    rw [hdis] at he
    exact (notMem_empty x he).elim

/-- A value constant on each sector's portion of a level interval is
constant on the whole level interval. -/
theorem closed_turn_class_of_equal_value (A : I → Set unitInterval)
    (hA : ∀ j, IsClosed (A j)) (hcover : ∀ x, x ∈ ⋃ j, A j)
    (H : unitInterval → Z) (compress : unitInterval → unitInterval) (hm : Monotone compress)
    (hlocal : ∀ i x y, x ∈ A i → y ∈ A i → compress x = compress y → H x = H y)
    {x y : unitInterval} (he : compress x = compress y) : H x = H y := by
  have step (a b : unitInterval) (hab : a ≤ b) (he : compress a = compress b) : H a = H b := by
    apply eq_on_closed_interval_cover A hA hcover H hab
    intro i u v hu hv
    have mid (w : unitInterval) (hw : w ∈ Icc a b) : compress w = compress b :=
      le_antisymm (hm hw.2) (he.symm.trans_le (hm hw.1))
    exact hlocal i u v hu.1 hv.1 ((mid u hu.2).trans (mid v hv.2).symm)
  rcases le_total x y with h | h
  · exact step x y h he
  · exact (step y x h he.symm).symm

/-- Equal compressed angles read one class. Across the slit, the two
level intervals attach through the original equality of the ends. -/
theorem closed_turn_class_of_equal_angle (A : I → Set unitInterval)
    (hA : ∀ j, IsClosed (A j)) (hcover : ∀ x, x ∈ ⋃ j, A j)
    (H : unitInterval → Z) (hslit : H 0 = H 1)
    (compress : unitInterval → unitInterval) (hm : Monotone compress)
    (h₀ : compress 0 = 0) (h₁ : compress 1 = 1)
    (hlocal : ∀ i x y, x ∈ A i → y ∈ A i → compress x = compress y → H x = H y)
    {x y : unitInterval} (he : angle (compress x) = angle (compress y)) : H x = H y := by
  have h (a b : unitInterval) (e : compress a = compress b) : H a = H b :=
    closed_turn_class_of_equal_value A hA hcover H compress hm hlocal (x := a) (y := b) e
  rcases (angle_eq_iff _ _).mp he with e | ⟨e₀, e₁⟩ | ⟨e₁, e₀⟩
  · exact h x y e
  · exact (h x 0 (e₀.trans h₀.symm)).trans (hslit.trans (h 1 y (h₁.trans e₁.symm)))
  · exact (h x 1 (e₁.trans h₁.symm)).trans (hslit.symm.trans (h 0 y (h₀.trans e₀.symm)))

end Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankClosedTurnFibre
