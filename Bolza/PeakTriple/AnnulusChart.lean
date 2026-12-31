/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Topology.UnitInterval
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.Piecewise

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PeakTriple.AnnulusChart

open Set Topology

/-- The two closed rectangles cut by the meridians at zero and a half
period, with those meridians included in both rectangles. -/
def cylinderSector (b : Bool) : Set (UnitAddCircle × unitInterval) :=
  ((fun x : ℝ => (x : UnitAddCircle)) '' (if b then Icc (1 / 2) 1 else Icc 0 (1 / 2))) ×ˢ univ

private theorem cylinderSector_closed (b : Bool) : IsClosed (cylinderSector b) := by
  have h (s : Set ℝ) (hs : IsCompact s) :
      IsClosed (((fun x : ℝ => (x : UnitAddCircle)) '' s) ×ˢ (univ : Set unitInterval)) :=
    (hs.image (AddCircle.continuous_mk' (1 : ℝ))).isClosed.prod isClosed_univ
  cases b
  · exact h _ (isCompact_Icc (a := (0 : ℝ)) (b := 1 / 2))
  · exact h _ (isCompact_Icc (a := (1 / 2 : ℝ)) (b := 1))

private theorem cylinderSector_cover : (⋃ b, cylinderSector b) = univ := by
  apply eq_univ_of_forall
  intro p
  let x := AddCircle.equivIco (1 : ℝ) 0 p.1
  have hx : (x.val : UnitAddCircle) = p.1 := AddCircle.coe_equivIco
  by_cases hs : x.val ≤ 1 / 2
  · exact mem_iUnion.mpr ⟨false, ⟨⟨x.val, ⟨x.property.1, hs⟩, hx⟩, mem_univ _⟩⟩
  · exact mem_iUnion.mpr ⟨true,
      ⟨⟨x.val, ⟨(lt_of_not_ge hs).le, by simpa only [zero_add] using x.property.2.le⟩, hx⟩,
        mem_univ _⟩⟩

private def paste {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {U : Bool → Set Y} {V : Bool → Set Z} (E : ∀ b, U b ≃ₜ V b)
    (x : ↥(⋃ b, U b)) : ↥(⋃ b, V b) :=
  let hw := mem_iUnion.mp x.property
  ⟨(E hw.choose ⟨x.val, hw.choose_spec⟩).val,
    mem_iUnion.mpr ⟨hw.choose, (E hw.choose ⟨x.val, hw.choose_spec⟩).property⟩⟩

private theorem paste_eq {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {U : Bool → Set Y} {V : Bool → Set Z} (E : ∀ b, U b ≃ₜ V b)
    (he : ∀ i j y (hi : y ∈ U i) (hj : y ∈ U j), (E i ⟨y, hi⟩).val = (E j ⟨y, hj⟩).val)
    (x : ↥(⋃ b, U b)) (i : Bool) (hx : x.val ∈ U i) :
    (paste E x).val = (E i ⟨x.val, hx⟩).val :=
  he _ _ _ (mem_iUnion.mp x.property).choose_spec hx

private theorem paste_continuous {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {U : Bool → Set Y} {V : Bool → Set Z} (E : ∀ b, U b ≃ₜ V b)
    (hU : ∀ b, IsClosed (U b))
    (he : ∀ i j y (hi : y ∈ U i) (hj : y ∈ U j), (E i ⟨y, hi⟩).val = (E j ⟨y, hj⟩).val) :
    Continuous (paste E) := by
  let W (i : Bool) := (Subtype.val : ↥(⋃ b, U b) → Y) ⁻¹' U i
  have hcov : (⋃ i, W i) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨i, hi⟩ : ∃ i : Bool, x.val ∈ U i := mem_iUnion.mp x.property
    exact mem_iUnion.mpr ⟨i, hi⟩
  have hc : ContinuousOn (fun x => (paste E x).val) (⋃ i, W i) := by
    apply (locallyFinite_of_finite W).continuousOn_iUnion
      (fun i => (hU i).preimage continuous_subtypeVal)
    intro i
    apply continuousOn_iff_continuous_restrict.mpr
    have hg : Continuous (fun x : W i => (E i ⟨x.val.val, x.property⟩).val) :=
      continuous_subtypeVal.comp ((E i).continuous.comp
        ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _))
    exact hg.congr (fun x => (paste_eq E he x.val i x.property).symm)
  rw [hcov] at hc
  exact (continuousOn_univ.mp hc).subtype_mk _

private theorem paste_left_inv {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {U : Bool → Set Y} {V : Bool → Set Z} (E : ∀ b, U b ≃ₜ V b)
    (he : ∀ i j y (hi : y ∈ U i) (hj : y ∈ U j), (E i ⟨y, hi⟩).val = (E j ⟨y, hj⟩).val)
    (hb : ∀ i j z (hi : z ∈ V i) (hj : z ∈ V j),
      ((E i).symm ⟨z, hi⟩).val = ((E j).symm ⟨z, hj⟩).val) :
    Function.LeftInverse (paste (fun i => (E i).symm)) (paste E) := by
  intro x
  obtain ⟨i, hi⟩ := mem_iUnion.mp x.property
  have heq := paste_eq E he x i hi
  have hmem : (paste E x).val ∈ V i := by rw [heq]; exact (E i ⟨x.val, hi⟩).property
  apply Subtype.ext
  refine (paste_eq (fun j => (E j).symm) hb _ i hmem).trans ?_
  have hsub : (⟨(paste E x).val, hmem⟩ : V i) = E i ⟨x.val, hi⟩ := Subtype.ext heq
  rw [hsub, (E i).symm_apply_apply]

end Bolza.PeakTriple.AnnulusChart
