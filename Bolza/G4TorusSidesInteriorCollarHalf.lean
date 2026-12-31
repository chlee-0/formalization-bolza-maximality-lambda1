/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4TorusSidesBicollarDescent
import all Bolza.G4TorusSidesBicollarDescent
import Bolza.G4TorusSidesRadialShrink
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4TorusSidesInteriorCollarHalf

open Set Topology
open PaperSkeleton.BersDraft
open CutTopologyCuffCylinder (Radial)
open G4TorusSidesBicollarDescent (exists_core_radius)
open G4TorusSidesRadialShrink (exists_core_fixed_shrink)

private theorem half_interior_of_hit {Y : Type*} [TopologicalSpace Y]
    {A P : Set Y} (hA : IsClosed A)
    (C : Radial × UnitAddCircle → Y) (hC : IsOpenEmbedding C)
    (hcore : range (fun θ : UnitAddCircle => C (CutTopologyCuffCylinder.center, θ)) = P)
    (hfront : frontier A ∩ range C ⊆ P)
    {T : Set (Radial × UnitAddCircle)} (hT : IsPreconnected T)
    (hoff : ∀ v ∈ T, v.1.val ≠ 0) (hvisit : (C '' T ∩ interior A).Nonempty) :
    C '' T ⊆ interior A := by
  have hcover : C '' T ⊆ interior A ∪ Aᶜ := by
    rintro y ⟨v, hv, rfl⟩
    by_cases hi : C v ∈ A
    · refine Or.inl ?_
      by_contra hn
      have hb : C v ∈ frontier A := hA.frontier_eq.symm ▸
        (show C v ∈ A \ interior A from ⟨hi, hn⟩)
      have hp : C v ∈ range (fun θ : UnitAddCircle => C (CutTopologyCuffCylinder.center, θ)) :=
        hcore.symm.subset (hfront ⟨hb, mem_range_self v⟩)
      obtain ⟨θ, hθ⟩ := hp
      have he := congrArg (fun p : Radial × UnitAddCircle => p.1.val) (hC.injective hθ)
      exact hoff v hv he.symm
    · exact Or.inr hi
  exact (hT.image C hC.continuous.continuousOn).subset_left_of_subset_union
    isOpen_interior hA.isOpen_compl (disjoint_compl_right.mono_left interior_subset)
    hcover hvisit

private theorem preconnected_radial_interval {l r : ℝ} (h : Ioo l r ⊆ Radial) :
    IsPreconnected ((Subtype.val : Radial → ℝ) ⁻¹' Ioo l r) := by
  letI intervalPreconnected : PreconnectedSpace (Ioo l r) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  change IsPreconnected {x : Radial | (x : ℝ) ∈ Ioo l r}
  rw [← Set.range_inclusion h]
  exact isPreconnected_range (continuous_inclusion h)

private def reflectRadius : Radial ≃ₜ Radial :=
  (Homeomorph.neg ℝ).subtype (fun x => by
    change (-2 : ℝ) < x ∧ x < 2 ↔ -2 < -x ∧ -x < 2
    constructor <;> rintro ⟨ha, hb⟩ <;> exact ⟨by linarith, by linarith⟩)

private theorem reflect_center :
    reflectRadius CutTopologyCuffCylinder.center = CutTopologyCuffCylinder.center := by
  apply Subtype.ext
  change -(0 : ℝ) = 0
  exact neg_zero

/-- Orient a narrowed bicollar with its positive half inside the
region, when the core is approached through its interior. -/
theorem exists_collar_with_positive_half_inside {Y : Type*} [TopologicalSpace Y]
    {A P U : Set Y} (hA : IsClosed A) (hU : IsOpen U)
    (C : Radial × UnitAddCircle → Y) (hC : IsOpenEmbedding C)
    (hcore : range (fun θ : UnitAddCircle => C (CutTopologyCuffCylinder.center, θ)) = P)
    (hPU : P ⊆ U) (hfront : frontier A ∩ U ⊆ P)
    (hPF : P ⊆ frontier A) (hdense : P ⊆ closure (interior A)) :
    ∃ F : Radial × UnitAddCircle → Y, IsOpenEmbedding F ∧
      range (fun θ : UnitAddCircle => F (CutTopologyCuffCylinder.center, θ)) = P ∧
      ∀ p, 0 < p.1.val → F p ∈ interior A := by
  obtain ⟨r, hr, hr₂, hbound⟩ := exists_core_radius hC.continuous hU (hcore.subset.trans hPU)
  obtain ⟨S, hS, hfix, hrad⟩ := exists_core_fixed_shrink hr hr₂
  letI circleConnected : ConnectedSpace UnitAddCircle :=
    (QuotientAddGroup.mk_surjective :
      Function.Surjective (fun t : ℝ => (t : UnitAddCircle))).connectedSpace (AddCircle.continuous_mk' 1)
  let F := C ∘ S
  have hF : IsOpenEmbedding F := hC.comp hS
  have hcore' : range (fun θ : UnitAddCircle => F (CutTopologyCuffCylinder.center, θ)) = P := by
    change range (fun θ : UnitAddCircle => C (S (CutTopologyCuffCylinder.center, θ))) = P
    simp only [hfix, hcore]
  have hFU : range F ⊆ U := by
    rintro _ ⟨p, rfl⟩
    exact hbound (S p) (hrad p)
  have hfront' : frontier A ∩ range F ⊆ P := fun _ hz => hfront ⟨hz.1, hFU hz.2⟩
  have hbase : F (CutTopologyCuffCylinder.center, (0 : UnitAddCircle)) ∈ P := hcore'.subset (mem_range_self _)
  obtain ⟨z, ⟨v, rfl⟩, hz⟩ := mem_closure_iff.mp (hdense hbase)
    (range F) hF.isOpen_range (mem_range_self _)
  have hv₀ : v.1.val ≠ 0 := by
    intro he
    have hv : v = (CutTopologyCuffCylinder.center, v.2) := Prod.ext (Subtype.ext he) rfl
    have hb : F v ∈ frontier A := hPF (hcore'.subset ⟨v.2, (congrArg F hv).symm⟩)
    exact hb.2 hz
  rcases lt_or_gt_of_ne hv₀ with hn | hp
  · let T := ((Subtype.val : Radial → ℝ) ⁻¹' Ioo (-2) 0) ×ˢ (univ : Set UnitAddCircle)
    have hT : IsPreconnected T := (preconnected_radial_interval (l := -2) (r := 0)
      (fun _ ht => ⟨ht.1, ht.2.trans zero_lt_two⟩)).prod isPreconnected_univ
    have hhalf := half_interior_of_hit hA F hF hcore' hfront' hT
      (fun p hp => (show p.1.val < 0 from hp.1.2).ne)
      ⟨F v, ⟨v, ⟨⟨v.1.property.1, hn⟩, mem_univ _⟩, rfl⟩, hz⟩
    let R := reflectRadius.prodCongr (Homeomorph.refl UnitAddCircle)
    refine ⟨F ∘ R, hF.comp R.isOpenEmbedding, ?_, ?_⟩
    · have hR (θ : UnitAddCircle) :
          R (CutTopologyCuffCylinder.center, θ) = (CutTopologyCuffCylinder.center, θ) := by
        change (reflectRadius CutTopologyCuffCylinder.center, θ) =
          (CutTopologyCuffCylinder.center, θ)
        exact congrArg (fun r : Radial => (r, θ)) reflect_center
      change range (fun θ : UnitAddCircle => F (R (CutTopologyCuffCylinder.center, θ))) = P
      simp only [hR, hcore']
    · intro p hp
      have hneg : (R p).1.val < 0 := by change -p.1.val < 0; exact neg_lt_zero.mpr hp
      exact hhalf ⟨R p, ⟨⟨(R p).1.property.1, hneg⟩, mem_univ _⟩, rfl⟩
  · let T := ((Subtype.val : Radial → ℝ) ⁻¹' Ioo 0 2) ×ˢ (univ : Set UnitAddCircle)
    have hT : IsPreconnected T := (preconnected_radial_interval (l := 0) (r := 2)
      (fun _ ht => ⟨(neg_lt_zero.mpr zero_lt_two).trans ht.1, ht.2⟩)).prod isPreconnected_univ
    have hhalf := half_interior_of_hit hA F hF hcore' hfront' hT
      (fun p hp => (show 0 < p.1.val from hp.1.1).ne')
      ⟨F v, ⟨v, ⟨⟨hp, v.1.property.2⟩, mem_univ _⟩, rfl⟩, hz⟩
    exact ⟨F, hF, hcore', fun p hp => hhalf ⟨p, ⟨⟨hp, p.1.property.2⟩, mem_univ _⟩, rfl⟩⟩

end Bolza.G4TorusSidesInteriorCollarHalf
