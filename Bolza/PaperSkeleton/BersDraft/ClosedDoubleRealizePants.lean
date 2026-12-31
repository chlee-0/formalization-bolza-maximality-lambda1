/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.Theta
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.ClosedDoubleRealizePants

open Set Topology Model Theta
open Bolza.ThinPartFermi (Plane)

-- Copied from the private lemma in BersDraft.ModelPantsInterior.
private theorem interior_closure_eq_of_common_frontier {X : Type} [TopologicalSpace X]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V)
    (hfrontier : frontier U = frontier V) : interior (closure U) = U := by
  apply subset_antisymm _ hU.subset_interior_closure
  intro x hx
  by_contra hxU
  have hxFrontier : x ∈ frontier U := by
    rw [frontier, hU.interior_eq]
    exact ⟨interior_subset hx, hxU⟩
  have hxV : x ∈ closure V := by
    rw [hfrontier, frontier] at hxFrontier
    exact hxFrontier.1
  obtain ⟨y, hyInterior, hyV⟩ :=
    mem_closure_iff.mp hxV (interior (closure U)) isOpen_interior hx
  obtain ⟨z, hzV, hzU⟩ := mem_closure_iff.mp (interior_subset hyInterior) V hV hyV
  exact disjoint_left.mp hUV hzU hzV

-- Copied from the private definition in BersDraft.ModelPantsOpen.
private def restrictToInteriors {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (e : A ≃ₜ B)
    (h : ∀ x : A, (e x : Y) ∈ interior B ↔ (x : X) ∈ interior A) :
    interior A ≃ₜ interior B where
  toFun x := ⟨e (inclusion interior_subset x), (h _).mpr x.property⟩
  invFun y := ⟨e.symm (inclusion interior_subset y), (h _).mp (by
    rw [e.apply_symm_apply]
    exact y.property)⟩
  left_inv x := Subtype.ext
    (congrArg (fun z : A => z.val) (e.symm_apply_apply (inclusion interior_subset x)))
  right_inv y := Subtype.ext
    (congrArg (fun z : B => z.val) (e.apply_symm_apply (inclusion interior_subset y)))
  continuous_toFun := (continuous_subtypeVal.comp
    (e.continuous.comp (continuous_inclusion interior_subset))).subtype_mk _
  continuous_invFun := (continuous_subtypeVal.comp
    (e.symm.continuous.comp (continuous_inclusion interior_subset))).subtype_mk _

/-- The supplied closure homeomorphism identifies the open side with the pants interior. -/
theorem side_open_pants {X : GenusTwo} {l : Lengths}
    (d : ThetaDecomposition X l) (b : Bool) :
    Nonempty (d.cut.side b ≃ₜ interior pantsRegion) := by
  have hi : interior (closure (d.cut.side b)) = d.cut.side b := by
    cases b
    · exact interior_closure_eq_of_common_frontier (d.cut.openSide false)
        (d.cut.openSide true) d.cut.sides_disjoint
        ((d.cut.boundsEachSide false).trans (d.cut.boundsEachSide true).symm)
    · exact interior_closure_eq_of_common_frontier (d.cut.openSide true)
        (d.cut.openSide false) d.cut.sides_disjoint.symm
        ((d.cut.boundsEachSide true).trans (d.cut.boundsEachSide false).symm)
  obtain ⟨e⟩ := d.pants b
  rw [← hi]
  exact ⟨restrictToInteriors e (e.coe_apply_mem_interior_iff (E := Plane) (F := Plane) rfl)⟩

private def cuffIndex {X : GenusTwo} {l : Lengths} (d : ThetaDecomposition X l) :
    Fin 3 ≃ Fin d.cut.count where
  toFun i := i.cast d.three.symm
  invFun i := i.cast d.three
  left_inv _ := Fin.ext rfl
  right_inv _ := Fin.ext rfl

private theorem cuff_union {X : GenusTwo} {l : Lengths} (d : ThetaDecomposition X l) :
    (⋃ i : Fin 3, range (d.cut.curves (i.cast d.three.symm)).path) =
      ⋃ i, range (d.cut.curves i).path :=
  (cuffIndex d).surjective.iUnion_comp (fun i => range (d.cut.curves i).path)

/-- Keep the same labelled cuffs and open sides of the theta cut. -/
def pantsDecomposition {X : GenusTwo} {l : Lengths} (d : ThetaDecomposition X l) :
    PantsDecomposition X l where
  curves i := d.cut.curves (i.cast d.three.symm)
  lengths := d.lengths
  disjoint := by
    intro i j hij
    exact d.cut.disjoint ((cuffIndex d).injective.ne hij)
  side := d.cut.side
  sides_disjoint := d.cut.sides_disjoint
  openSide := d.cut.openSide
  connectedSide := d.cut.connectedSide
  complement := by
    rw [cuff_union d]
    exact d.cut.complement
  pants := side_open_pants d

/-- Both open sides still have the entire labelled cut as their frontier. -/
theorem pants_frontier {X : GenusTwo} {l : Lengths}
    (d : ThetaDecomposition X l) (b : Bool) :
    frontier ((pantsDecomposition d).side b) =
      ⋃ i, range ((pantsDecomposition d).curves i).path := by
  change frontier (d.cut.side b) = ⋃ i : Fin 3, range (d.cut.curves (i.cast d.three.symm)).path
  rw [cuff_union d]
  exact d.cut.boundsEachSide b

end Bolza.PaperSkeleton.BersDraft.ClosedDoubleRealizePants
