/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4AmbientBridgeCylinder
import Bolza.G4AmbientBridgeDescent

@[expose] public section
set_option autoImplicit false

namespace Bolza.G4TorusSidesEmptyRegionProjection

open Set Topology PaperSkeleton.Model PaperSkeleton.ClosedGeodesics
open G4AmbientBridgeCylinder

private theorem injective_on_marked_boundary {Y Z : Type*} {f : Y → Z}
    {A P K : Set Y} {L M : Set Z}
    (hPA : P ⊆ A) (hKA : K ⊆ A)
    (hP : f ⁻¹' L ∩ A = P) (hK : f ⁻¹' M ∩ A = K)
    (hiP : InjOn f P) (hiK : InjOn f K) : InjOn f (P ∪ K) := by
  intro x hx y hy he
  rcases hx with hx | hx
  · have hxf : f x ∈ L := (hP.symm.subset hx).1
    have hyA := hy.elim (fun h => hPA h) (fun h => hKA h)
    have hyf : f y ∈ L := he ▸ hxf
    have hyP : y ∈ P := hP.subset ⟨hyf, hyA⟩
    exact hiP hx hyP he
  · have hxf : f x ∈ M := (hK.symm.subset hx).1
    have hyA := hy.elim (fun h => hPA h) (fun h => hKA h)
    have hyf : f y ∈ M := he ▸ hxf
    have hyK : y ∈ K := hK.subset ⟨hyf, hyA⟩
    exact hiK hx hyK he

/-- For a compact region with empty interior trace marks, injectivity
on each marked boundary arc suffices for injectivity of the whole
projection. The marks are read from the full native preimages. -/
theorem injOn_region_of_full_boundary_marks {X : Surface} {g : X.group} (a : AxisData X g)
    {A P K : Set Cylinder} {L M : Set X.carrier}
    (hA : IsCompact A) (hconn : IsPreconnected A) (hne : (frontier A).Nonempty)
    (hfront : frontier A = P ∪ K)
    (hP : cylinderProjection a ⁻¹' L ∩ A = P) (hK : cylinderProjection a ⁻¹' M ∩ A = K)
    (hiP : InjOn (cylinderProjection a) P) (hiK : InjOn (cylinderProjection a) K) :
    InjOn (cylinderProjection a) A := by
  let f := cylinderProjection a
  have hPA : P ⊆ A := (hP.symm.subset).trans inter_subset_right
  have hKA : K ⊆ A := (hK.symm.subset).trans inter_subset_right
  have hb : InjOn f (frontier A) := by
    rw [hfront]
    exact injective_on_marked_boundary hPA hKA hP hK hiP hiK
  have hborder : f '' frontier A ⊆ L ∪ M := by
    rintro _ ⟨z, hz, rfl⟩
    rw [hfront] at hz
    exact hz.elim (fun h => Or.inl (hP.symm.subset h).1) (fun h => Or.inr (hK.symm.subset h).1)
  have hd : Disjoint (f '' interior A) (f '' frontier A) := by
    apply disjoint_left.mpr
    rintro _ ⟨z, hz, rfl⟩ hzb
    have he : z ∈ P ∪ K := (hborder hzb).elim
      (fun h => Or.inl (hP.subset ⟨h, interior_subset hz⟩))
      (fun h => Or.inr (hK.subset ⟨h, interior_subset hz⟩))
    have hf : z ∈ frontier A := hfront.symm.subset he
    exact hf.2 hz
  exact G4AmbientBridgeDescent.injOn_of_boundary_separation
    (cylinderProjection_continuous a) (cylinderProjection_open a) hA hconn hne
    (fun z _ => cylinderProjection_locally_injective a z) hb hd

end Bolza.G4TorusSidesEmptyRegionProjection
