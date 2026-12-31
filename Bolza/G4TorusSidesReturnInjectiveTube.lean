/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4TorusSidesReturnRegion
public import Bolza.G4TorusSidesPeriodicBankProjection
import all Bolza.G4TorusSidesEmptyRegionProjection
import Bolza.G4AmbientBridgeDescent
import Bolza.G4PushOffTube

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4TorusSidesReturnInjectiveTube

open Set Topology TauCeti
open G4TorusSidesReturnRegion G4TorusSidesPeriodicBankProjection
open G4TorusSidesEmptyRegionProjection (injective_on_marked_boundary)
open G4AmbientBridgeDescent (injOn_of_boundary_separation)
open G4PushOffTube (exists_relative_injective_tube)

variable {ι κ : Type*} {L : ι → C(ℝ, ℂ)} {M : κ → C(ℝ, ℂ)}

/-- With distinct native corners and both exact marks, the whole
return region embeds under projection, with an open injective
enlargement available around it. -/
theorem exists_injective_return_tube {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    (D : ReturnRegion L M) (hiL : ∀ i, Function.Injective (L i))
    (hiM : ∀ i, Function.Injective (M i)) {f : ℂ → Y}
    (hf : Continuous f) (ho : IsOpenMap f)
    (hloc : ∀ z : ℂ, ∃ U : Set ℂ, IsOpen U ∧ z ∈ U ∧ InjOn f U)
    {P K : Set Y}
    (hP : f ⁻¹' P ∩ D.region = L D.i '' uIcc D.s D.t)
    (hK : f ⁻¹' K ∩ D.region = M D.j '' uIcc D.u D.v)
    (hpL : Function.Periodic (f ∘ L D.i) 1) (hpM : Function.Periodic (f ∘ M D.j) 1)
    (hiLp : InjOn (f ∘ L D.i) (Ico (0 : ℝ) 1)) (hiMp : InjOn (f ∘ M D.j) (Ico (0 : ℝ) 1))
    (hne : f (L D.i D.s) ≠ f (L D.i D.t)) :
    ∃ U : Set ℂ, IsOpen U ∧ D.region ⊆ U ∧ InjOn f U := by
  obtain ⟨hA, hfront, _⟩ := D.region_properties hiL hiM
  let A₀ := L D.i '' uIcc D.s D.t
  let A₁ := M D.j '' uIcc D.u D.v
  have h₀ : A₀ ⊆ D.region := hP.symm.subset.trans inter_subset_right
  have h₁ : A₁ ⊆ D.region := hK.symm.subset.trans inter_subset_right
  have hs₀ : L D.i D.s ∈ A₀ := ⟨D.s, left_mem_uIcc, rfl⟩
  have ht₀ : L D.i D.t ∈ A₀ := ⟨D.t, right_mem_uIcc, rfl⟩
  have hs₁ : L D.i D.s ∈ A₁ := ⟨D.u, left_mem_uIcc, D.start.symm⟩
  have ht₁ : L D.i D.t ∈ A₁ := ⟨D.v, right_mem_uIcc, D.finish.symm⟩
  have hmeet : A₁ ∩ A₀ = {L D.i D.s, L D.i D.t} := (inter_comm A₁ A₀).trans D.meet
  have hi₀ : InjOn f A₀ := injective_on_return_bank f (L D.i) (hiL _) hpL hiLp
    hK hs₁ ht₁ h₀ hmeet.subset hne
  have hne' : f (M D.j D.u) ≠ f (M D.j D.v) := by
    rwa [← D.start, ← D.finish]
  have hmeet' := D.meet
  rw [D.start, D.finish] at hmeet'
  have hi₁ : InjOn f A₁ := injective_on_return_bank f (M D.j) (hiM _) hpM hiMp
    hP (D.start ▸ hs₀) (D.finish ▸ ht₀) h₁ hmeet'.subset hne'
  have hib : InjOn f (frontier D.region) := by
    rw [hfront]
    exact injective_on_marked_boundary h₀ h₁ hP hK hi₀ hi₁
  have hgap : Disjoint (f '' interior D.region) (f '' frontier D.region) := by
    apply disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
    have hxb : x ∈ D.rim := (hfront.subset hy).elim
      (fun h => by
        have hyP : f y ∈ P := (hP.symm.subset h).1
        have hxP : f x ∈ P := he ▸ hyP
        exact Or.inl (hP.subset ⟨hxP, interior_subset hx⟩))
      (fun h => by
        have hyK : f y ∈ K := (hK.symm.subset h).1
        have hxK : f x ∈ K := he ▸ hyK
        exact Or.inr (hK.subset ⟨hxK, interior_subset hx⟩))
    exact (hfront.symm.subset hxb).2 hx
  have hJ := D.jordan hiL hiM
  have hc : IsPreconnected D.region := by
    change IsPreconnected (filledHull D.rim)
    rw [← hJ.closure_filledHull_sdiff]
    exact hJ.isConnected_filledHull_sdiff.isPreconnected.closure
  have hi := injOn_of_boundary_separation hf ho hA hc
    ⟨L D.i D.s, hfront.symm.subset (Or.inl hs₀)⟩ (fun z _ => hloc z) hib hgap
  obtain ⟨U, hU, hsub, hiU⟩ := exists_relative_injective_tube (S := univ) hf hA hi
    (fun z _ => by
      obtain ⟨V, hV, hzV, hiV⟩ := hloc z
      exact ⟨V, hV.mem_nhds hzV, hiV.mono inter_subset_left⟩)
  exact ⟨U, hU, hsub, by simpa only [inter_univ] using hiU⟩

end Bolza.G4TorusSidesReturnInjectiveTube
