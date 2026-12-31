/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.DoubleAtlasTransition
import Mathlib.Topology.Connected.Clopen

@[expose] public section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledGeomMotionGerms

open scoped UpperHalfPlane MatrixGroups
open Filter Set Topology
open ThinPartUniformizingAction (nativeSL2)
open ThetaFamily.DoubleAtlasTransition (positive_agree_two)

private theorem positive_motion_of_same_germ {T : Type*} [TopologicalSpace T]
    [ConnectedSpace T] [T1Space T] [Nontrivial T] {f : T → ℍ}
    (hf : Function.Injective f) {a b : SL(2, ℝ)} {x : T}
    (h : ∀ᶠ y in 𝓝 x, nativeSL2 a (f y) = nativeSL2 b (f y)) :
    nativeSL2 a = nativeSL2 b := by
  obtain ⟨U, hU, ho, hx⟩ := eventually_nhds_iff.mp h
  obtain ⟨y, hy, hne⟩ : ∃ y ∈ U, y ≠ x := by
    by_contra! hn
    have he : U = {x} := Subset.antisymm (fun y hy => mem_singleton_iff.mpr (hn y hy))
      (singleton_subset_iff.mpr hx)
    have hall : ({x} : Set T) = univ :=
      IsClopen.eq_univ ⟨isClosed_singleton, he ▸ ho⟩ ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := exists_ne x
    exact hy (mem_singleton_iff.mp (hall.symm ▸ mem_univ y))
  exact positive_agree_two a b (fun he => hne (hf he)) (hU y hy) (hU x hx)

/-- A locally specified positive motion of an injectively parametrized
connected piece is one motion on the whole piece. -/
theorem exists_global_positive_motion {T : Type*} [TopologicalSpace T]
    [ConnectedSpace T] [T1Space T] [Nontrivial T] {f g : T → ℍ}
    (hf : Function.Injective f) (x : T)
    (hm : ∀ p : T, ∃ a : SL(2, ℝ), ∀ᶠ q in 𝓝 p, g q = nativeSL2 a (f q)) :
    ∃ a : SL(2, ℝ), ∀ p : T, g p = nativeSL2 a (f p) := by
  obtain ⟨a, ha⟩ := hm x
  let A : Set T := {p | ∀ᶠ q in 𝓝 p, g q = nativeSL2 a (f q)}
  have hopen : IsOpen A := by
    apply isOpen_iff_mem_nhds.mpr
    intro p hp
    obtain ⟨U, hU, ho, hpu⟩ := eventually_nhds_iff.mp hp
    refine Filter.mem_of_superset (ho.mem_nhds hpu) fun q hq => ?_
    have hnear : ∀ᶠ w in 𝓝 q, w ∈ U := ho.mem_nhds hq
    exact hnear.mono fun w hw => hU w hw
  have hcompl : IsOpen Aᶜ := by
    apply isOpen_iff_mem_nhds.mpr
    intro p hp
    obtain ⟨b, hb⟩ := hm p
    obtain ⟨U, hU, ho, hpu⟩ := eventually_nhds_iff.mp hb
    refine Filter.mem_of_superset (ho.mem_nhds hpu) fun q hqu hqa => ?_
    have hqa' : ∀ᶠ y in 𝓝 q, g y = nativeSL2 a (f y) := hqa
    have hnear : ∀ᶠ y in 𝓝 q, y ∈ U := ho.mem_nhds hqu
    have hqb : ∀ᶠ y in 𝓝 q, g y = nativeSL2 b (f y) :=
      hnear.mono fun y hy => hU y hy
    have he : nativeSL2 a = nativeSL2 b :=
      positive_motion_of_same_germ hf ((hqa'.and hqb).mono fun _ hh => hh.1.symm.trans hh.2)
    apply hp
    change ∀ᶠ y in 𝓝 p, g y = nativeSL2 a (f y)
    rw [he]
    exact hb
  have hfull : A = univ := IsClopen.eq_univ ⟨isOpen_compl_iff.mp hcompl, hopen⟩ ⟨x, ha⟩
  refine ⟨a, fun p => ?_⟩
  have hp : p ∈ A := hfull.symm ▸ mem_univ p
  have he : ∀ᶠ q in 𝓝 p, g q = nativeSL2 a (f q) := hp
  exact he.self_of_nhds

end Bolza.TorusTwoHoledGeomMotionGerms
