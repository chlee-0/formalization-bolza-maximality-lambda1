/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.DoubleAtlasTransition
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Connected.Clopen

@[expose] public section
noncomputable section

namespace Bolza.ThetaFamily.DoubleAtlasFiniteMotion

open scoped UpperHalfPlane MatrixGroups
open Set Topology
open ThinPartUniformizingAction (nativeSL2)
open ThetaFamily.DoubleAtlasTransition

/-- A continuous map on a disk can be described by finitely many positive
motions, each agreeing at the center. On the punctured disk equality for
two different motions is impossible, so one motion gives the whole germ. -/
theorem finite_motion_on_plane {ι : Type*} [Finite ι] (a : ι → SL(2, ℝ))
    {f g : ℂ → ℍ} (hf : Continuous f) (hg : Continuous g) (hinj : Function.Injective f)
    (hcenter : ∀ i, g 0 = nativeSL2 (a i) (f 0))
    (hcover : ∀ z, ∃ i, g z = nativeSL2 (a i) (f z)) :
    ∃ i, ∀ z, g z = nativeSL2 (a i) (f z) := by
  let P := ({0} : Set ℂ)ᶜ
  have hconn : IsPreconnected P :=
    (isConnected_compl_singleton_of_one_lt_rank
      (Complex.rank_real_complex ▸ Nat.one_lt_ofNat) (0 : ℂ)).isPreconnected
  letI puncturedPreconnected : PreconnectedSpace P :=
    isPreconnected_iff_preconnectedSpace.mp hconn
  obtain ⟨i₀, hi₀⟩ := hcover 1
  let A : Set P := {z | g z.val = nativeSL2 (a i₀) (f z.val)}
  let J := {i : ι // nativeSL2 (a i) ≠ nativeSL2 (a i₀)}
  have hdiscrete : Aᶜ = ⋃ i : J, {z : P | g z.val = nativeSL2 (a i.val) (f z.val)} := by
    ext z
    constructor
    · intro hz
      change g z.val ≠ nativeSL2 (a i₀) (f z.val) at hz
      obtain ⟨i, hi⟩ := hcover z.val
      have hne : nativeSL2 (a i) ≠ nativeSL2 (a i₀) := by
        intro he
        exact hz (he ▸ hi)
      exact mem_iUnion.mpr ⟨⟨i, hne⟩, hi⟩
    · intro hz hAz
      obtain ⟨i, hi⟩ := mem_iUnion.mp hz
      have hz₀ : z.val ≠ 0 := z.property
      change g z.val = nativeSL2 (a i.val) (f z.val) at hi
      change g z.val = nativeSL2 (a i₀) (f z.val) at hAz
      exact i.property (positive_agree_two (a i.val) (a i₀)
        (z := f z.val) (w := f 0) (fun he => hz₀ (hinj he))
        (hi.symm.trans hAz) ((hcenter i.val).symm.trans (hcenter i₀)))
  have hclosed : IsClosed A :=
    isClosed_eq (hg.comp continuous_subtypeVal) ((nativeSL2 (a i₀)).continuous.comp
      (hf.comp continuous_subtypeVal))
  have hopen : IsOpen A := by
    have hc : IsClosed Aᶜ := by
      rw [hdiscrete]
      exact isClosed_iUnion_of_finite fun i =>
        isClosed_eq (hg.comp continuous_subtypeVal)
          ((nativeSL2 (a i.val)).continuous.comp (hf.comp continuous_subtypeVal))
    simpa only [compl_compl] using hc.isOpen_compl
  have hA : A = univ := IsClopen.eq_univ ⟨hclosed, hopen⟩
    ⟨⟨1, by change (1 : ℂ) ≠ 0; exact one_ne_zero⟩, hi₀⟩
  refine ⟨i₀, fun z => ?_⟩
  by_cases hz : z = 0
  · subst z
    exact hcenter i₀
  · have hm : (⟨z, hz⟩ : P) ∈ A := by rw [hA]; exact mem_univ _
    exact hm

end Bolza.ThetaFamily.DoubleAtlasFiniteMotion
