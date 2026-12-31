/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.DoubleAtlasFiniteMotion
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Topology.Homeomorph.Lemmas

@[expose] public section
noncomputable section

namespace Bolza.ThetaFamily.DoubleAtlasOverlapDisk

open scoped UpperHalfPlane MatrixGroups
open Set Metric Topology Filter
open ThinPartUniformizingAction (nativeSL2)
open ThetaFamily.DoubleAtlasFiniteMotion

/-- An open neighborhood in the domain of a half-plane chart contains an
open disk parametrized by the complex plane, with zero at the given point. -/
theorem complex_disk_in {X : Type*} [TopologicalSpace X] {f : X → ℍ}
    (hf : IsOpenEmbedding f) {V : Set X} (hV : IsOpen V) {x : X} (hx : x ∈ V) :
    ∃ e : ℂ → X, IsOpenEmbedding e ∧ e 0 = x ∧ ∀ z, e z ∈ V := by
  let g : X → ℂ := (fun z : ℍ => (z : ℂ)) ∘ f
  have hg : IsOpenEmbedding g := UpperHalfPlane.isOpenEmbedding_coe.comp hf
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp (hg.isOpenMap V hV) (g x) ⟨x, hx, rfl⟩
  let D := ball (g x) r
  have hD : D ⊆ range g := fun _ hz => by
    obtain ⟨y, _, he⟩ := hb hz
    exact ⟨y, he⟩
  let e₀ : (g ⁻¹' D) ≃ₜ D := hg.isEmbedding.homeomorphOfSubsetRange hD
  let u : OpenPartialHomeomorph ℂ ℂ := OpenPartialHomeomorph.univBall (g x) r
  have hsrc : u.source = univ := OpenPartialHomeomorph.univBall_source (g x) r
  have htar : u.target = D := OpenPartialHomeomorph.univBall_target (g x) hr
  let e₁ : ℂ ≃ₜ D := (Homeomorph.Set.univ ℂ).symm.trans
    ((Homeomorph.setCongr hsrc.symm).trans
      (u.toHomeomorphSourceTarget.trans (Homeomorph.setCongr htar)))
  let e : ℂ → X := Subtype.val ∘ e₀.symm ∘ e₁
  have he : IsOpenEmbedding e :=
    (isOpen_ball.preimage hg.continuous).isOpenEmbedding_subtypeVal.comp
      (e₀.symm.isOpenEmbedding.comp e₁.isOpenEmbedding)
  have he_g (z : ℂ) : g (e z) = (e₁ z).val := by
    change g (e₀.symm (e₁ z)).val = (e₁ z).val
    calc
      _ = (e₀ (e₀.symm (e₁ z))).val :=
        (hg.isEmbedding.homeomorphOfSubsetRange_apply_coe hD _).symm
      _ = _ := congrArg Subtype.val (e₀.apply_symm_apply (e₁ z))
  refine ⟨e, he, ?_, ?_⟩
  · apply hg.injective
    rw [he_g]
    change u 0 = g x
    exact OpenPartialHomeomorph.univBall_apply_zero (g x) r
  · intro z
    obtain ⟨y, hy, hgy⟩ := hb (e₁ z).property
    exact hg.injective (hgy.trans (he_g z).symm) ▸ hy

/-- Finite positive coordinate candidates give one positive transition on
a neighborhood. Candidates that disagree at the center are first excluded
by continuity. -/
theorem finite_motion_germ {X ι : Type*} [TopologicalSpace X] [Finite ι]
    {f g : X → ℍ} (hf : IsOpenEmbedding f) (hg : Continuous g)
    (a : ι → SL(2, ℝ)) (h : ∀ z, ∃ i, g z = nativeSL2 (a i) (f z)) (x : X) :
    ∃ b : SL(2, ℝ), ∀ᶠ z in 𝓝 x, g z = nativeSL2 b (f z) := by
  let J := {i : ι // g x ≠ nativeSL2 (a i) (f x)}
  let V : Set X := ⋂ i : J, {z | g z ≠ nativeSL2 (a i.val) (f z)}
  have hV : IsOpen V :=
    isOpen_iInter_of_finite fun i =>
      isOpen_ne_fun hg ((nativeSL2 (a i.val)).continuous.comp hf.continuous)
  have hx : x ∈ V := mem_iInter.mpr fun i => i.property
  obtain ⟨e, he, he₀, heV⟩ := complex_disk_in hf hV hx
  let K := {i : ι // g x = nativeSL2 (a i) (f x)}
  have hcover (z : ℂ) : ∃ i : K, g (e z) = nativeSL2 (a i.val) (f (e z)) := by
    obtain ⟨i, hi⟩ := h (e z)
    have hk : g x = nativeSL2 (a i) (f x) := by
      by_contra hn
      exact (mem_iInter.mp (heV z) (⟨i, hn⟩ : J)) hi
    exact ⟨⟨i, hk⟩, hi⟩
  have hcent (i : K) : (g ∘ e) 0 = nativeSL2 (a i.val) ((f ∘ e) 0) := by
    change g (e 0) = nativeSL2 (a i.val) (f (e 0))
    rw [he₀]
    exact i.property
  obtain ⟨i, hi⟩ := finite_motion_on_plane (fun i : K => a i.val) (hf.continuous.comp he.continuous)
    (hg.comp he.continuous) (hf.injective.comp he.injective) hcent hcover
  refine ⟨a i.val, ?_⟩
  have hnx : x ∈ range e := ⟨0, he₀⟩
  filter_upwards [he.isOpen_range.mem_nhds hnx] with z hz
  obtain ⟨w, rfl⟩ := hz
  exact hi w

end Bolza.ThetaFamily.DoubleAtlasOverlapDisk
