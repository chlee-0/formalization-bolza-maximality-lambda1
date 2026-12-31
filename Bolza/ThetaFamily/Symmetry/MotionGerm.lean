/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.Symmetry.RadialDistance
import Bolza.ThetaFamily.Symmetry.BisectorRigidity
import Mathlib.Topology.GDelta.Basic

@[expose] public section

namespace Bolza.ThetaFamily.Symmetry.MotionGerm

open scoped UpperHalfPlane
open Filter Set Topology
open ThetaFamily.Symmetry.RadialDistance (exists_local_dist_le)
open ThetaFamily.Symmetry.BisectorRigidity (eq_of_dist_eq_on_open)

private theorem exists_open_agreement {X ι : Type*} [TopologicalSpace X] [Finite ι]
    {f g : X → ℍ} (hf : Continuous f) (hg : Continuous g)
    (M : ι → ℍ ≃ᵢ ℍ) (hM : ∀ x, ∃ i, g x = M i (f x)) (x : X) :
    ∃ i, ∃ W : Set X, IsOpen W ∧ W.Nonempty ∧ ∀ z ∈ W, g z = M i (f z) := by
  let S (i : ι) : Set X := {z | g z = M i (f z)}
  have hc (i : ι) : IsClosed (S i) := isClosed_eq hg ((M i).continuous.comp hf)
  have hcover : ⋃ i, S i = univ :=
    eq_univ_of_forall fun z => mem_iUnion.mpr (hM z)
  have hnonempty : ∃ i, (interior (S i)).Nonempty := by
    by_contra hn
    have he (i : ι) : interior (S i) = ∅ :=
      not_nonempty_iff_eq_empty.mp fun hi => hn ⟨i, hi⟩
    have hnd : IsNowhereDense (⋃ i, S i) := IsNowhereDense.iUnion fun i =>
      (hc i).isNowhereDense_iff.mpr (he i)
    rw [hcover] at hnd
    change interior (closure (univ : Set X)) = ∅ at hnd
    rw [closure_univ, interior_univ] at hnd
    have hz : x ∈ (∅ : Set X) := by
      rw [← hnd]
      exact mem_univ x
    exact (notMem_empty x) hz
  obtain ⟨i, hi⟩ := hnonempty
  exact ⟨i, interior (S i), isOpen_interior, hi, fun _ hz => interior_subset hz⟩

private theorem exists_local_dist_eq {X ι : Type*} [TopologicalSpace X] [Finite ι]
    {f g : X → ℍ} (hf : IsOpenEmbedding f) (hg : IsOpenEmbedding g)
    (M : ι → ℍ ≃ᵢ ℍ) (hM : ∀ x, ∃ i, g x = M i (f x)) (x : X) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∀ p ∈ U, ∀ q ∈ U, dist (g p) (g q) = dist (f p) (f q) := by
  obtain ⟨V, hV, hxV, hle⟩ := exists_local_dist_le hf hg.continuous M hM x
  have hs (z : X) : ∃ i, f z = (M i).symm (g z) := by
    obtain ⟨i, hi⟩ := hM z
    exact ⟨i, by rw [hi, (M i).symm_apply_apply]⟩
  obtain ⟨W, hW, hxW, hge⟩ :=
    exists_local_dist_le hg hf.continuous (fun i => (M i).symm) hs x
  exact ⟨V ∩ W, hV.inter hW, ⟨hxV, hxW⟩,
    fun p hp q hq => le_antisymm (hle p hp.1 q hq.1) (hge p hp.2 q hq.2)⟩

/-- Finitely many ambient candidates and open chart embeddings give one
actual isometry germ. The argument admits either orientation. -/
theorem finite_isometry_germ {X ι : Type*} [TopologicalSpace X] [Finite ι]
    {f g : X → ℍ} (hf : IsOpenEmbedding f) (hg : IsOpenEmbedding g)
    (M : ι → ℍ ≃ᵢ ℍ) (hM : ∀ x, ∃ i, g x = M i (f x)) (x : X) :
    ∃ i, ∀ᶠ y in 𝓝 x, g y = M i (f y) := by
  obtain ⟨U, hU, hx, hd⟩ := exists_local_dist_eq hf hg M hM x
  let inclusion : U → X := Subtype.val
  have hj : IsOpenEmbedding inclusion := hU.isOpenEmbedding_subtypeVal
  obtain ⟨i, W, hW, hnW, he⟩ := exists_open_agreement (hf.continuous.comp hj.continuous)
    (hg.continuous.comp hj.continuous) M (fun z : U => hM z.val) (⟨x, hx⟩ : U)
  let k : U → ℍ := fun z => M i (f z.val)
  have hk : IsOpenEmbedding k :=
    (M i).toHomeomorph.isOpenEmbedding.comp (hf.comp hj)
  refine ⟨i, ?_⟩
  filter_upwards [hU.mem_nhds hx] with y hy
  apply eq_of_dist_eq_on_open (hk.isOpenMap W hW) (hnW.image k)
  rintro _ ⟨z, hz, rfl⟩
  calc
    dist (k z) (g y) = dist (g z.val) (g y) :=
      congrArg (fun p => dist p (g y)) (he z hz).symm
    _ = dist (f z.val) (f y) := hd _ z.property _ hy
    _ = dist (k z) (M i (f y)) := ((M i).dist_eq _ _).symm

end Bolza.ThetaFamily.Symmetry.MotionGerm
