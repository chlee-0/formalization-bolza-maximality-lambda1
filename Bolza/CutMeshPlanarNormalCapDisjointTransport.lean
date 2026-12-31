/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalLocalCapTransport
import Mathlib.Data.Fintype.EquivFin

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalCapDisjointTransport

open Set Topology
open CutMeshPlanarNormalLocalCapTransport

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem image_eq_of_fixed (E : V ≃ₜ V) {S : Set V} (h : ∀ x ∈ S, E x = x) :
    E '' S = S := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    rwa [h y hy]
  · intro hx
    exact ⟨x, hx, h x hx⟩

/-- Transport finitely many compact convex caps in pairwise disjoint
supports. Both the source cap and the target cap lie in the support
interior and have a common interior point. -/
theorem exists_disjoint_supported_cap_transport {ι : Type*} [Finite ι]
    (S T U : ι → Set V) (c : ι → V)
    (hdis : Pairwise (fun i j => Disjoint (U i) (U j)))
    (hcS : ∀ i, IsCompact (S i)) (hcT : ∀ i, IsCompact (T i)) (hcU : ∀ i, IsCompact (U i))
    (hvS : ∀ i, Convex ℝ (S i)) (hvT : ∀ i, Convex ℝ (T i)) (hvU : ∀ i, Convex ℝ (U i))
    (hiS : ∀ i, c i ∈ interior (S i)) (hiT : ∀ i, c i ∈ interior (T i))
    (hsS : ∀ i, S i ⊆ interior (U i)) (hsT : ∀ i, T i ⊆ interior (U i)) :
    ∃ E : V ≃ₜ V, ∀ i, E '' S i = T i := by
  classical
  letI capFintype : Fintype ι := Fintype.ofFinite ι
  have hlocal (i : ι) : ∃ E : V ≃ₜ V, E '' S i = T i ∧ ∀ x ∉ interior (U i), E x = x :=
    exists_supported_cap_transport (hcS i) (hcT i) (hcU i) (hvS i) (hvT i) (hvU i)
      (hiS i) (hiT i) (hsS i) (hsT i)
  choose E hE hfix using hlocal
  have hstable (i j : ι) (hij : i ≠ j) (A : Set V) (hA : A ⊆ U j) : E i '' A = A := by
    apply image_eq_of_fixed
    intro x hx
    exact hfix i x (fun hui => (Set.disjoint_left.mp (hdis hij)) (interior_subset hui) (hA hx))
  have hfinite (I : Finset ι) :
      ∃ F : V ≃ₜ V, ∀ i, F '' S i = if i ∈ I then T i else S i := by
    induction I using Finset.induction_on with
    | empty =>
        exact ⟨Homeomorph.refl V, fun i => by simp⟩
    | @insert j I hj ih =>
        obtain ⟨F, hF⟩ := ih
        refine ⟨F.trans (E j), fun i => ?_⟩
        change (E j ∘ F) '' S i = _
        rw [image_comp, hF]
        by_cases he : i = j
        · subst i
          rw [if_neg hj, if_pos (Finset.mem_insert_self _ _), hE]
        · have hjne : j ≠ i := Ne.symm he
          by_cases hi : i ∈ I
          · rw [if_pos hi, if_pos (Finset.mem_insert_of_mem hi)]
            exact hstable j i hjne (T i) ((hsT i).trans interior_subset)
          · have hin : i ∉ insert j I := fun h => (Finset.mem_insert.mp h).elim he hi
            rw [if_neg hi, if_neg hin]
            exact hstable j i hjne (S i) ((hsS i).trans interior_subset)
  obtain ⟨F, hF⟩ := hfinite Finset.univ
  exact ⟨F, fun i => by simpa using hF i⟩

end Bolza.CutMeshPlanarNormalCapDisjointTransport
