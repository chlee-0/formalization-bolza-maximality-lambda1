/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.Incidence
import Mathlib.Logic.Equiv.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticRelabel

open Model Theta Incidence
open MetricPants.ActualCollars

variable {X : GenusTwo} {l : Lengths}

private def relabelPants (D : PantsDecomposition X l) (σ : Equiv.Perm (Fin 3)) :
    PantsDecomposition X (permute l σ) where
  curves i := D.curves (σ i)
  lengths i := D.lengths (σ i)
  disjoint := fun _ _ hij => D.disjoint (fun he => hij (σ.injective he))
  side := D.side
  sides_disjoint := D.sides_disjoint
  openSide := D.openSide
  connectedSide := D.connectedSide
  complement := by
    rw [D.complement]
    apply congrArg (fun U : Set X.val.carrier => Uᶜ)
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨j, hj⟩
      obtain ⟨i, rfl⟩ := σ.surjective j
      exact ⟨i, hj⟩
    · rintro ⟨i, hi⟩
      exact ⟨σ i, hi⟩
  pants := D.pants

private def relabelCollars {D : PantsDecomposition X l} (A : Collars D)
    (σ : Equiv.Perm (Fin 3)) : Collars (relabelPants D σ) where
  deck :=
    { element := fun i => A.deck.element (σ i)
      primitive := fun i => A.deck.primitive (σ i)
      noCrossing := fun i => A.deck.noCrossing (σ i)
      represents := fun i => A.deck.represents (σ i)
      length := fun i => A.deck.length (σ i) }
  axis i := A.axis (σ i)
  width := A.width
  positive := A.positive
  separated i j := A.separated (σ i) (σ j)

private theorem tag_relabel {D : PantsDecomposition X l} (A : Collars D)
    (σ : Equiv.Perm (Fin 3)) (i : Fin 3) (s : Bool) :
    tag (relabelCollars A σ) (i, s) = tag A (σ i, s) :=
  (tag_iff (relabelCollars A σ) (i, s) (tag A (σ i, s))).mpr (tag_spec A (σ i, s))

/-- Reindex the cuffs and their collar axes by `(0 j)`, retaining the
same open sides and the same signed half-collars. -/
theorem relabel_one_mixed (D : PantsDecomposition X l) (A : Collars D) (j : Fin 3)
    (hj : ∀ i, Mixed A i ↔ i = j) :
    ∃ (l' : Lengths) (D' : PantsDecomposition X l') (A' : Collars D'),
      ∀ i, Mixed A' i ↔ i = 0 := by
  let σ := Equiv.swap (0 : Fin 3) j
  refine ⟨permute l σ, relabelPants D σ, relabelCollars A σ, fun i => ?_⟩
  unfold Mixed
  rw [tag_relabel, tag_relabel]
  change Mixed A (σ i) ↔ i = 0
  have hσ : σ 0 = j := Equiv.swap_apply_left 0 j
  rw [hj, ← hσ]
  exact σ.injective.eq_iff

end Bolza.PaperSkeleton.BersDraft.HyperellipticRelabel
