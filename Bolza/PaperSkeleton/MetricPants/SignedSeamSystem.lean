/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.ProjectedSeamDisjoint

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.SignedSeamSystem

open Set Topology Model Theta
open MetricPants.ActualCollars MetricPants.LiftedSides MetricPants.CutPieceCover MetricPants.CutArcLift
open MetricPants.SeamLiftData MetricPants.ProjectedSeamDisjoint
open scoped UpperHalfPlane

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {A : Collars D} {b : Bool} {z : ℍ}

private theorem range_reverse {Y : Type*} (f : unitInterval → Y) :
    range (f ∘ unitInterval.symm) = range f := by
  ext y
  constructor
  · rintro ⟨t, rfl⟩
    exact mem_range_self (unitInterval.symm t)
  · rintro ⟨t, rfl⟩
    exact ⟨unitInterval.symm t, congrArg f (unitInterval.symm_symm t)⟩

theorem successive_projected_seams_disjoint (hz : X.val.projection z ∈ D.side b)
    (q : Fin 3 ≃ Adjacent A b) (S : Fin 3 → SeamLift A b z)
    (hs : ∀ i, cuffLabel hz (S i).startAxis = q i)
    (he : ∀ i, cuffLabel hz (S i).endAxis = q (i + 1))
    (hinj : ∀ i, Function.Injective (projectedReference (S i)))
    (hd : Pairwise fun i j => Disjoint (range (projectedReference (S i))) (range (projectedReference (S j))))
    (i : Fin 3) : Disjoint (range (projectedSegment (S i))) (range (projectedSegment (S (i + 1)))) := by
  have h₀ : i ≠ i + 1 := fun h => (by decide +kernel : (0 : Fin 3) ≠ 1)
    (add_left_cancel ((add_zero i).trans h))
  have h₁ : i + 1 ≠ i + 1 + 1 := fun h => (by decide +kernel : (0 : Fin 3) ≠ 1)
    (add_left_cancel ((add_zero (i + 1)).trans h))
  have h₂ : i ≠ i + 1 + 1 := fun h => (by decide +kernel : (0 : Fin 3) ≠ 1 + 1)
    (add_left_cancel ((add_zero i).trans (h.trans (add_assoc i 1 1))))
  have href : range (projectedReference (S i).reverse) = range (projectedReference (S i)) :=
    range_reverse (projectedReference (S i))
  have hseg : range (projectedSegment (S i).reverse) = range (projectedSegment (S i)) :=
    range_reverse (projectedSegment (S i))
  have h := projected_seams_disjoint hz (S i).reverse (S (i + 1))
    (q₀ := q (i + 1)) (q₁ := q i) (q₂ := q (i + 1 + 1))
    (fun h => h₀ (q.injective h).symm) (fun h => h₁ (q.injective h)) (fun h => h₂ (q.injective h))
    (he i) (hs i) (hs (i + 1)) (he (i + 1))
    ((hinj i).comp unitInterval.symm_involutive.injective) (hinj (i + 1)) (href.symm ▸ hd h₀)
  rwa [hseg] at h

/-- Straighten a cyclic system of three disjoint proper reference arcs
with the signed cuff labels preserved. The resulting three projected
perpendiculars remain embedded and pairwise disjoint. -/
theorem exists_three_disjoint_signed_seams (A : Collars D) (b : Bool) (z : ℍ)
    (hz : X.val.projection z ∈ D.side b) (q : Fin 3 ≃ Adjacent A b)
    (α : Fin 3 → C(unitInterval, CutPiece X.val (piece X.val (D.side b) z)))
    (hαi : ∀ i, Function.Injective (α i))
    (hα₀ : ∀ i, α i 0 ∈ signedBoundary hz (q i))
    (hα₁ : ∀ i, α i 1 ∈ signedBoundary hz (q (i + 1)))
    (hα : ∀ i (t : unitInterval), 0 < (t : ℝ) → (t : ℝ) < 1 →
      α i t ∈ cutInterior X.val (piece X.val (D.side b) z))
    (hdisj : Pairwise fun i j => Disjoint (range (α i)) (range (α j))) :
    ∃ S : Fin 3 → SeamLift A b z,
      (∀ i, cuffLabel hz (S i).startAxis = q i ∧ cuffLabel hz (S i).endAxis = q (i + 1) ∧
        (∀ t, projectedReference (S i) t = α i t) ∧ IsEmbedding (projectedSegment (S i)) ∧
        ∃ K : C(unitInterval × unitInterval, CutPiece X.val (piece X.val (D.side b) z)),
          (∀ t, K (0, t) = α i t) ∧ (∀ t, K (1, t) = projectedSegment (S i) t) ∧
          (∀ s, K (s, 0) ∈ signedBoundary hz (q i) ∧ K (s, 1) ∈ signedBoundary hz (q (i + 1))) ∧
          ∀ s (t : unitInterval), 0 < (t : ℝ) → (t : ℝ) < 1 →
            K (s, t) ∈ cutInterior X.val (piece X.val (D.side b) z)) ∧
      Pairwise fun i j => Disjoint (range (projectedSegment (S i))) (range (projectedSegment (S j))) := by
  classical
  have hn (i : Fin 3) : q i ≠ q (i + 1) := fun h =>
    (by decide +kernel : (0 : Fin 3) ≠ 1) (add_left_cancel ((add_zero i).trans (q.injective h)))
  choose S hS using fun i => exists_relative_seam_lift A b z hz (q i) (q (i + 1))
    (hn i) (α i) (hαi i) (hα₀ i) (hα₁ i) (hα i)
  refine ⟨S, hS, ?_⟩
  have href (i : Fin 3) : projectedReference (S i) = (α i : unitInterval → _) := funext (hS i).2.2.1
  have hinj (i : Fin 3) : Function.Injective (projectedReference (S i)) := (href i).symm ▸ hαi i
  have hd : Pairwise fun i j => Disjoint (range (projectedReference (S i))) (range (projectedReference (S j))) := by
    intro i j hn
    rw [href i, href j]
    exact hdisj hn
  have hnext := successive_projected_seams_disjoint hz q S (fun i => (hS i).1)
    (fun i => (hS i).2.1) hinj hd
  intro i j hij
  have hc : j = i + 1 ∨ i = j + 1 := by
    fin_cases i <;> fin_cases j <;> first
    | exact False.elim (hij rfl)
    | exact Or.inl rfl
    | exact Or.inr rfl
  rcases hc with rfl | rfl
  · exact hnext i
  · exact (hnext j).symm

end Bolza.PaperSkeleton.MetricPants.SignedSeamSystem
