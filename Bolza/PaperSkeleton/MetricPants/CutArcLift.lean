/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.CutPieceCover

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.CutArcLift

open Set Topology Model Theta
open MetricPants.LiftedSides MetricPants.ActualCollars MetricPants.BoundaryOrbits
open MetricPants.CutPieceCover
open scoped UpperHalfPlane

def cutInterior (X : Surface) (C : Set ℍ) : Set (CutPiece X C) :=
  cutProject X C '' {u : closure C | u.val ∈ C}

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {A : Collars D} {b : Bool} {z : ℍ}

def signedBoundary (hz : X.val.projection z ∈ D.side b) (q : Adjacent A b) :
    Set (CutPiece X.val (piece X.val (D.side b) z)) :=
  {p | ∃ U : BoundaryLift A b z, orbitEquivAdjacent A b z hz (Quotient.mk _ U) = q ∧
    ∃ u : closure (piece X.val (D.side b) z), u.val ∈ U.axis ∧
      cutProject X.val (piece X.val (D.side b) z) u = p}

theorem projects_into_interior_iff (X : Surface) (C : Set ℍ) (u : closure C) :
    cutProject X C u ∈ cutInterior X C ↔ u.val ∈ C := by
  constructor
  · rintro ⟨v, hv, he⟩
    obtain ⟨k, hk⟩ := (cutProject_eq_iff X C v u).mp he
    have hmem : u.val ∈ (k.val : ℍ ≃ᵢ ℍ) '' C := ⟨v.val, hv, hk⟩
    rwa [(mem_stabilizer k.val C).mp k.property] at hmem
  · exact fun hu => ⟨u, hu, rfl⟩

theorem projects_into_signed_boundary_iff (hz : X.val.projection z ∈ D.side b) (q : Adjacent A b)
    (u : closure (piece X.val (D.side b) z)) :
    cutProject X.val (piece X.val (D.side b) z) u ∈ signedBoundary hz q ↔
      ∃ U : BoundaryLift A b z, orbitEquivAdjacent A b z hz (Quotient.mk _ U) = q ∧ u.val ∈ U.axis := by
  constructor
  · rintro ⟨U, hU, v, hv, he⟩
    obtain ⟨k, hk⟩ := (cutProject_eq_iff X.val _ v u).mp he
    refine ⟨translateAxis U k, ?_, ⟨v.val, hv, hk⟩⟩
    rw [translateAxis_class U k]
    exact hU
  · rintro ⟨U, hU, hu⟩
    exact ⟨U, hU, u, hu, rfl⟩

/-- A proper arc in the actual cut quotient lifts to the closed component.
Its projected signs identify the two endpoint axes. -/
theorem lift_proper_cut_arc (hz : X.val.projection z ∈ D.side b)
    (q₀ q₁ : Adjacent A b)
    (α : C(unitInterval, CutPiece X.val (piece X.val (D.side b) z)))
    (h₀ : α 0 ∈ signedBoundary hz q₀) (h₁ : α 1 ∈ signedBoundary hz q₁)
    (hinner : ∀ t : unitInterval, 0 < (t : ℝ) → (t : ℝ) < 1 →
      α t ∈ cutInterior X.val (piece X.val (D.side b) z)) :
    ∃ G : C(unitInterval, closure (piece X.val (D.side b) z)),
      (∀ t, cutProject X.val (piece X.val (D.side b) z) (G t) = α t) ∧
      (∃ U : BoundaryLift A b z, orbitEquivAdjacent A b z hz (Quotient.mk _ U) = q₀ ∧
        (G 0).val ∈ U.axis) ∧
      (∃ V : BoundaryLift A b z, orbitEquivAdjacent A b z hz (Quotient.mk _ V) = q₁ ∧
        (G 1).val ∈ V.axis) ∧
      ∀ t : unitInterval, 0 < (t : ℝ) → (t : ℝ) < 1 → (G t).val ∈ piece X.val (D.side b) z := by
  let C := piece X.val (D.side b) z
  let cov := cutProject_covering X.val C
  have hstart := h₀
  obtain ⟨_, _, u, _, hu⟩ := hstart
  let G := cov.liftPath α u hu.symm
  have hG (t : unitInterval) : cutProject X.val C (G t) = α t :=
    congrFun (cov.liftPath_lifts α u hu.symm) t
  refine ⟨G, hG, (projects_into_signed_boundary_iff hz q₀ (G 0)).mp ((hG 0).symm ▸ h₀),
    (projects_into_signed_boundary_iff hz q₁ (G 1)).mp ((hG 1).symm ▸ h₁), ?_⟩
  intro t ht ht'
  apply (projects_into_interior_iff X.val C (G t)).mp
  rw [hG]
  exact hinner t ht ht'

end Bolza.PaperSkeleton.MetricPants.CutArcLift
