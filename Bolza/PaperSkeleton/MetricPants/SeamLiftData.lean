/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.RelativeSeamProjection

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.SeamLiftData

open Set Topology Model Theta HyperbolicPolygons.Lines
open MetricPants.ActualCollars MetricPants.BoundaryOrbits MetricPants.LiftedSides
open MetricPants.CutPieceCover MetricPants.CutArcLift MetricPants.RelativeSeamProjection
open ThinPartNativeHalfspaces
open scoped UpperHalfPlane

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {A : Collars D} {b : Bool} {z : ℍ}

/-- A proper lifted reference arc and its perpendicular in the same pair
of incident axes. The signed labels are read from the two axis orbits. -/
structure SeamLift (A : Collars D) (b : Bool) (z : ℍ) where
  startAxis : BoundaryLift A b z
  endAxis : BoundaryLift A b z
  startLine : GeodesicLine
  endLine : GeodesicLine
  line : GeodesicLine
  start_carrier : startLine.carrier = startAxis.axis
  end_carrier : endLine.carrier = endAxis.axis
  start_perp : line.Perpendicular startLine
  end_perp : line.Perpendicular endLine
  reference : C(unitInterval, closure (piece X.val (D.side b) z))
  segment : C(unitInterval, closure (piece X.val (D.side b) z))
  reference_start : (reference 0).val ∈ startAxis.axis
  reference_end : (reference 1).val ∈ endAxis.axis
  segment_start : (segment 0).val ∈ startAxis.axis
  segment_end : (segment 1).val ∈ endAxis.axis
  segment_on_line : ∀ t, (segment t).val ∈ line.carrier
  reference_proper : ∀ t ∈ Ioo (0 : unitInterval) 1, (reference t).val ∈ piece X.val (D.side b) z
  segment_proper : ∀ t ∈ Ioo (0 : unitInterval) 1, (segment t).val ∈ piece X.val (D.side b) z

def cuffLabel (hz : X.val.projection z ∈ D.side b) (U : BoundaryLift A b z) : Adjacent A b :=
  orbitEquivAdjacent A b z hz (Quotient.mk _ U)

theorem axes_ne_of_labels_ne (hz : X.val.projection z ∈ D.side b) {U V : BoundaryLift A b z}
    (h : cuffLabel hz U ≠ cuffLabel hz V) : U.axis ≠ V.axis :=
  fun he => h (congrArg (orbitEquivAdjacent A b z hz)
    (LiftedSupports.axis_classes_eq_of_axis_eq U V he))

theorem symm_mem_open {t : unitInterval} (ht : t ∈ Ioo (0 : unitInterval) 1) :
    unitInterval.symm t ∈ Ioo (0 : unitInterval) 1 := by
  change 0 < (1 - (t : ℝ)) ∧ (1 - (t : ℝ)) < 1
  exact ⟨sub_pos.mpr ht.2, sub_lt_self _ ht.1⟩

def SeamLift.reverse (S : SeamLift A b z) : SeamLift A b z where
  startAxis := S.endAxis
  endAxis := S.startAxis
  startLine := S.endLine
  endLine := S.startLine
  line := S.line
  start_carrier := S.end_carrier
  end_carrier := S.start_carrier
  start_perp := S.end_perp
  end_perp := S.start_perp
  reference := ⟨fun t => S.reference (unitInterval.symm t), S.reference.continuous.comp unitInterval.continuous_symm⟩
  segment := ⟨fun t => S.segment (unitInterval.symm t), S.segment.continuous.comp unitInterval.continuous_symm⟩
  reference_start := by
    change (S.reference (unitInterval.symm 0)).val ∈ S.endAxis.axis
    rw [unitInterval.symm_zero]
    exact S.reference_end
  reference_end := by
    change (S.reference (unitInterval.symm 1)).val ∈ S.startAxis.axis
    rw [unitInterval.symm_one]
    exact S.reference_start
  segment_start := by
    change (S.segment (unitInterval.symm 0)).val ∈ S.endAxis.axis
    rw [unitInterval.symm_zero]
    exact S.segment_end
  segment_end := by
    change (S.segment (unitInterval.symm 1)).val ∈ S.startAxis.axis
    rw [unitInterval.symm_one]
    exact S.segment_start
  segment_on_line t := S.segment_on_line (unitInterval.symm t)
  reference_proper t ht := S.reference_proper (unitInterval.symm t) (symm_mem_open ht)
  segment_proper t ht := S.segment_proper (unitInterval.symm t) (symm_mem_open ht)

theorem exists_relative_seam_lift (A : Collars D) (b : Bool) (z : ℍ)
    (hz : X.val.projection z ∈ D.side b) (q₀ q₁ : Adjacent A b) (hq : q₀ ≠ q₁)
    (α : C(unitInterval, CutPiece X.val (piece X.val (D.side b) z)))
    (hαi : Function.Injective α) (hα₀ : α 0 ∈ signedBoundary hz q₀)
    (hα₁ : α 1 ∈ signedBoundary hz q₁)
    (hα : ∀ t : unitInterval, 0 < (t : ℝ) → (t : ℝ) < 1 →
      α t ∈ cutInterior X.val (piece X.val (D.side b) z)) :
    ∃ S : SeamLift A b z, cuffLabel hz S.startAxis = q₀ ∧ cuffLabel hz S.endAxis = q₁ ∧
      (∀ t, cutProject X.val (piece X.val (D.side b) z) (S.reference t) = α t) ∧
      IsEmbedding (cutProject X.val (piece X.val (D.side b) z) ∘ S.segment) ∧
      ∃ K : C(unitInterval × unitInterval, CutPiece X.val (piece X.val (D.side b) z)),
        (∀ t, K (0, t) = α t) ∧
        (∀ t, K (1, t) = cutProject X.val (piece X.val (D.side b) z) (S.segment t)) ∧
        (∀ s, K (s, 0) ∈ signedBoundary hz q₀ ∧ K (s, 1) ∈ signedBoundary hz q₁) ∧
        ∀ s (t : unitInterval), 0 < (t : ℝ) → (t : ℝ) < 1 →
          K (s, t) ∈ cutInterior X.val (piece X.val (D.side b) z) := by
  obtain ⟨U, V, B, F, L, M, P, x, y, hB, hB₀, hB₁, hU, hV, hL, hM, _, hx, hy, _, _,
    hPL, hPM, _, hF, hin, hemb, hom⟩ := signed_cuff_relative_seam A b z hz q₀ q₁ hq α hαi hα₀ hα₁ hα
  have h₀ : (F 0).val = x := (hF 0).1.trans (pathPoint_start x y)
  have h₁ : (F 1).val = y := (hF 1).1.trans (pathPoint_end x y)
  have hF₀ : (F 0).val ∈ U.axis := h₀.symm ▸ (hL ▸ hx)
  have hF₁ : (F 1).val ∈ V.axis := h₁.symm ▸ (hM ▸ hy)
  let S : SeamLift A b z :=
    ⟨U, V, L, M, P, hL, hM, hPL, hPM, B, F, hB₀, hB₁, hF₀, hF₁, fun t => (hF t).2,
      fun t ht => (projects_into_interior_iff X.val _ (B t)).mp
        ((hB t).symm ▸ hα t ht.1 ht.2), fun t ht => hin t ht.1 ht.2⟩
  exact ⟨S, hU, hV, hB, hemb, hom⟩

end Bolza.PaperSkeleton.MetricPants.SeamLiftData
