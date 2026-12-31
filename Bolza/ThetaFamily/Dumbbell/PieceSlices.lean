/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.Dumbbell.PieceMeasures
public import Bolza.ThetaFamily.Developing.DevelopedCover
import Bolza.ThetaFamily.OrbitSurface.ReflectionVolume
import Bolza.ThinPartNativeClassification

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.ThetaFamily.Dumbbell.PieceSlices

open scoped UpperHalfPlane MatrixGroups ENNReal
open Set MeasureTheory
open HyperbolicPants.Gluing HyperbolicPants.Area
open PaperSkeleton.Theta (Lengths Triple)
open ThetaFamily.Dumbbell.Cuffs ThetaFamily.Dumbbell.Quotient
open ThetaFamily.MobiusAtlas ThetaFamily.Dumbbell.PieceMeasures
open ThetaFamily.Developing.DevelopedCover
open ThetaFamily.OrbitSurface.ReflectionVolume
open ThinPartUniformizingAction (nativeSL2)

abbrev BranchKey := (Bool × Bool) × Bool

theorem isometry_measurePreserving (m : ℍ ≃ᵢ ℍ) :
    MeasurePreserving (m : ℍ → ℍ) (volume : Measure ℍ) volume := by
  obtain ⟨a, ha | ha⟩ := ThinPartNativeClassification.classification m
  · rw [show (m : ℍ → ℍ) = nativeSL2 a from funext ha]
    exact ThinPartConjugatedGeometry.native_measurePreserving a
  · rw [show (m : ℍ → ℍ) = (nativeSL2 a) ∘ ThetaFamily.Reflection.conjugation from funext ha]
    exact (ThinPartConjugatedGeometry.native_measurePreserving a).comp conjugation_measurePreserving

variable {l : Lengths} {t : Triple}
variable {A : MobiusAtlas.{0, 0} (Dumbbell l t)}
variable (D : DevelopedCover (Dumbbell l t) A)
variable (m : BranchKey → (ℍ ≃ᵢ ℍ)) (U : Set ℍ) (S : Set (Dumbbell l t))

def fits (k : BranchKey) (p : Piece (hexagon l k.1.1)) : Prop :=
  m k p.val ∈ U ∧ D.pr (m k p.val) = pieceMap l t k.1 p

/-- Use the first formula wherever it gives a lift on the patch.
The second formula covers the remaining portion of the same hexagon. -/
def slice (k : BranchKey) : Set (Piece (hexagon l k.1.1)) :=
  (pieceMap l t k.1 ⁻¹' S) ∩
    (if k.2 then {p | fits D m U (k.1, false) p}ᶜ else {p | fits D m U (k.1, false) p})

theorem slice_measurable (hU : MeasurableSet U) (hS : MeasurableSet S) (k : BranchKey) :
    MeasurableSet (slice D m U S k) := by
  have hc : Continuous (fun p : Piece (hexagon l k.1.1) => m (k.1, false) p.val) :=
    (m (k.1, false)).continuous.comp continuous_subtypeVal
  have heq : IsClosed {p : Piece (hexagon l k.1.1) |
      D.pr (m (k.1, false) p.val) = pieceMap l t k.1 p} :=
    isClosed_eq (D.covering.continuous.comp hc) (pieceMap_continuous l t k.1)
  have hfit : MeasurableSet {p | fits D m U (k.1, false) p} :=
    (hc.measurable hU).inter heq.measurableSet
  apply MeasurableSet.inter ((pieceMap_continuous l t k.1).measurable hS)
  cases h : k.2
  · simpa only [h, Bool.false_eq_true, if_false] using hfit
  · simpa only [h, if_true] using hfit.compl

theorem slice_volume_add (hU : MeasurableSet U) (hS : MeasurableSet S) (i : Bool × Bool) :
    pieceArea (hexagon l i.1) (slice D m U S (i, false)) +
      pieceArea (hexagon l i.1) (slice D m U S (i, true)) =
        pieceArea (hexagon l i.1) (pieceMap l t i ⁻¹' S) := by
  have h₁ := slice_measurable D m U S hU hS (i, true)
  have hd : Disjoint (slice D m U S (i, false)) (slice D m U S (i, true)) := by
    refine disjoint_left.mpr ?_
    intro p hp hq
    exact hq.2 hp.2
  have hcover : slice D m U S (i, false) ∪ slice D m U S (i, true) =
      pieceMap l t i ⁻¹' S := by
    ext p
    constructor
    · rintro (hp | hp) <;> exact hp.1
    · intro hp
      by_cases h : fits D m U (i, false) p
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr ⟨hp, h⟩
  rw [← measure_union hd h₁, hcover]

end Bolza.ThetaFamily.Dumbbell.PieceSlices
