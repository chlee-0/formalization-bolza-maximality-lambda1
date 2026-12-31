/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.LiftedPieceConvex
public import Bolza.PaperSkeleton.MetricPants.LorentzGramSeparation

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.SignedCuffPerpendicular

open Set Model Theta HyperbolicPolygons.Lines HyperbolicPolygons.Perpendicular
open HyperbolicPolygons.Hexagon ThinPartNativeHalfspaces
open MetricPants.ActualCollars MetricPants.BoundaryOrbits MetricPants.LiftedSides
open MetricPants.LorentzCuffLine MetricPants.LorentzGramSeparation Straightening.Carriers
open MetricPants.LiftedPieceConvex
open scoped UpperHalfPlane

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {A : Collars D} {b : Bool} {z : ℍ}

private theorem distinct_signed_axes (U V : BoundaryLift A b z)
    (hz : X.val.projection z ∈ D.side b)
    (h : orbitEquivAdjacent A b z hz (Quotient.mk _ U) ≠
      orbitEquivAdjacent A b z hz (Quotient.mk _ V)) : U.axis ≠ V.axis := by
  intro he
  obtain ⟨k, hk⟩ := U.lifted
  obtain ⟨j, hj⟩ := V.lifted
  have hc : carrier (k * A.deck.element U.label * k⁻¹) =
      carrier (j * A.deck.element V.label * j⁻¹) := by
    rw [carrier_conj, carrier_conj]
    exact hk.trans (he.trans hj.symm)
  have hlabel := label_of_carrier_eq A hc
  have hrel : (orbitSetoid A b z).r U V :=
    ⟨hlabel, 1, (image_id U.axis).trans he⟩
  exact h (congrArg (orbitEquivAdjacent A b z hz) (Quotient.sound hrel))

/-- Distinct signed cuff labels give separated Lorentz carriers in the chosen
lift. The signed orbit condition applies when both labels use one ambient cuff. -/
theorem signed_axes_ultraparallel (U V : BoundaryLift A b z)
    (hz : X.val.projection z ∈ D.side b)
    (h : orbitEquivAdjacent A b z hz (Quotient.mk _ U) ≠
      orbitEquivAdjacent A b z hz (Quotient.mk _ V)) :
    ∃ L M : GeodesicLine, L.carrier = U.axis ∧ M.carrier = V.axis ∧ Ultraparallel L M := by
  obtain ⟨L, hL⟩ := incident_axis_lorentz_line U
  obtain ⟨M, hM⟩ := incident_axis_lorentz_line V
  obtain ⟨k, hk⟩ := U.lifted
  obtain ⟨j, hj⟩ := V.lifted
  have hleft : carrier (k * A.deck.element U.label * k⁻¹) = L.carrier :=
    (carrier_conj k _).trans (hk.trans hL.symm)
  have hright : carrier (j * A.deck.element V.label * j⁻¹) = M.carrier :=
    (carrier_conj j _).trans (hj.trans hM.symm)
  have hne : carrier (k * A.deck.element U.label * k⁻¹) ≠
      carrier (j * A.deck.element V.label * j⁻¹) := by
    rw [hleft, hright, hL, hM]
    exact distinct_signed_axes U V hz h
  refine ⟨L, M, hL, hM, ultraparallel_of_positive_separation L M
    (show 0 < 2 * A.width from mul_pos (by norm_num) A.positive) ?_⟩
  rw [← hleft, ← hright]
  exact A.separated U.label V.label k j hne

/-- The two specified incident axes have a common perpendicular in the
supplied cover, with its perpendicularity and distinct feet. -/
theorem signed_axes_common_perpendicular (U V : BoundaryLift A b z)
    (hz : X.val.projection z ∈ D.side b)
    (h : orbitEquivAdjacent A b z hz (Quotient.mk _ U) ≠
      orbitEquivAdjacent A b z hz (Quotient.mk _ V)) :
    ∃ (L M P : GeodesicLine) (x y : ℍ),
      L.carrier = U.axis ∧ M.carrier = V.axis ∧ Ultraparallel L M ∧
      x ∈ L.carrier ∧ y ∈ M.carrier ∧ x ∈ P.carrier ∧ y ∈ P.carrier ∧
      P.Perpendicular L ∧ P.Perpendicular M ∧ x ≠ y ∧
      (∀ t : unitInterval, pathPoint x y t ∈ P.carrier) ∧
      ∀ t : unitInterval, 0 < (t : ℝ) → (t : ℝ) < 1 →
        pathPoint x y t ∈ piece X.val (D.side b) z := by
  obtain ⟨L, M, hL, hM, hLM⟩ := signed_axes_ultraparallel U V hz h
  obtain ⟨P, x, y, hx, hy, hxP, hyP, hPL, hPM, hxy, _⟩ := exists_commonPerpendicular L M hLM
  refine ⟨L, M, P, x, y, hL, hM, hLM, hx, hy, hxP, hyP, hPL, hPM, hxy, ?_, ?_⟩
  · intro t
    have hs₀ : affineScore P (coordinates x) = 0 := (carrier_iff_equation P x).mp hxP
    have hs₁ : affineScore P (coordinates y) = 0 := (carrier_iff_equation P y).mp hyP
    apply (carrier_iff_equation P _).mpr
    change affineScore P (coordinates (pathPoint x y t)) = 0
    rw [coordinates_pathPoint, score_affine_two, hs₀, hs₁, mul_zero, mul_zero, add_zero]
  · exact open_segment_of_distinct_axes U V hz (distinct_signed_axes U V hz h)
      (hL ▸ hx) (hM ▸ hy)

end Bolza.PaperSkeleton.MetricPants.SignedCuffPerpendicular
