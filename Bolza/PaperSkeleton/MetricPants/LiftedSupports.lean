/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.LiftedPieceConvex
public import Bolza.PaperSkeleton.MetricPants.SupportingChordCrossing
public import Bolza.HyperbolicPolygons.FanCoordinates

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.LiftedSupports

open Set Topology Model Theta HyperbolicPolygons.Lines HyperbolicPolygons.Hexagon
open HyperbolicPolygons.FanCoordinates MetricPants.ActualCollars MetricPants.BoundaryOrbits
open MetricPants.LiftedSides MetricPants.LiftedPieceConvex MetricPants.SupportingChordCrossing
open Straightening.Carriers ThinPartNativeHalfspaces
open ThinPartFermi (Plane)
open scoped UpperHalfPlane

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {A : Collars D} {b : Bool} {z : ℍ}

theorem axes_eq_of_common_point (U V : BoundaryLift A b z) {p : ℍ}
    (hp : p ∈ U.axis) (hq : p ∈ V.axis) : U.axis = V.axis := by
  obtain ⟨k, hk⟩ := U.lifted
  obtain ⟨j, hj⟩ := V.lifted
  have h₀ := (carrier_conj k (A.deck.element U.label)).trans hk
  have h₁ := (carrier_conj j (A.deck.element V.label)).trans hj
  by_contra hn
  have hne : carrier (k * A.deck.element U.label * k⁻¹) ≠
      carrier (j * A.deck.element V.label * j⁻¹) := fun h => hn (h₀.symm.trans (h.trans h₁))
  have hs := A.separated U.label V.label k j hne p (h₀.symm ▸ hp) p (h₁.symm ▸ hq)
  rw [dist_self] at hs
  exact (not_le_of_gt (mul_pos (by norm_num : (0 : ℝ) < 2) A.positive)) hs

theorem axis_classes_eq_of_axis_eq (U V : BoundaryLift A b z) (h : U.axis = V.axis) :
    Quotient.mk (orbitSetoid A b z) U = Quotient.mk _ V := by
  obtain ⟨k, hk⟩ := U.lifted
  obtain ⟨j, hj⟩ := V.lifted
  have he : carrier (k * A.deck.element U.label * k⁻¹) =
      carrier (j * A.deck.element V.label * j⁻¹) := by
    rw [carrier_conj, carrier_conj]
    exact hk.trans (h.trans hj.symm)
  exact Quotient.sound ⟨label_of_carrier_eq A he, 1, (image_id U.axis).trans h⟩

def orientedScore (z : ℍ) (L : GeodesicLine) (x : Plane) : ℝ :=
  affineScore L (coordinates z) * affineScore L x

theorem orientedScore_affine (z : ℍ) (L : GeodesicLine) (p q : Plane) (t : ℝ) :
    orientedScore z L (affinePoint p q t) =
      (1 - t) * orientedScore z L p + t * orientedScore z L q := by
  unfold orientedScore affinePoint
  rw [score_affine_two]
  ring

theorem orientedScore_zero (z : ℍ) (L : GeodesicLine) {p : ℍ} (hp : p ∈ L.carrier) :
    orientedScore z L (coordinates p) = 0 := by
  rw [orientedScore, score_eq_zero L hp, mul_zero]

private theorem line_score_ne_of_piece (U : BoundaryLift A b z) (L : GeodesicLine)
    (hL : L.carrier = U.axis) {p : ℍ} (hp : p ∈ piece X.val (D.side b) z) :
    affineScore L (coordinates p) ≠ 0 := by
  intro he
  have hu : p ∈ U.axis := hL ▸ (carrier_iff_equation L p).mpr he
  exact (U.incident hu).2 ((piece_open (D.openSide b)).interior_eq.symm ▸ hp)

theorem orientedScore_pos (U : BoundaryLift A b z) (L : GeodesicLine) (hL : L.carrier = U.axis)
    (hz : X.val.projection z ∈ D.side b) {p : ℍ} (hp : p ∈ piece X.val (D.side b) z) :
    0 < orientedScore z L (coordinates p) := by
  have hzC : z ∈ piece X.val (D.side b) z := mem_connectedComponentIn hz
  have hz' := line_score_ne_of_piece U L hL hzC
  let f := orientedScore z L ∘ coordinates
  have hf : Continuous f := by
    have ha : Continuous (affineScore L) :=
      ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)).sub continuous_const
    exact continuous_const.mul (ha.comp coordinates_continuous)
  have hn (u : ℍ) (hu : u ∈ piece X.val (D.side b) z) : f u ≠ 0 :=
    mul_ne_zero hz' (line_score_ne_of_piece U L hL hu)
  rcases isPreconnected_connectedComponentIn.mapsTo_Ioi_or_Iio hf.continuousOn hn with h | h
  · exact h hp
  · exact False.elim ((not_lt_of_ge (mul_self_pos.mpr hz').le) (h hzC))

theorem orientedScore_nonneg (U : BoundaryLift A b z) (L : GeodesicLine) (hL : L.carrier = U.axis)
    (hz : X.val.projection z ∈ D.side b) {p : ℍ} (hp : p ∈ closure (piece X.val (D.side b) z)) :
    0 ≤ orientedScore z L (coordinates p) := by
  have ha : Continuous (affineScore L) :=
    ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)).sub continuous_const
  have hf : Continuous (fun u : ℍ => orientedScore z L (coordinates u)) :=
    continuous_const.mul (ha.comp coordinates_continuous)
  have hclosed : IsClosed {u : ℍ | 0 ≤ orientedScore z L (coordinates u)} :=
    isClosed_le continuous_const hf
  exact closure_minimal (fun _ hu => (orientedScore_pos U L hL hz hu).le) hclosed hp

theorem orientedScore_pos_on_other_axis (U V : BoundaryLift A b z) (L : GeodesicLine)
    (hL : L.carrier = U.axis) (hz : X.val.projection z ∈ D.side b) (hUV : U.axis ≠ V.axis)
    {p : ℍ} (hp : p ∈ V.axis) : 0 < orientedScore z L (coordinates p) := by
  have hnonzero : affineScore L (coordinates p) ≠ 0 := by
    intro h
    exact hUV (axes_eq_of_common_point U V (hL ▸ (carrier_iff_equation L p).mpr h) hp)
  exact lt_of_le_of_ne (orientedScore_nonneg U L hL hz (V.incident hp).1)
    (Ne.symm (mul_ne_zero (line_score_ne_of_piece U L hL (mem_connectedComponentIn hz)) hnonzero))

end Bolza.PaperSkeleton.MetricPants.LiftedSupports
