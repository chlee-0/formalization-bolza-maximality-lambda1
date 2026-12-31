/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.MetricPants.BolzaSignedSeamDistance
import Bolza.PaperSkeleton.MetricPants.SystolicCuffCylinder
import Mathlib.Topology.Order.IntermediateValue

/-! Extend an inward normal to the reference width by excluding
contacts with every bank of the closed cut. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.BolzaInwardBand

open Set Filter Topology Model Theta
open ActualCutInputs (CutInputs)
open ActualHexagonsClosure (ClosedPiece project)
open BoundaryOrbits CutCollarLift
open CutArcLift (projects_into_signed_boundary_iff)
open LiftedSides (piece piece_open)
open FermiStrips (chart_axis radial_distance)
open ClosedGeodesics (translationLength)
open Straightening.Carriers (axisCarrier_eq_carrier)
open ClosedGeodesicsLoops (projection_invariant)
open ThetaFamily.Dumbbell.RealizeCutPants (CutPants)
open scoped UpperHalfPlane

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {b : Bool} {I : CutInputs D b}

private theorem no_boundary_contact (P : CutPants I)
    (hLength : ∀ k, l.val k = WPLeaf.bolzaLength) (i : Fin 3)
    (hS : 2 * (9 / 16 : ℝ) + translationLength X.val (I.A.deck.element (I.q i).val.1) / 2 <
      (systole X.val).toReal) {r : ℝ} (hr : 0 < r) (hW : r ≤ 9 / 16) (t : ℝ) :
    rawPoint (I.T (I.q i)) r t ∉ frontier (piece X.val (D.side b) I.z) := by
  intro hFront
  let T := I.T (I.q i)
  rw [frontier_covered I.A b I.z] at hFront
  obtain ⟨U, hU⟩ := mem_iUnion.mp hFront
  let j := I.q.symm (orbitEquivAdjacent I.A b I.z I.hz (Quotient.mk _ U))
  have hj : orbitEquivAdjacent I.A b I.z I.hz (Quotient.mk _ U) = I.q j :=
    (I.q.apply_symm_apply _).symm
  by_cases he : i = j
  · have hl : U.label = (I.q i).val.1 := by
      rw [← orbitEquivAdjacent_label U I.hz, hj, ← he]
    obtain ⟨k, hk⟩ := U.lifted
    rw [← hk, hl, liftedAxis] at hU
    obtain ⟨x, hx, heval⟩ := hU
    rw [← axisCarrier_eq_carrier (I.A.axis (I.q i).val.1)] at hx
    obtain ⟨s, rfl⟩ := hx
    have hProj := congrArg X.val.projection heval
    rw [projection_invariant, rawPoint, projection_invariant] at hProj
    rw [← chart_axis] at hProj
    obtain ⟨n, hper⟩ := (SystolicCuffCylinder.projection_eq_iff
      (I.A.axis (I.q i).val.1) hS
      (u := (signedRadius (I.q i).val.2 r, t)) (v := (0, s))
      (by simpa only [abs_signedRadius _ hr.le] using hW)
      (by norm_num)).mp hProj.symm
    have hzero : signedRadius (I.q i).val.2 r = 0 := congrArg Prod.fst hper
    have hr0 := abs_signedRadius (I.q i).val.2 hr.le
    rw [hzero, abs_zero] at hr0
    exact hr.ne' hr0.symm
  · let p : ClosedPiece D b I.z :=
      ⟨rawPoint T 0 t, (T.boundary.incident (rawPoint_zero T t)).1⟩
    let q : ClosedPiece D b I.z :=
      ⟨rawPoint T r t, (U.incident hU).1⟩
    have hp : project D b I.z p ∈ CutArcLift.signedBoundary I.hz (I.q i) :=
      (projects_into_signed_boundary_iff I.hz (I.q i) p).mpr
        ⟨T.boundary, T.signed_label, rawPoint_zero T t⟩
    have hq : project D b I.z q ∈ CutArcLift.signedBoundary I.hz (I.q j) :=
      (projects_into_signed_boundary_iff I.hz (I.q j) q).mpr ⟨U, hj, hU⟩
    have hdist := BolzaSignedSeamDistance.distinct_banks_separated P hLength he p q hp hq
    have hRad : dist q.val p.val = r := by
      change dist (rawPoint T r t) (rawPoint T 0 t) = _
      rw [rawPoint, rawPoint, (T.motion : ℍ ≃ᵢ ℍ).dist_eq,
        show signedRadius (I.q i).val.2 0 = 0 from by cases (I.q i).val.2 <;> simp [signedRadius],
        radial_distance, abs_signedRadius _ hr.le]
    rw [dist_comm p.val q.val, hRad] at hdist
    linarith only [hdist, hW]

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The inward ray from a cuff remains in the same lifted pant
through radius `9/16`, using the native systolic width criterion. -/
theorem rawPoint_mem_piece (P : CutPants I)
    (hLength : ∀ k, l.val k = WPLeaf.bolzaLength) (i : Fin 3)
    (hS : 2 * (9 / 16 : ℝ) + translationLength X.val (I.A.deck.element (I.q i).val.1) / 2 <
      (systole X.val).toReal) {r : ℝ} (hr : 0 < r) (hW : r ≤ 9 / 16) (t : ℝ) :
    rawPoint (I.T (I.q i)) r t ∈ piece X.val (D.side b) I.z := by
  let T := I.T (I.q i)
  let C := piece X.val (D.side b) I.z
  let g : ℝ × ℝ → ℍ := fun p => rawPoint T p.1 p.2
  let curve : ℝ → ℝ × ℝ := fun s => (s, t)
  let f : ℝ → ℍ := g ∘ curve
  have hg : Continuous g := rawPoint_continuous T
  have hCurve : Continuous curve := continuous_id.prodMk continuous_const
  have hc : Continuous f := Continuous.comp (g := g) (f := curve) hg hCurve
  have hOpen : IsOpen C := piece_open (D.openSide b)
  have inside (s : ℝ) (hs : 0 < s) (hsW : s ≤ 9 / 16) (hcl : f s ∈ closure C) : f s ∈ C := by
    by_contra hn
    apply no_boundary_contact P hLength i hS hs hsW t
    rw [frontier, hOpen.interior_eq]
    exact ⟨hcl, hn⟩
  have h0 : (0 : ℝ) ∈ f ⁻¹' closure C := (T.boundary.incident (rawPoint_zero T t)).1
  have hend : r ∈ f ⁻¹' closure C := by
    apply ((isClosed_closure.preimage hc).inter isClosed_Icc).mem_of_ge_of_forall_exists_gt h0 hr.le
    rintro s ⟨hs, hs0, hsr⟩
    rcases hs0.eq_or_lt with h0s | hsPos
    · subst s
      let u := min (I.A.width / 2) (r / 2)
      have hu : 0 < u := lt_min (half_pos I.A.positive) (half_pos hr)
      have huA : u < I.A.width := (min_le_left _ _).trans_lt (half_lt_self I.A.positive)
      exact ⟨u, subset_closure (CutCollarLift.rawPoint_mem_piece T hu huA t), hu,
        (min_le_right _ _).trans (half_lt_self hr).le⟩
    · have hInside := inside s hsPos (hsr.le.trans hW) hs
      have hNear : ∀ᶠ v in 𝓝[>] s, f v ∈ C :=
        nhdsWithin_le_nhds ((hOpen.preimage hc).mem_nhds hInside)
      obtain ⟨v, hv, hsv, hvr⟩ := Filter.nonempty_of_mem (inter_mem hNear (Ioc_mem_nhdsGT hsr))
      exact ⟨v, subset_closure hv, hsv, hvr⟩
  exact inside r hr hW hend

end Bolza.PaperSkeleton.MetricPants.BolzaInwardBand

#print axioms Bolza.PaperSkeleton.MetricPants.BolzaInwardBand.rawPoint_mem_piece
