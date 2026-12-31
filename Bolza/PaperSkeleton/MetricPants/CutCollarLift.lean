/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.CutArcLift
public import Bolza.PaperSkeleton.MetricPants.LiftedSupports

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.CutCollarLift

open Set Topology Model Theta ClosedGeodesicsLoops
open MetricPants.ActualCollars MetricPants.CutArcLift MetricPants.CutPieceCover
open MetricPants.BoundaryOrbits MetricPants.LiftedSides MetricPants.LiftedSupports MetricPants.FermiStrips
open Straightening.Carriers
open scoped UpperHalfPlane

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {A : Collars D} {b : Bool} {z : ℍ}

structure InwardLift (hz : X.val.projection z ∈ D.side b) (q : Adjacent A b) where
  boundary : BoundaryLift A b z
  signed_label : orbitEquivAdjacent A b z hz (Quotient.mk _ boundary) = q
  motion : X.val.group
  axis_eq : liftedAxis A q.val.1 motion = boundary.axis
  inward : upstairsHalf A q.val.1 motion q.val.2 ⊆ piece X.val (D.side b) z

theorem inwardLift_exists (hz : X.val.projection z ∈ D.side b) (q : Adjacent A b) :
    Nonempty (InwardLift hz q) := by
  obtain ⟨U, hU⟩ := (orbitEquivAdjacent A b z hz).surjective q
  obtain ⟨V, rfl⟩ := Quotient.exists_rep U
  obtain ⟨k, haxis, hin⟩ := orbitEquivAdjacent_inward V hz
  have hi : q.val.1 = V.label := hU ▸ orbitEquivAdjacent_label V hz
  refine ⟨⟨V, hU, k, ?_, ?_⟩⟩
  · exact hi.symm ▸ haxis
  · rw [hi, ← hU]
    exact hin

def signedRadius (s : Bool) (r : ℝ) : ℝ := if s then r else -r

theorem signedRadius_injective (s : Bool) : Function.Injective (signedRadius s) := by
  cases s
  · exact neg_injective
  · exact Function.injective_id

theorem abs_signedRadius (s : Bool) {r : ℝ} (hr : 0 ≤ r) : |signedRadius s r| = r := by
  cases s <;> simp [signedRadius, abs_of_nonneg hr]

def rawPoint {hz : X.val.projection z ∈ D.side b} {q : Adjacent A b}
    (T : InwardLift hz q) (r t : ℝ) : ℍ :=
  (T.motion : ℍ ≃ᵢ ℍ) (chart (A.axis q.val.1) (signedRadius q.val.2 r, t))

theorem rawPoint_continuous {hz : X.val.projection z ∈ D.side b} {q : Adjacent A b}
    (T : InwardLift hz q) : Continuous (fun u : ℝ × ℝ => rawPoint T u.1 u.2) := by
  have hs (s : Bool) : Continuous (signedRadius s) := by
    cases s
    · exact continuous_neg
    · exact continuous_id
  exact (T.motion : ℍ ≃ᵢ ℍ).continuous.comp
    ((chart (A.axis q.val.1)).continuous.comp
      (((hs q.val.2).comp continuous_fst).prodMk continuous_snd))

theorem rawPoint_mem_piece {hz : X.val.projection z ∈ D.side b} {q : Adjacent A b}
    (T : InwardLift hz q) {r : ℝ} (hr : 0 < r) (hw : r < A.width) (t : ℝ) :
    rawPoint T r t ∈ piece X.val (D.side b) z := by
  apply T.inward
  refine ⟨_, ⟨(signedRadius q.val.2 r, t), ⟨?_, mem_univ _⟩, rfl⟩, rfl⟩
  cases q.val.2
  · exact ⟨neg_lt_neg hw, neg_lt_zero.mpr hr⟩
  · exact ⟨hr, hw⟩

theorem rawPoint_zero {hz : X.val.projection z ∈ D.side b} {q : Adjacent A b}
    (T : InwardLift hz q) (t : ℝ) : rawPoint T 0 t ∈ T.boundary.axis := by
  rw [← T.axis_eq]
  refine mem_image_of_mem _ ((chart_carrier _ _).mpr ?_)
  cases q.val.2 <;> simp [signedRadius]

theorem signedBoundary_disjoint (hz : X.val.projection z ∈ D.side b) {q q' : Adjacent A b}
    (hne : q ≠ q') : Disjoint (signedBoundary hz q) (signedBoundary hz q') := by
  apply disjoint_left.mpr
  rintro p ⟨U, hU, u, hu, rfl⟩ hp
  obtain ⟨V, hV, hv⟩ := (projects_into_signed_boundary_iff hz q' u).mp hp
  have he := axis_classes_eq_of_axis_eq U V (axes_eq_of_common_point U V hu hv)
  exact hne (hU.symm.trans ((congrArg (orbitEquivAdjacent A b z hz) he).trans hV))

theorem signedBoundary_outside (hz : X.val.projection z ∈ D.side b) (q : Adjacent A b)
    {p : CutPiece X.val (piece X.val (D.side b) z)} (hp : p ∈ signedBoundary hz q) :
    p ∉ cutInterior X.val (piece X.val (D.side b) z) := by
  obtain ⟨U, _, u, hu, rfl⟩ := hp
  intro hi
  have hc := (projects_into_interior_iff X.val _ u).mp hi
  exact (U.incident hu).2 ((piece_open (D.openSide b)).interior_eq.symm ▸ hc)

end Bolza.PaperSkeleton.MetricPants.CutCollarLift
