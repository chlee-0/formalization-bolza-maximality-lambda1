/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.CutCollarLift
public import Bolza.PaperSkeleton.MetricPants.ActualLiftedSeamChambers
public import Bolza.PaperSkeleton.MetricPants.FermiNormalLine

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.SignedCollarRadial

open Set Topology Model Theta HyperbolicPolygons.Lines ClosedGeodesics ThinPartUniformizingAction
open MetricPants.ActualCollars MetricPants.BoundaryOrbits
open MetricPants.CutCollarLift MetricPants.FermiStrips MetricPants.FermiNormalLine
open MetricPants.LiftedSides MetricPants.SeamLiftData MetricPants.ActualLiftedSeamChambers
open Straightening.Carriers
open scoped UpperHalfPlane

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {A : Collars D} {b : Bool} {z : ℍ}
variable {hz : X.val.projection z ∈ D.side b} {q : Adjacent A b}

/-- The line of a perpendicular at a signed cuff foot has constant
angular coordinate throughout the lifted collar. -/
theorem signed_collar_perpendicular_radial (T : InwardLift hz q)
    (L P : GeodesicLine) (hL : L.carrier = T.boundary.axis) (hP : P.Perpendicular L)
    (t : ℝ) (hfoot : rawPoint T 0 t ∈ P.carrier) (r s : ℝ) :
    rawPoint T r s ∈ P.carrier ↔ s = t := by
  let a := A.axis q.val.1
  let f := nativeSL2 a.matrix
  let e := (T.motion : ℍ ≃ᵢ ℍ) * f
  have hf : f '' {w : ℍ | w.re = 0} = axisCarrier a := by
    ext u
    rw [mem_axisCarrier_iff a]
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hw' : w.re = 0 := hw
      simpa only [f, IsometryEquiv.symm_apply_apply] using hw'
    · intro hu
      exact ⟨f.symm u, hu, f.apply_symm_apply u⟩
  have he : L.carrier = e '' {w : ℍ | w.re = 0} := by
    rw [hL, ← T.axis_eq, liftedAxis, ← axisCarrier_eq_carrier a, ← hf, image_image] <;> rfl
  have hzero : signedRadius q.val.2 0 = 0 := by cases q.val.2 <;> simp [signedRadius]
  have hp : e (ThinPartFermi.lift (translationLength X.val (A.deck.element q.val.1)) (0, t)) ∈ P.carrier := by
    change e (ThinPartFermi.lift (translationLength X.val (A.deck.element q.val.1))
      (signedRadius q.val.2 0, t)) ∈ P.carrier at hfoot
    simpa only [hzero] using hfoot
  exact fermi_mem_perpendicular_iff e a.positive L P he hP t hp (signedRadius q.val.2 r) s

/-- In the incident lifted half-collar the actual seam chord cuts out
exactly one radial segment, including its boundary foot. -/
theorem signed_start_seam_band_iff (T : InwardLift hz q) (S : SeamLift A b z)
    (haxis : S.startAxis.axis = T.boundary.axis) (hne : S.startAxis.axis ≠ S.endAxis.axis)
    (t : ℝ) (ht : rawPoint T 0 t = (S.segment 0).val)
    {r : ℝ} (hr₀ : 0 ≤ r) (hr : r < A.width) (s : ℝ) :
    rawPoint T r s ∈ range (seamPath S) ↔ s = t := by
  have hfoot : rawPoint T 0 t ∈ S.line.carrier := ht.symm ▸ S.segment_on_line 0
  have hcl : rawPoint T r s ∈ closure (piece X.val (D.side b) z) := by
    rcases hr₀.eq_or_lt with he | hp
    · rw [← he]
      exact (T.boundary.incident (rawPoint_zero T s)).1
    · exact subset_closure (rawPoint_mem_piece T hp hr s)
  rw [← closed_piece_inter_lifted_seam S hz hne, mem_inter_iff, and_iff_right hcl]
  exact signed_collar_perpendicular_radial T S.startLine S.line
    (S.start_carrier.trans haxis) S.start_perp t hfoot r s

end Bolza.PaperSkeleton.MetricPants.SignedCollarRadial
