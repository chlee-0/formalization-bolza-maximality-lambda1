/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionFixedCut
import Bolza.PaperSkeleton.MetricPants.SystolicTubeChart
import Bolza.PaperSkeleton.MetricPants.LorentzLineMotion
import Bolza.CoarseCompactReduction.Deform.AxisReflection
import Mathlib.Tactic.FinCases

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionSeamPlacement

open Set Model Theta ClosedGeodesics
open PaperSkeleton.ClosedGeodesicsLoops (projection_invariant)
open HyperbolicPolygons.Hexagon
open HyperbolicPolygons.Coordinates (form_comm)
open HyperbolicPants.Gluing
open Straightening.Carriers (carrier)
open MetricPants.ActualCutInputs (CutInputs)
open MetricPants.ActualSideGluingMotion (fixing_two_on_line)
open MetricPants.BoundaryOrbits (liftedAxis)
open MetricPants.CutCollarLift (rawPoint signedRadius)
open MetricPants.CutPieceCover (translateAxis)
open MetricPants.FermiStrips (chart)
open MetricPants.LiftedSides (piece mem_stabilizer)
open MetricPants.LorentzLineMotion (transportLine transportLine_carrier transportLine_perpendicular)
open MetricPants.SignedCuffWalkArc (cuffWalkParameter)
open MetricPants.SystolicTubeChart (nativeMap nativeMap_apply)
open ThetaFamily.Dumbbell.RealizeCutPants (CutPants)
open ThetaFamily.Reflection (reflect)
open ThetaFamily.ReflectionNormal (reflect_fixed)
open CoarseCompactReduction.Deform.AxisReflection (mem_of_reflect_fixed)
open AC0070ThetaDistortionFixedCut (BankWidth)
open scoped UpperHalfPlane unitInterval

private theorem before_cuff (i : Fin 3) : seamIndex (i - 1) + 1 = cuffIndex i := by
  fin_cases i <;> decide +kernel

/-- Moving a developed side transports its reflection and no other
isometry fixing that side pointwise. -/
private theorem reflection_transport (H : RightAngledHexagon) (i : Fin 6) (e : ℍ ≃ᵢ ℍ) :
    e * reflect (H.line i) * e.symm = reflect (transportLine e (H.line i)) := by
  let L := H.line i
  let R := e * reflect L * e.symm
  have hf (v : ℍ) (hv : v ∈ L.carrier) : R (e v) = e v := by
    simp only [R, IsometryEquiv.mul_apply, e.symm_apply_apply, reflect_fixed L hv]
  have h₀ : e (H.vertex i) ∈ (transportLine e L).carrier :=
    (transportLine_carrier e L).symm ▸ mem_image_of_mem e (H.start_mem i)
  have h₁ : e (H.vertex (i + 1)) ∈ (transportLine e L).carrier :=
    (transportLine_carrier e L).symm ▸ mem_image_of_mem e (H.end_mem i)
  have hn : e (H.vertex i) ≠ e (H.vertex (i + 1)) := by
    intro he
    exact (H.length_pos i).ne' (dist_eq_zero.mpr (e.injective he))
  rcases fixing_two_on_line (transportLine e L) R h₀ h₁ hn
    (hf _ (H.start_mem i)) (hf _ (H.end_mem i)) with he | he
  · have hIndex₀ : i + 2 ≠ i := by fin_cases i <;> decide +kernel
    have hIndex₁ : i + 2 ≠ i + 1 := by fin_cases i <;> decide +kernel
    have hh := congrArg (fun A : ℍ ≃ᵢ ℍ => A (e (H.vertex (i + 2)))) he
    change e (reflect L (e.symm (e (H.vertex (i + 2))))) = e (H.vertex (i + 2)) at hh
    rw [e.symm_apply_apply] at hh
    exact False.elim ((H.strict_side i (i + 2) hIndex₀ hIndex₁).ne
      (mem_of_reflect_fixed L (e.injective hh)))
  · exact he

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {b : Bool} {cut : CutInputs D b}

/-- The deck motion placing a native cuff into the first developed hexagon. -/
def placeCuff (P : CutPants cut) (i : Fin 3) : X.val.group :=
  (P.G₀.cyclic.located.cuffDeck i).val * (cut.T (cut.q i)).motion

private theorem placed_cuff_axis (P : CutPants cut) (i : Fin 3) :
    (P.G₀.hexagon.line (cuffIndex i)).carrier =
      (placeCuff P i : ℍ ≃ᵢ ℍ) '' carrier (cut.A.deck.element (cut.q i).val.1) := by
  let d := P.G₀.cyclic.located.cuffDeck i
  let T := cut.T (cut.q i)
  rw [P.G₀.cuff_support]
  change (d.val : ℍ ≃ᵢ ℍ) '' T.boundary.axis = _
  rw [← T.axis_eq, liftedAxis, image_image]
  rfl

private theorem placed_start_foot (P : CutPants cut) (i : Fin 3) :
    P.G₀.hexagon.vertex (cuffIndex i) =
      (placeCuff P i : ℍ ≃ᵢ ℍ)
        (chart (cut.A.axis (cut.q i).val.1) (0, if P.side₀ i then cut.s i + 1 else cut.s i)) := by
  let G := P.G₀
  let B := G.cyclic.located
  rw [G.vertex_eq]
  change (B.walk.edge (cuffIndex i) 0).val = _
  rw [B.cuff_eq]
  change ((B.cuffDeck i).val : ℍ ≃ᵢ ℍ)
      (rawPoint (cut.T (cut.q i)) 0 (cuffWalkParameter (cut.s i) (cut.t i) (P.side₀ i) 0)) = _
  rw [cuffWalkParameter, show (0 : unitInterval).val = 0 from rfl,
    sub_zero, one_mul, zero_mul, add_zero]
  change (placeCuff P i : ℍ ≃ᵢ ℍ)
      (chart (cut.A.axis (cut.q i).val.1)
        (signedRadius (cut.q i).val.2 0, if P.side₀ i then cut.s i + 1 else cut.s i)) = _
  rw [show signedRadius (cut.q i).val.2 0 = 0 by cases (cut.q i).val.2 <;> simp [signedRadius]]

/-- Relative to the same deck placement as the cuff, the initial seam of the
developed first hexagon has the signed phase of the reference cut modulo one. -/
theorem placed_seam_project_reflect_of_upstream (P : CutPants cut) (i : Fin 3)
    (project_reflect :
      ∀ {Y : Surface} {g : Y.group} (a : AxisData Y g)
        (A L : HyperbolicPolygons.Lines.GeodesicLine),
        A.carrier = carrier g → A.Perpendicular L → ∀ t : ℝ,
        chart a (0, t) ∈ L.carrier → ∀ r s : ℝ,
        Y.projection (reflect L (chart a (r, s))) =
          nativeMap a (r, ((2 * t : ℝ) : UnitAddCircle) - (s : UnitAddCircle))) (r s : ℝ) :
    let a := cut.A.axis (cut.q i).val.1
    X.val.projection (reflect (P.G₀.hexagon.line (seamIndex (i - 1)))
      ((placeCuff P i : ℍ ≃ᵢ ℍ) (chart a (r, s)))) =
      nativeMap a (r, ((2 * cut.s i : ℝ) : UnitAddCircle) - (s : UnitAddCircle)) := by
  let H := P.G₀.hexagon
  let d := placeCuff P i
  let e : ℍ ≃ᵢ ℍ := (d : ℍ ≃ᵢ ℍ).symm
  let A := H.line (cuffIndex i)
  let L := H.line (seamIndex (i - 1))
  let t := if P.side₀ i then cut.s i + 1 else cut.s i
  let a := cut.A.axis (cut.q i).val.1
  have hAxis : (transportLine e A).carrier = carrier (cut.A.deck.element (cut.q i).val.1) := by
    rw [transportLine_carrier, show A.carrier = _ from placed_cuff_axis P i, image_image]
    have he : (fun z => e ((placeCuff P i : ℍ ≃ᵢ ℍ) z)) = id :=
      funext fun z => (d : ℍ ≃ᵢ ℍ).symm_apply_apply z
    rw [he, image_id]
  have hPerp : A.Perpendicular L := by
    change (H.line (cuffIndex i)).Perpendicular (H.line (seamIndex (i - 1)))
    rw [← before_cuff i]
    exact (form_comm _ _).trans (H.right_angle (seamIndex (i - 1)))
  have hFoot : chart a (0, t) ∈ (transportLine e L).carrier := by
    rw [transportLine_carrier]
    refine ⟨H.vertex (cuffIndex i), ?_, ?_⟩
    · rw [← before_cuff i]
      exact H.end_mem (seamIndex (i - 1))
    · change e (H.vertex (cuffIndex i)) = _
      rw [placed_start_foot, show e = (d : ℍ ≃ᵢ ℍ).symm from rfl,
        IsometryEquiv.symm_apply_apply]
  have hR := project_reflect a (transportLine e A) (transportLine e L) hAxis
    ((transportLine_perpendicular e A L).mpr hPerp) t hFoot r s
  have hMove := congrArg (fun M : ℍ ≃ᵢ ℍ => M (chart a (r, s)))
    (reflection_transport H (seamIndex (i - 1)) e)
  change e (reflect L ((d : ℍ ≃ᵢ ℍ) (chart a (r, s)))) =
    reflect (transportLine e L) (chart a (r, s)) at hMove
  have hPhase : ((2 * t : ℝ) : UnitAddCircle) = ((2 * cut.s i : ℝ) : UnitAddCircle) := by
    dsimp only [t]
    cases P.side₀ i
    · rfl
    · change ((2 * (cut.s i + 1) : ℝ) : UnitAddCircle) = _
      rw [show 2 * (cut.s i + 1) = (2 * cut.s i + 1) + 1 by ring, AddCircle.coe_add_period,
        AddCircle.coe_add_period]
  change X.val.projection (reflect L ((d : ℍ ≃ᵢ ℍ) (chart a (r, s)))) = _
  rw [← projection_invariant X.val d⁻¹ (reflect L ((d : ℍ ≃ᵢ ℍ) (chart a (r, s)))),
    show ((d⁻¹ : X.val.group) : ℍ ≃ᵢ ℍ) = e from rfl, hMove, hR, hPhase]

/-- The real Fermi point remains inside the fixed open pant after its
deck placement at the first developed hexagon. -/
theorem placeCuff_mem_piece (P : CutPants cut) (hL : ∀ j, l.val j = WPLeaf.bolzaLength)
    (i : Fin 3) (hw : BankWidth cut i) (r s : ℝ) (hr : 0 < r) (hrw : r ≤ 9 / 16) :
    (placeCuff P i : ℍ ≃ᵢ ℍ) (chart (cut.A.axis (cut.q i).val.1) (signedRadius (cut.q i).val.2 r, s))
      ∈ piece X.val (D.side b) cut.z := by
  let d := P.G₀.cyclic.located.cuffDeck i
  have hraw := MetricPants.BolzaInwardBand.rawPoint_mem_piece P hL i hw hr hrw s
  have hi : (d.val : ℍ ≃ᵢ ℍ) (rawPoint (cut.T (cut.q i)) r s) ∈
      (d.val : ℍ ≃ᵢ ℍ) '' piece X.val (D.side b) cut.z := mem_image_of_mem _ hraw
  rw [(mem_stabilizer d.val _).mp d.property] at hi
  exact hi

end Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionSeamPlacement
