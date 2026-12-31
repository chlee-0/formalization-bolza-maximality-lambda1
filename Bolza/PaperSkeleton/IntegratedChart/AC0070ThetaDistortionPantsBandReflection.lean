/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionReferenceBands
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionSeamPlacement
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionSeamContinuation
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionPantsBandCoordinates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionPantsBandReflection

open Set Model Theta ClosedGeodesics
open PaperSkeleton.ClosedGeodesicsLoops (projection_invariant)
open Straightening.Carriers (carrier)
open HyperbolicPolygons.Lines (GeodesicLine)
open HyperbolicPants.Gluing (Pants left right range_left_union_right seamIndex)
open MetricPants.ActualCutInputs (CutInputs)
open MetricPants.CutCollarLift (signedRadius)
open MetricPants.FermiStrips (chart)
open MetricPants.LiftedSides (piece piece_mem_projects)
open MetricPants.SystolicTubeChart (nativeMap nativeMap_apply)
open ThetaFamily.CuffCircle (period)
open ThetaFamily.DoubleAtlasBall (pieceInclusion)
open ThetaFamily.DoubleDecomposition.PantsInterior (pantsCuffs)
open ThetaFamily.Dumbbell.RealizeCutPants (CutPants)
open ThetaFamily.Dumbbell.RealizeMarkedCuts (angularSign)
open ThetaFamily.OrbitSurface.ConcreteAtlas (thetaHexagon)
open ThetaFamily.Reflection (reflect)
open ThetaFamily.Symmetry.PantsCongruence (seamReflection seamReflection_incl)
open AC0070ThetaDistortionFixedCut (BankWidth)
open AC0070ThetaDistortionReferenceBands (band band_fermi_readout band_positive_in_cut)
open AC0070ThetaDistortionPantsBandCoordinates (openPantsBand)
open AC0070ThetaDistortionCutPantsReflection
open AC0070ThetaDistortionCutArea (projectPant)
open AC0070ThetaDistortionSeamPlacement
open AC0070ThetaDistortionSeamContinuation (sideReflection_eq_developed_seam)
open scoped UpperHalfPlane unitInterval

local notation "K" => thetaHexagon BolzaFN.lengths
local notation "w" => (9 / 16 : ℝ)

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {b : Bool} {cut : CutInputs D b}

theorem band_positive_off_cuffs (P : CutPants cut) (hL : ∀ j, l.val j = WPLeaf.bolzaLength)
    (m : ℍ ≃ᵢ ℍ) (hm : ∀ j, m ((K).vertex j) = P.G₀.hexagon.vertex j)
    (i : Fin 3) (hw : BankWidth cut i) (s : AddCircle (period K i)) (r : unitInterval) (hr : 0 < r.val) :
    band P hL m hm i hw (s, r) ∈ (pantsCuffs K)ᶜ :=
  (pantsOpen_iff_openCutPant P m hm _).mpr (band_positive_in_cut P hL m hm i hw s r hr)

private theorem projection_reflected_bank (P : CutPants cut) (hL : ∀ j, l.val j = WPLeaf.bolzaLength)
    (m : ℍ ≃ᵢ ℍ) (hm : ∀ j, m ((K).vertex j) = P.G₀.hexagon.vertex j)
    (i : Fin 3) (hw : BankWidth cut i)
    (project_reflect :
      ∀ {Y : Surface} {g : Y.group} (a : AxisData Y g) (A L : GeodesicLine),
        A.carrier = carrier g → A.Perpendicular L → ∀ t : ℝ,
        chart a (0, t) ∈ L.carrier → ∀ r s : ℝ,
        Y.projection (reflect L (chart a (r, s))) =
          nativeMap a (r, ((2 * t : ℝ) : UnitAddCircle) - (s : UnitAddCircle)))
    (s : ℝ) (r : unitInterval) :
    let a := cut.A.axis (cut.q i).val.1
    let u := (signedRadius (cut.q i).val.2 (w * r.val),
      cut.s i + angularSign (P.side₀ i) * (s / period K i))
    X.val.projection (reflect (P.G₀.hexagon.line (seamIndex (i - 1)))
        ((placeCuff P i : ℍ ≃ᵢ ℍ) (chart a u))) =
      projectPant P m hm (band P hL m hm i hw (-(s : AddCircle (period K i)), r)) := by
  dsimp only
  rw [placed_seam_project_reflect_of_upstream P i project_reflect, ← AddCircle.coe_sub, nativeMap_apply]
  change _ = MetricPants.CutSideHomeomorph.forgetCut X.val _
    (AC0070ThetaDistortionCutCongruence.placement P m hm
      (band P hL m hm i hw (-(s : AddCircle (period K i)), r)))
  rw [← AddCircle.coe_neg, band_fermi_readout]
  have he : 2 * cut.s i - (cut.s i + angularSign (P.side₀ i) * (s / period K i)) =
      cut.s i + angularSign (P.side₀ i) * (-s / period K i) := by rw [neg_div]; ring
  rw [he]

/-- The actual pants seam reflection fixes the outward radius and reverses
the marked cuff arclength throughout the open physical bank. -/
theorem seamReflection_band_of_upstream (P : CutPants cut) (hL : ∀ j, l.val j = WPLeaf.bolzaLength)
    (m : ℍ ≃ᵢ ℍ) (hm : ∀ j, m ((K).vertex j) = P.G₀.hexagon.vertex j)
    (i : Fin 3) (hw : BankWidth cut i)
    (project_reflect :
      ∀ {Y : Surface} {g : Y.group} (a : AxisData Y g) (A L : GeodesicLine),
        A.carrier = carrier g → A.Perpendicular L → ∀ t : ℝ,
        chart a (0, t) ∈ L.carrier → ∀ r s : ℝ,
        Y.projection (reflect L (chart a (r, s))) =
          nativeMap a (r, ((2 * t : ℝ) : UnitAddCircle) - (s : UnitAddCircle)))
    (s : AddCircle (period K i)) (r : unitInterval) (hr : 0 < r.val) :
    seamReflection K (band P hL m hm i hw (s, r)) = band P hL m hm i hw (-s, r) := by
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective s
  let x := band P hL m hm i hw ((s : AddCircle (period K i)), r)
  let y := band P hL m hm i hw (-(s : AddCircle (period K i)), r)
  let t := cut.s i + angularSign (P.side₀ i) * (s / period K i)
  let a := cut.A.axis (cut.q i).val.1
  let z := (placeCuff P i : ℍ ≃ᵢ ℍ) (chart a (signedRadius (cut.q i).val.2 (w * r.val), t))
  have hw0 : 0 < w := by norm_num
  have hz : z ∈ piece X.val (D.side b) cut.z :=
    placeCuff_mem_piece P hL i hw _ _ (mul_pos hw0 hr) (mul_le_of_le_one_right hw0.le r.property.2)
  let x' : ↥((pantsCuffs K)ᶜ) :=
    ⟨x, band_positive_off_cuffs P hL m hm i hw (s : AddCircle (period K i)) r hr⟩
  let y' : ↥((pantsCuffs K)ᶜ) :=
    ⟨y, band_positive_off_cuffs P hL m hm i hw (-(s : AddCircle (period K i))) r hr⟩
  have hz' : (⟨X.val.projection z, piece_mem_projects hz⟩ : D.side b) = openPlacement P m hm x' := by
    apply Subtype.ext
    rw [openPlacement_val]
    change X.val.projection z = MetricPants.CutSideHomeomorph.forgetCut X.val _
      (AC0070ThetaDistortionCutCongruence.placement P m hm (band P hL m hm i hw
        ((s : AddCircle (period K i)), r)))
    rw [band_fermi_readout]
    exact projection_invariant X.val (placeCuff P i) _
  have he := sideReflection_eq_developed_seam P m hm (i - 1) hz
  rw [hz', sideReflection_openPlacement] at he
  have hρ : projectPant P m hm (seamReflection K x) = projectPant P m hm y :=
    he.trans (projection_reflected_bank P hL m hm i hw project_reflect s r)
  let x'' : ↥((pantsCuffs K)ᶜ) := ⟨seamReflection K x, (seamReflection_open x).mp x'.property⟩
  have hE : openPlacement P m hm x'' = openPlacement P m hm y' := by
    apply Subtype.ext
    rw [openPlacement_val, openPlacement_val]
    exact hρ
  exact congrArg Subtype.val ((openPlacement P m hm).injective hE)

private theorem seamReflection_involutive : Function.Involutive (seamReflection K) := by
  intro x
  have hx : x ∈ range (left K) ∪ range (right K) := by
    rw [range_left_union_right]
    exact mem_univ _
  have h (c : Bool) (q : HyperbolicPants.Gluing.Piece K) :
      seamReflection K (seamReflection K (pieceInclusion K c q)) = pieceInclusion K c q := by
    rw [seamReflection_incl, seamReflection_incl, Bool.not_not]
  rcases hx with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · exact h false q
  · exact h true q

/-- The open bank is invariant under the actual pants reflection, so its
restriction supplies the measure-preserving reflection on each sheet. -/
theorem openPantsBand_reflection_of_upstream (P : CutPants cut)
    (hL : ∀ j, l.val j = WPLeaf.bolzaLength)
    (m : ℍ ≃ᵢ ℍ) (hm : ∀ j, m ((K).vertex j) = P.G₀.hexagon.vertex j)
    (i : Fin 3) (hw : BankWidth cut i)
    (project_reflect :
      ∀ {Y : Surface} {g : Y.group} (a : AxisData Y g) (A L : GeodesicLine),
        A.carrier = carrier g → A.Perpendicular L → ∀ t : ℝ,
        chart a (0, t) ∈ L.carrier → ∀ r s : ℝ,
        Y.projection (reflect L (chart a (r, s))) =
          nativeMap a (r, ((2 * t : ℝ) : UnitAddCircle) - (s : UnitAddCircle))) :
    let B := openPantsBand (band P hL m hm i hw)
    B ⊆ (pantsCuffs K)ᶜ ∧ seamReflection K ⁻¹' B = B := by
  let B := openPantsBand (band P hL m hm i hw)
  have hSub : B ⊆ (pantsCuffs K)ᶜ := by
    rintro _ ⟨⟨s, r⟩, hr, rfl⟩
    exact band_positive_off_cuffs P hL m hm i hw s r hr.1
  have hR : MapsTo (seamReflection K) B B := by
    rintro _ ⟨⟨s, r⟩, hr, rfl⟩
    rw [seamReflection_band_of_upstream P hL m hm i hw project_reflect s r hr.1]
    exact ⟨(-s, r), hr, rfl⟩
  refine ⟨hSub, Set.Subset.antisymm ?_ hR⟩
  intro x hx
  exact seamReflection_involutive x ▸ hR hx

end Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionPantsBandReflection

#print axioms Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionPantsBandReflection.openPantsBand_reflection_of_upstream
