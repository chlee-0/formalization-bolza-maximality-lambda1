/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionReferenceBands
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionPantsBandCoordinates
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionFermiFrame

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionBankPlane

open Set Model Theta
open PaperSkeleton.SurfaceTheta.DoubleTrial.NextStep.TransferCuffRescale (rescale_coe)
open MetricPants.ActualCutInputs (CutInputs)
open MetricPants.CutCollarLift (signedRadius)
open MetricPants.CutSideHomeomorph (forgetCut)
open MetricPants.FermiStrips (chart)
open MetricPants.LiftedSides (piece)
open ThetaFamily.CuffCircle (period period_pos)
open ThetaFamily.Dumbbell.RealizeCutPants (CutPants)
open ThetaFamily.Dumbbell.RealizeMarkedCuts (angularSign)
open ThetaFamily.OrbitSurface.ConcreteAtlas (thetaHexagon)
open AC0070ThetaDistortionCutCongruence (placement)
open AC0070ThetaDistortionFixedCut (BankWidth)
open AC0070ThetaDistortionReferenceBands (band band_fermi_readout)
open AC0070ThetaDistortionHalfFermi (openHalfStrip outwardShear)
open AC0070ThetaDistortionPantsBandCoordinates (bandCoordinates bandCoordinates_outwardShear)
open AC0070ThetaDistortionFermiFrame (liftedShear)
open ThinPartCollarCylinder (Cylinder)
open ThinPartFermi (Plane)
open scoped UpperHalfPlane unitInterval Topology

local notation "K" => thetaHexagon BolzaFN.lengths
local notation "w" => (9 / 16 : ℝ)

/-- Send real Fermi parameters to the unit-period cylinder. -/
def periodPoint (q : Plane) : Cylinder := (q.1, (q.2 : UnitAddCircle))

theorem periodPoint_continuous : Continuous periodPoint :=
  continuous_fst.prodMk ((AddCircle.continuous_mk' (1 : ℝ)).comp continuous_snd)

def openBankPlane : Set Plane := Ioo 0 w ×ˢ univ

theorem openBankPlane_isOpen : IsOpen openBankPlane :=
  isOpen_Ioo.prod isOpen_univ

theorem plane_shear_mem (ell a : ℝ) {q : Plane} (hq : q ∈ openBankPlane) :
    liftedShear ell w a q ∈ openBankPlane := ⟨hq.1, mem_univ _⟩

/-- Real Fermi parameters send the unwrapped half-shear to the exact
closed pants-band shear used in the sewn map. -/
theorem plane_shear_band (ell a : ℝ) (hell : 0 < ell) {q : Plane} (hq : q ∈ openBankPlane) :
    bandCoordinates hell w (periodPoint (liftedShear ell w a q)) =
      TwistHalfBand.shear ell w a (bandCoordinates hell w (periodPoint q)) := by
  have he : periodPoint (liftedShear ell w a q) = outwardShear ell w a (periodPoint q) := by
    refine Prod.ext (show (periodPoint (liftedShear ell w a q)).1 =
      (outwardShear ell w a (periodPoint q)).1 from rfl) ?_
    change ((q.2 + TwistHalfBand.halfShift w a q.1 / ell : ℝ) : UnitAddCircle) =
      (q.2 : UnitAddCircle) + ((TwistHalfBand.halfShift w a q.1 / ell : ℝ) : UnitAddCircle)
    exact AddCircle.coe_add (1 : ℝ) q.2 _
  rw [he, bandCoordinates_outwardShear hell (by norm_num : 0 < w) _ _
    (show periodPoint q ∈ openHalfStrip w from ⟨hq.1, mem_univ _⟩)]

private theorem radius_readout {ell : ℝ} (hell : 0 < ell) {q : Plane} (hq : q ∈ openBankPlane) :
    (bandCoordinates hell w (periodPoint q)).2.val = q.1 / w := by
  have hq' : q.1 / w ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hq.1.1.le (by norm_num),
      (div_le_iff₀ (by norm_num : 0 < w)).mpr (by simpa only [one_mul] using hq.1.2.le)⟩
  exact congrArg Subtype.val (projIcc_val zero_le_one (⟨q.1 / w, hq'⟩ : unitInterval))

theorem plane_band_radius_pos {ell : ℝ} (hell : 0 < ell) {q : Plane} (hq : q ∈ openBankPlane) :
    0 < (bandCoordinates hell w (periodPoint q)).2.val := by
  rw [radius_readout hell hq]
  exact div_pos hq.1.1 (by norm_num)

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {b : Bool} {cut : CutInputs D b}

/-- The fixed Bolza real Fermi chart with the bank's marked phase and sign. -/
def fixedBankPlane (P : CutPants cut) (i : Fin 3) (q : Plane) : ℍ :=
  chart (cut.A.axis (cut.q i).val.1)
    (signedRadius (cut.q i).val.2 q.1, cut.s i + angularSign (P.side₀ i) * q.2)

theorem fixedBankPlane_continuous (P : CutPants cut) (i : Fin 3) :
    Continuous (fixedBankPlane P i) := by
  have h : Continuous (fun q : Plane => signedRadius (cut.q i).val.2 q.1) := by
    cases h : (cut.q i).val.2
    · simp only [h, signedRadius, Bool.false_eq_true, if_false]
      exact (continuous_fst : Continuous (Prod.fst : Plane → ℝ)).neg
    · simpa only [h, signedRadius, if_true] using (continuous_fst : Continuous (Prod.fst : Plane → ℝ))
  exact (chart (cut.A.axis (cut.q i).val.1)).continuous.comp
    (h.prodMk (continuous_const.add (continuous_const.mul continuous_snd)))

/-- The lifted fixed chart projects to the transported pants band, in
the period-one convention used in the physical shear formula. -/
theorem fixedBankPlane_projects (P : CutPants cut) (hL : ∀ j, l.val j = WPLeaf.bolzaLength)
    (m : ℍ ≃ᵢ ℍ) (hm : ∀ j, m ((K).vertex j) = P.G₀.hexagon.vertex j) (i : Fin 3)
    (hw : BankWidth cut i) {q : Plane} (hq : q ∈ openBankPlane) :
    X.val.projection (fixedBankPlane P i q) =
      forgetCut X.val (piece X.val (D.side b) cut.z) (placement P m hm (band P hL m hm i hw
        (bandCoordinates (period_pos K i) w (periodPoint q)))) := by
  have hL0 := (period_pos K i).ne'
  have hr := radius_readout (period_pos K i) hq
  have ha : (bandCoordinates (period_pos K i) w (periodPoint q)).1 =
      ((period K i * q.2 : ℝ) : AddCircle (period K i)) := by
    dsimp only [bandCoordinates, periodPoint]
    rw [rescale_coe, div_one]
  rw [show bandCoordinates (period_pos K i) w (periodPoint q) =
      (((period K i * q.2 : ℝ) : AddCircle (period K i)),
        (bandCoordinates (period_pos K i) w (periodPoint q)).2) from Prod.ext ha rfl,
    band_fermi_readout, hr, mul_div_cancel₀ _ (by norm_num : w ≠ 0),
    mul_div_cancel_left₀ _ hL0]
  rfl

end Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionBankPlane

#print axioms Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionBankPlane.plane_shear_band

#print axioms Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionBankPlane.fixedBankPlane_continuous

#print axioms Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionBankPlane.fixedBankPlane_projects
