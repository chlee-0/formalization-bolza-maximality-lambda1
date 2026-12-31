/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionPhysicalTwistGerm
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionBankParameters

open Set Model Theta
open PaperSkeleton.SurfaceTheta.DoubleTrial.NextStep.TransferCuffRescale (rescale)
open HyperbolicPants.Gluing (Pants)
open MetricPants.ActualCutInputs (CutInputs)
open ThetaFamily.CuffCircle (period period_pos)
open ThetaFamily.Dumbbell.RealizeCutPants (CutPants)
open ThetaFamily.OrbitSurface.ConcreteAtlas (thetaHexagon)
open ThinPartFermi (Plane)
open AC0070ThetaDistortionBankPlane
open AC0070ThetaDistortionFermiFrame (liftedShear)
open AC0070ThetaDistortionFixedCut (BankWidth)
open AC0070ThetaDistortionPantsBandCoordinates (bandCoordinates openPantsBand)
open AC0070ThetaDistortionPhysicalTwistGerm (planeBank)
open AC0070ThetaDistortionReferenceBands (band)
open scoped UpperHalfPlane unitInterval

local notation "K" => thetaHexagon BolzaFN.lengths
local notation "w" => (9 / 16 : ℝ)

/-- The real shear is onto with an inverse that leaves the physical
radius fixed. -/
theorem liftedShear_right_inv (ell a : ℝ) (q : Plane) :
    liftedShear ell w a (liftedShear ell w (-a) q) = q := by
  refine Prod.ext (show (liftedShear ell w a (liftedShear ell w (-a) q)).1 = q.1 from rfl) ?_
  change q.2 + TwistHalfBand.halfShift w (-a) q.1 / ell +
    TwistHalfBand.halfShift w a q.1 / ell = q.2
  rw [TwistHalfBand.halfShift, TwistHalfBand.halfShift, neg_mul, neg_div, add_assoc,
    neg_add_cancel, add_zero]

/-- Every point of the physical open pant band has real Fermi
parameters in its full open period cover. -/
theorem planeBank_surj_open {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
    {b : Bool} {cut : CutInputs D b} (P : CutPants cut) (hL : ∀ j, l.val j = WPLeaf.bolzaLength)
    (m : ℍ ≃ᵢ ℍ) (hm : ∀ j, m ((K).vertex j) = P.G₀.hexagon.vertex j)
    (i : Fin 3) (hw : BankWidth cut i) {y : Pants K}
    (hy : y ∈ openPantsBand (band P hL m hm i hw)) :
    ∃ q ∈ openBankPlane, planeBank P hL m hm i hw q = y := by
  obtain ⟨⟨s, r⟩, ⟨hr, hr'⟩, rfl⟩ := hy
  obtain ⟨t, ht⟩ := (rescale (by norm_num : (0 : ℝ) < 1) (period_pos K i)).surjective s
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective t
  have hw₀ : 0 < w := by norm_num
  let q : Plane := (w * r.val, u)
  have hq : q ∈ openBankPlane := by
    refine ⟨⟨mul_pos hw₀ hr, ?_⟩, mem_univ _⟩
    simpa only [mul_one] using mul_lt_mul_of_pos_left hr' hw₀
  have hrad : (bandCoordinates (period_pos K i) w (periodPoint q)).2 = r := by
    change projIcc 0 1 zero_le_one (w * r.val / w) = r
    rw [mul_div_cancel_left₀ _ hw₀.ne']
    exact projIcc_val zero_le_one r
  refine ⟨q, hq, ?_⟩
  unfold planeBank
  rw [show bandCoordinates (period_pos K i) w (periodPoint q) = (s, r) from Prod.ext ht hrad]

end Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionBankParameters
