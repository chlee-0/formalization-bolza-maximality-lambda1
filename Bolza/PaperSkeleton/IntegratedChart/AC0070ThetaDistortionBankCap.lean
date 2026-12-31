/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionTwistReadout
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionPositiveDensity
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionSewnReflection
import Bolza.PaperSkeleton.IntegratedChart.ShearCapTransport

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionBankCap

open Set MeasureTheory Model Theta
open HyperbolicPants.Gluing (Pants Piece)
open MetricPants.ActualCutInputs (CutInputs)
open ThetaFamily.CuffCircle (period)
open ThetaFamily.Double (Double incl)
open ThetaFamily.DoubleTopology (incl_closedEmbedding)
open ThetaFamily.Dumbbell.RealizeCutPants (CutPants)
open ThetaFamily.OrbitSurface.ClosedDouble (closedDoubleSurface closedDoubleHomeomorph)
open ThetaFamily.OrbitSurface.ConcreteAtlas (thetaHexagon pieceCover)
open ThetaFamily.OrbitSurface.DoublePieces (pieceMap)
open PaperSkeleton.ClosedGeodesicsLoops (projection_invariant)
open ThetaChart.ProjectiveDeckCovariance (coeff)
open WPNativeBeltramiDifferential (realDet)
open WPNativeQuadraticPullback (upperExpression)
open AC0070ThetaDistortionBankParameters (planeBank_surj_open)
open AC0070ThetaDistortionCanonicalBank (canonical_bank_projects)
open AC0070ThetaDistortionFixedCut (BankWidth)
open AC0070ThetaDistortionFrames (shearMap)
open AC0070ThetaDistortionLength (intermediate)
open AC0070ThetaDistortionPantsBandCoordinates (openPantsBand)
open AC0070ThetaDistortionPositiveDensity (composition_positive_of_shear_frame)
open AC0070ThetaDistortionProjectionNull (ae_all_lifts)
open AC0070ThetaDistortionReferenceBands (band band_open_measurable)
open AC0070ThetaDistortionSewing (halfTwist)
open AC0070ThetaDistortionSewnReflection (sewnCollar)
open AC0070ThetaDistortionShear (shearCoefficient composition_hasFDerivAt)
open AC0070ThetaDistortionTwistReadout (exists_twist_readout)
open LengthTileDomain (motion)
open scoped UpperHalfPlane MatrixGroups unitInterval

local notation "K" => thetaHexagon BolzaFN.lengths
local notation "w" => (9 / 16 : ℝ)
local notation "M" => closedDoubleSurface BolzaFN.lengths
local notation "e" => closedDoubleHomeomorph BolzaFN.lengths

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {b : Bool} {cut : CutInputs D b}

/-- The differential conditions used by the chart hold at one lift of
almost every point in the sewn open bank. The estimate uses the
single shear frame over that point. -/
theorem ae_bank_cap_representatives (P : CutPants cut)
    (hL : ∀ j, l.val j = WPLeaf.bolzaLength)
    (m : ℍ ≃ᵢ ℍ) (hm : ∀ j, m ((K).vertex j) = P.G₀.hexagon.vertex j)
    (p : Point) (i : Fin 3) (hw : BankWidth cut i)
    (a c : Bool × Bool → SL(2, ℝ)) (L T : ℍ ≃ₜ ℍ)
    {k B : ℝ} (h₀ : 0 ≤ k) (h₁ : k < 1) (hShear : |shearCoefficient p i| ≤ B)
    (hReg : ∀ᵐ z : ℍ ∂(volume : Measure ℍ), DifferentiableAt ℝ (upperExpression L) (z : ℂ) ∧
      0 < realDet (fderiv ℝ (upperExpression L) (z : ℂ)) ∧ ‖coeff L (z : ℂ)‖ ≤ k) :
    let t := twist BolzaFN.point
    let u := twist (intermediate p)
    let E := band P hL m hm i hw
    (∀ j (v : Piece K), (pieceCover K t).pr (motion a j v.val) = pieceMap K t j v) →
    (∀ j (v : Piece K), (pieceCover K u).pr (motion c j v.val) = pieceMap K u j v) →
    ∀ (Q : Pants K ≃ₜ Pants K) (F : Double K t ≃ₜ Double K u),
      (∀ v, Q (E v) = E (TwistHalfBand.shear (period K i) w (halfTwist p i) v)) →
      (∀ j v, F (incl K t j v) = incl K u j (Q v)) →
      (∀ v, (M u).projection (T v) = (e u).symm (F (e t ((M t).projection v)))) →
      ∀ᵐ x ∂(PaperSkeleton.Model.volume (M u)).restrict
          ((e u) ⁻¹' sewnCollar K u (openPantsBand E)),
        ∃ z, (M u).projection (T z) = x ∧
          DifferentiableAt ℝ (upperExpression (T.trans L)) (z : ℂ) ∧
          0 < realDet (fderiv ℝ (upperExpression (T.trans L)) (z : ℂ)) ∧
          ‖coeff (T.trans L) (z : ℂ)‖ ≤ ShearCap.cap k B := by
  dsimp only
  intro ha hc Q F hQ hF hT
  let u := twist (intermediate p)
  let U := openPantsBand (band P hL m hm i hw)
  have hU : MeasurableSet U := band_open_measurable P hL m hm i hw
  have hIncl (j : Bool) : MeasurableSet (incl K u j '' U) :=
    (incl_closedEmbedding K u j).measurableEmbedding.measurableSet_image.mpr hU
  have hC : MeasurableSet ((e u) ⁻¹' sewnCollar K u U) :=
    ((hIncl false).union (hIncl true)).preimage (e u).continuous.measurable
  filter_upwards [ae_restrict_of_ae (ae_all_lifts (M u) hReg), ae_restrict_mem hC] with x hx hxC
  have hSheet : ∃ j y, y ∈ U ∧ incl K u j y = e u x := by
    change e u x ∈ sewnCollar K u U at hxC
    rcases hxC with ⟨y, hy, he⟩ | ⟨y, hy, he⟩
    · exact ⟨false, y, hy, he⟩
    · exact ⟨true, y, hy, he⟩
  obtain ⟨j, y, hy, he⟩ := hSheet
  obtain ⟨q, hq, hRead⟩ := planeBank_surj_open P hL m hm i hw hy
  obtain ⟨flip, hFrame⟩ := exists_twist_readout P hL m hm p i hw j a c ha hc Q F T hQ hF hT
  obtain ⟨z, d, α, β, hα, hβ, hz, hdT, _, hDeriv⟩ := hFrame q hq
  have hProj : (M u).projection (T z) = x := by
    rw [hz, projection_invariant, canonical_bank_projects P hL m hm i hw u j c hc hq,
      hRead, he, Homeomorph.symm_apply_apply]
  obtain ⟨hdL, hDet, hCoeff⟩ := hx (T z) hProj
  have hS : |if flip then -shearCoefficient p i else shearCoefficient p i| ≤ B := by
    cases flip <;> simpa only [Bool.false_eq_true, ite_false, ite_true, abs_neg] using hShear
  refine ⟨z, hProj, (composition_hasFDerivAt L T z hdL hdT).differentiableAt, ?_, ?_⟩
  · exact composition_positive_of_shear_frame L T z _ hα hβ hdL hdT hDet hDeriv
  · exact ShearCap.composition_cap_of_shear_frame L T z _ hα hβ
      hdL hdT hDet hDeriv h₀ h₁ hS hCoeff

#print axioms ae_bank_cap_representatives

end Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionBankCap
