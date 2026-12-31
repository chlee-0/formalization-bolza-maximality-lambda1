/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionBankCap
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionOffDensity

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionCompositeCap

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
open ThetaChart.MarkingReplacement (Fibres)
open ThetaChart.ProjectiveDeckCovariance (coeff)
open WPNativeBeltramiDifferential (realDet)
open WPNativeQuadraticPullback (upperExpression)
open AC0070ThetaDistortionBankCap (ae_bank_cap_representatives)
open AC0070ThetaDistortionFixedCut (BankWidth)
open AC0070ThetaDistortionFrames (shearMap)
open AC0070ThetaDistortionLength (intermediate)
open AC0070ThetaDistortionOffBand (derivative_of_motion_germ)
open AC0070ThetaDistortionOffDensity (ae_off_bank_motion_representatives)
open AC0070ThetaDistortionPantsBandCoordinates (openPantsBand)
open AC0070ThetaDistortionPositiveDensity (composition_positive_of_shear_frame)
open AC0070ThetaDistortionProjectionNull (ae_all_lifts)
open AC0070ThetaDistortionReferenceBands (band band_open_measurable)
open AC0070ThetaDistortionSewing (halfTwist)
open AC0070ThetaDistortionSewnReflection (sewnCollar)
open AC0070ThetaDistortionShear (shearCoefficient composition_hasFDerivAt)
open ShearCapTransport (ae_regular_of_representatives)
open LengthTileDomain (motion)
open scoped UpperHalfPlane MatrixGroups BigOperators

local notation "K" => thetaHexagon BolzaFN.lengths
local notation "w" => (9 / 16 : ℝ)
local notation "M" => closedDoubleSurface BolzaFN.lengths
local notation "e" => closedDoubleHomeomorph BolzaFN.lengths

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {b : Bool} {cut : CutInputs D b}

/-- The three sewn banks and their exterior supply a single strict
coefficient cap and positive determinant on the chosen composite lift. -/
theorem ae_regular_of_sewn_lifts (P : CutPants cut)
    (hL : ∀ i, l.val i = WPLeaf.bolzaLength)
    (m : ℍ ≃ᵢ ℍ) (hm : ∀ j, m ((K).vertex j) = P.G₀.hexagon.vertex j)
    (hw : ∀ i, BankWidth cut i) (p : Point) (a c : Bool × Bool → SL(2, ℝ))
    (L T : ℍ ≃ₜ ℍ) (Y : Surface) {k : ℝ} (h₀ : 0 < k) (h₁ : k < 1)
    (hReg : ∀ᵐ z : ℍ ∂(volume : Measure ℍ), DifferentiableAt ℝ (upperExpression L) (z : ℂ) ∧
      0 < realDet (fderiv ℝ (upperExpression L) (z : ℂ)) ∧ ‖coeff L (z : ℂ)‖ ≤ k) :
    let t := twist BolzaFN.point
    let u := twist (intermediate p)
    let E (i : Fin 3) := band P hL m hm i (hw i)
    (∀ j (v : Piece K), (pieceCover K t).pr (motion a j v.val) = pieceMap K t j v) →
    (∀ j (v : Piece K), (pieceCover K u).pr (motion c j v.val) = pieceMap K u j v) →
    Fibres (M t) Y (T.trans L) →
    ∀ (Q : Pants K ≃ₜ Pants K) (F : Double K t ≃ₜ Double K u),
      let S := ((e t).trans F).trans (e u).symm
      (∀ i v, Q (E i v) = E i (TwistHalfBand.shear (period K i) w (halfTwist p i) v)) →
      (∀ y, (∀ i, y ∉ range (E i)) → Q y = y) →
      (∀ j v, F (incl K t j v) = incl K u j (Q v)) →
      (∀ v, (M u).projection (T v) = S ((M t).projection v)) →
      MeasurePreserving S (PaperSkeleton.Model.volume (M t)) (PaperSkeleton.Model.volume (M u)) →
      ∃ cCap : ℝ, 0 < cCap ∧ cCap < 1 ∧
        ∀ᵐ z : ℍ ∂(volume : Measure ℍ),
          DifferentiableAt ℝ (upperExpression (T.trans L)) (z : ℂ) ∧
          0 < realDet (fderiv ℝ (upperExpression (T.trans L)) (z : ℂ)) ∧
          ‖coeff (T.trans L) (z : ℂ)‖ ≤ cCap := by
  dsimp only
  intro ha hc hFib Q F hQ hOff hF hT hS
  let t := twist BolzaFN.point
  let u := twist (intermediate p)
  let S := ((e t).trans F).trans (e u).symm
  let E (i : Fin 3) := band P hL m hm i (hw i)
  let C (i : Fin 3) := (e u) ⁻¹' sewnCollar K u (openPantsBand (E i))
  let B := ∑ i : Fin 3, |shearCoefficient p i|
  let cCap := ShearCap.cap k B
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hBound (i : Fin 3) : |shearCoefficient p i| ≤ B :=
    Finset.single_le_sum (fun j _ => abs_nonneg (shearCoefficient p j)) (Finset.mem_univ i)
  have hC (i : Fin 3) : MeasurableSet (C i) := by
    have hIncl (j : Bool) : MeasurableSet (incl K u j '' openPantsBand (E i)) :=
      (incl_closedEmbedding K u j).measurableEmbedding.measurableSet_image.mpr
        (band_open_measurable P hL m hm i (hw i))
    exact ((hIncl false).union (hIncl true)).preimage (e u).continuous.measurable
  let G (x : (M u).carrier) := ∃ z, (M u).projection (T z) = x ∧
    DifferentiableAt ℝ (upperExpression (T.trans L)) (z : ℂ) ∧
    0 < realDet (fderiv ℝ (upperExpression (T.trans L)) (z : ℂ)) ∧
    ‖coeff (T.trans L) (z : ℂ)‖ ≤ cCap
  have hOn : ∀ᵐ x ∂(PaperSkeleton.Model.volume (M u)).restrict (⋃ i, C i), G x := by
    rw [ae_restrict_iUnion_iff]
    intro i
    exact ae_bank_cap_representatives P hL m hm p i (hw i) a c L T h₀.le h₁
      (hBound i) hReg ha hc Q F (hQ i) hF hT
  have hOutside : ∀ᵐ x ∂(PaperSkeleton.Model.volume (M u)).restrict (⋃ i, C i)ᶜ, G x := by
    have hMotion := ae_off_bank_motion_representatives P hL m hm hw t u T a c ha hc Q F (halfTwist p)
      hQ hOff hF hT hS
    have hMeas : MeasurableSet (⋃ i, C i) := MeasurableSet.iUnion hC
    filter_upwards [ae_restrict_of_ae hMotion, ae_restrict_of_ae (ae_all_lifts (M u) hReg),
      ae_restrict_mem hMeas.compl] with x hx hLength hxOutside
    obtain ⟨z, g, hAt, hGerm⟩ := hx hxOutside
    obtain ⟨α, hα, hMotionDeriv⟩ := derivative_of_motion_germ T z g hGerm
    obtain ⟨hdL, hDet, hCoeff⟩ := hLength (T z) hAt
    have hTd := hMotionDeriv.hasFDerivAt.restrictScalars ℝ
    have hFrame (v : ℂ) : fderiv ℝ (upperExpression T) (z : ℂ) v =
        α * shearMap 0 ((1 : ℂ)⁻¹ * v) := by
      rw [hTd.fderiv]
      change v * α = _
      simp [shearMap, mul_comm]
    refine ⟨z, hAt, (composition_hasFDerivAt L T z hdL hTd.differentiableAt).differentiableAt, ?_, ?_⟩
    · exact composition_positive_of_shear_frame L T z 0 one_ne_zero hα
        hdL hTd.differentiableAt hDet hFrame
    · exact ShearCap.composition_cap_of_shear_frame L T z 0 one_ne_zero hα
        hdL hTd.differentiableAt hDet hFrame h₀.le h₁ (by simpa only [abs_zero] using hB) hCoeff
  have hAll : ∀ᵐ x ∂PaperSkeleton.Model.volume (M u), G x := by
    rw [ae_iff] at hOn hOutside ⊢
    rw [← Measure.restrict_add_restrict_compl (μ := PaperSkeleton.Model.volume (M u))
      (MeasurableSet.iUnion hC), Measure.add_apply, hOn, hOutside, add_zero]
  exact ⟨cCap, h₀.trans_le (ShearCap.le_cap h₀.le h₁ hB),
    ShearCap.cap_lt_one h₀.le h₁ hB, ae_regular_of_representatives S T
    (T.trans L) hT hS hFib hAll⟩

#print axioms ae_regular_of_sewn_lifts

end Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionCompositeCap
