/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.TrialPhysical.PlacedKinetic
import Bolza.PaperSkeleton.IntegratedChart.TrialPhysical.SquareMeasure
import Bolza.PaperSkeleton.IntegratedChart.TrialSquare.Native

/-! The exact KY ruled-square readout for a native placed hexagon. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.TrialPhysical.MarkedSheet

open MeasureTheory
open scoped UpperHalfPlane MatrixGroups
open HyperbolicPolygons.Hexagon (RightAngledHexagon)
open HyperbolicPolygons.Area (region)
open HyperbolicPants.Gluing
open ThetaFamily.DoubleAtlasBall (pieceInclusion)
open LengthMap (HalfLengths bolza op_open op_sq param pieceMotion)
open LengthMap.Program (om)
open ThinPartUniformizingAction (nativeSL2)
open KYFiniteReplay.Basic (Trial)
open KYFiniteReplay.Analytic (trialColumn)
open PaperSkeleton.Theta (Triple)
open SurfaceTheta.DoubleTrial.Integrals.PieceGradient (pieceEnergyDensity)
open TrialSquare.Base (areaDensity blockJet sheetJet Int4)
open TrialSquare.Native (Sheet)
open RuledTrialGerm (ambientValue ambientValue_piece)

/-- Native area of the length hexagon expressed on the complex plane. -/
def lengthArea (J : HalfLengths) : Measure ℂ :=
  Measure.map UpperHalfPlane.coe ((volume : Measure ℍ).restrict (region J.native))

private theorem chart_weight (s : TrialRows.Piece) (x : TrialRows.Plane) :
    om s x = HalfLengths.ω s x := by cases s <;> rfl

private theorem value_jet (u : Triple) (z : Trial) (b : Bool) (s : TrialRows.Piece)
    (x : TrialRows.Plane) : SquareValue.value u z b s x = (sheetJet b (trialColumn u z) s x).1 := by
  cases b <;> simp [SquareValue.value, SquareValue.sheetSign, sheetJet, blockJet, sub_eq_add_neg]

/-- The same native area measure governs the square readout of the trial
values and the Dirichlet energy on the marked sheet. -/
def sheet {K : RightAngledHexagon} (J : HalfLengths) (a : SL(2, ℝ))
    (ha : ∀ p, nativeSL2 a p ∈ region K ↔ p ∈ region J.native)
    (hside : ∀ i p, (pieceMotion a ha p).val ∈ K.side i ↔ p.val ∈ J.native.side i)
    {u : Triple} {z : Trial} {f : Pants bolza.native → ℝ}
    (hf : Pullback.Reference u z f) (b : Bool) :
    Sheet (lengthArea J) J.len (trialColumn u z) b where
  chart := J.Φ
  value := ambientValue (fun p =>
    Pullback.target J (pieceMotion a ha) hside f (pieceInclusion K b (pieceMotion a ha p)))
  energy := ambientValue (fun p =>
    pieceEnergyDensity (Pullback.target J (pieceMotion a ha) hside f) b (pieceMotion a ha p))
  changeVariables g hg := by
    have hg' : IntegrableOn (fun p : ℍ => g (p : ℂ)) (region J.native) :=
      UpperHalfPlane.measurableEmbedding_coe.integrable_map_iff.mp hg
    obtain ⟨hi, he⟩ := SquareMeasure.integral_region J g hg'
    refine ⟨fun s => ?_, ?_⟩
    · simpa only [areaDensity, chart_weight, J.prog_Jl] using hi s
    · rw [lengthArea, UpperHalfPlane.measurableEmbedding_coe.integral_map]
      simpa only [Int4, areaDensity, chart_weight, J.prog_Jl] using he
  value_eq s :=
    (ae_restrict_mem op_open.measurableSet).mono fun x hx =>
      (RuledTrialGerm.read_square J (pieceMotion a ha) hside hf b s (op_sq hx)).trans
        (value_jet u z b s x)
  energy_eq s := by
    filter_upwards [ae_restrict_mem op_open.measurableSet] with x hx
    let p := J.pointOf (param s ⟨x, op_sq hx⟩)
    have hp : ((p.val : ℍ) : ℂ) = J.Φ s x := J.pointOf_param s ⟨x, op_sq hx⟩
    rw [← hp, ambientValue_piece]
    exact PlacedKinetic.energy_density J a ha hside hf b s hx

end Bolza.PaperSkeleton.IntegratedChart.TrialPhysical.MarkedSheet

#print axioms Bolza.PaperSkeleton.IntegratedChart.TrialPhysical.MarkedSheet.sheet
