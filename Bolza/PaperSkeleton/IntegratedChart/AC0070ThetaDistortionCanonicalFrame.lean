/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionBankFrame
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionCanonicalBank
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionTwistDifferential
import Bolza.ThinPartNativeClassification

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionCanonicalFrame

open Model Theta ClosedGeodesics
open MetricPants.ActualCutInputs (CutInputs)
open ThetaFamily.CuffCircle (period period_eq)
open ThetaFamily.DoubleAtlasBall (pieceOrientation)
open ThetaFamily.Dumbbell.RealizeCutPants (CutPants)
open ThetaFamily.OrbitSurface.ConcreteAtlas (thetaHexagon)
open ThetaFamily.Reflection (conjugation)
open ThinPartFermi (Plane lift)
open ThinPartUniformizingAction (nativeSL2)
open ThinPartNativeClassification (classification)
open AC0070ThetaDistortionBankFrame
open AC0070ThetaDistortionBankPlane (fixedBankPlane)
open AC0070ThetaDistortionCanonicalBank (bankMotion)
open AC0070ThetaDistortionFermiFrame (planeFrame)
open AC0070ThetaDistortionFixedCut (bolza_length)
open AC0070ThetaDistortionSeamPlacement (placeCuff)
open LengthTileDomain (motion)
open scoped UpperHalfPlane MatrixGroups

local notation "K" => thetaHexagon BolzaFN.lengths

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {b : Bool} {cut : CutInputs D b}

/-- Read the bank in the native model hexagon of the fixed reference
pant before placing either sewn sheet. -/
def modelBankChart (P : CutPants cut) (m : ℍ ≃ᵢ ℍ) (i : Fin 3) (q : Plane) : ℍ :=
  m.symm ((placeCuff P i : ℍ ≃ᵢ ℍ) (fixedBankPlane P i q))

/-- The orientation bit of the developed model bank is uniform in its
real Fermi coordinates. It is determined before either placement. -/
theorem modelBankChart_frame (P : CutPants cut) (hL : ∀ j, l.val j = WPLeaf.bolzaLength)
    (m : ℍ ≃ᵢ ℍ) (i : Fin 3) :
    ∃ flip : Bool, ∀ q : Plane,
      DifferentiableAt ℝ (fun v => (modelBankChart P m i v : ℂ)) q ∧
      ∃ α : ℂ, α ≠ 0 ∧ ∀ v,
        fderiv ℝ (fun v => (modelBankChart P m i v : ℂ)) q
          (planeFrame (period K i) q.1 v) = α * frameOrientation flip v := by
  let A := cut.A.axis (cut.q i).val.1
  let r := (cut.q i).val.2
  let a := P.side₀ i
  let c := cut.s i
  let ell := translationLength X.val (cut.A.deck.element (cut.q i).val.1)
  let f (q : Plane) := lift ell (bankParameters r a c q)
  let M := ((nativeSL2 A.matrix).trans (placeCuff P i : ℍ ≃ᵢ ℍ)).trans m.symm
  have hPeriod : period K i = BolzaFN.lengths.val i :=
    period_eq BolzaFN.lengths.val BolzaFN.lengths.property i
  have hell : ell = period K i := by
    dsimp only [ell]
    rw [cut.A.deck.length, hL, hPeriod, bolza_length]
  have hEval (q : Plane) : modelBankChart P m i q = M (f q) := rfl
  obtain ⟨s, hs | hs⟩ := classification M
  · refine ⟨r == a, fun q => ?_⟩
    obtain ⟨hd, α, hα, hFrame⟩ := raw_bank_frame ell A.positive.ne' r a c q
    have he : (fun v => (modelBankChart P m i v : ℂ)) =
        fun v => (nativeSL2 s (f v) : ℂ) := by
      funext v
      exact congrArg (fun z : ℍ => (z : ℂ)) ((hEval v).trans (hs (f v)))
    rw [he, ← hell]
    exact postcompose_bank_frame ell q f s hd hα hFrame
  · refine ⟨!(r == a), fun q => ?_⟩
    obtain ⟨hd, α, hα, hFrame⟩ := raw_bank_frame ell A.positive.ne' r a c q
    obtain ⟨hd', β, hβ, hFrame'⟩ := reflect_bank_frame ell q f hd hα hFrame
    have he : (fun v => (modelBankChart P m i v : ℂ)) =
        fun v => (nativeSL2 s (conjugation (f v)) : ℂ) := by
      funext v
      exact congrArg (fun z : ℍ => (z : ℂ)) ((hEval v).trans (hs (f v)))
    rw [he, ← hell]
    exact postcompose_bank_frame ell q (conjugation ∘ f) s hd' hβ hFrame'

/-- Every sewn placement of the same model bank and every positive deck
correction preserve its frame orientation bit. -/
theorem canonical_bank_frame (P : CutPants cut) (hL : ∀ j, l.val j = WPLeaf.bolzaLength)
    (m : ℍ ≃ᵢ ℍ) (i : Fin 3) :
    ∃ flip : Bool, ∀ (j : Bool) (a : Bool × Bool → SL(2, ℝ)) (s : SL(2, ℝ)) (q : Plane),
      ∃ α : ℂ, α ≠ 0 ∧ ∀ v,
        fderiv ℝ (fun v => (nativeSL2 s (bankMotion P m i j a (fixedBankPlane P i v)) : ℂ)) q
          (planeFrame (period K i) q.1 v) = α * frameOrientation flip v := by
  obtain ⟨flip, h⟩ := modelBankChart_frame P hL m i
  refine ⟨flip, fun j a s q => ?_⟩
  obtain ⟨hd, α, hα, hFrame⟩ := h q
  have he : (fun v => (nativeSL2 s (bankMotion P m i j a (fixedBankPlane P i v)) : ℂ)) =
      fun v => (nativeSL2 (s * a (j, false)) (modelBankChart P m i v) : ℂ) := by
    funext v
    rw [nativeSL2.map_mul, IsometryEquiv.mul_apply]
    change (nativeSL2 s (motion a (j, false) (modelBankChart P m i v)) : ℂ) = _
    simp [motion, pieceOrientation]
  rw [he]
  exact (postcompose_bank_frame (period K i) q (modelBankChart P m i) (s * a (j, false))
    hd hα hFrame).2

end Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionCanonicalFrame
