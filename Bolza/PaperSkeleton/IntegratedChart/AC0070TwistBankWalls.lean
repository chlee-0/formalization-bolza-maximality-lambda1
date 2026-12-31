/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionCanonicalBank

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.AC0070TwistBankWalls

open Set Model Theta ClosedGeodesics
open HyperbolicPants.Gluing (Pants Piece)
open MetricPants.ActualCutInputs (CutInputs)
open MetricPants.CutCollarLift (signedRadius)
open MetricPants.FermiStrips (chart)
open ThetaFamily.Double (incl)
open ThetaFamily.Dumbbell.RealizeCutPants (CutPants)
open ThetaFamily.Dumbbell.RealizeMarkedCuts (angularSign)
open ThetaFamily.OrbitSurface.ClosedDouble (closedDoubleSurface closedDoubleHomeomorph)
open ThetaFamily.OrbitSurface.ConcreteAtlas (thetaHexagon pieceCover)
open ThetaFamily.OrbitSurface.DoublePieces (pieceMap)
open AC0070ThetaDistortionBankPlane (fixedBankPlane)
open AC0070ThetaDistortionCanonicalBank
  (bankMotion canonical_bank_projects_closed exists_planeBank_coordinate)
open AC0070ThetaDistortionFixedCut (BankWidth)
open AC0070ThetaDistortionPantsBandCoordinates (openPantsBand)
open AC0070ThetaDistortionPhysicalTwistGerm (planeBank)
open AC0070ThetaDistortionReferenceBands (band)
open ThinPartUniformizingAction (nativeSL2)
open LengthTileDomain (motion)
open scoped UpperHalfPlane MatrixGroups

local notation "K" => thetaHexagon BolzaFN.lengths
local notation "w" => (9 / 16 : ℝ)

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {b : Bool} {cut : CutInputs D b}

/-- Put the imaginary axis of the cuff frame in the chosen sewn sheet. -/
def frame (P : CutPants cut) (m : ℍ ≃ᵢ ℍ) (i : Fin 3) (j : Bool)
    (a : Bool × Bool → SL(2, ℝ)) : ℍ ≃ᵢ ℍ :=
  (nativeSL2 (cut.A.axis (cut.q i).val.1).matrix).trans (bankMotion P m i j a)

/-- In the cuff frame, each bank boundary satisfies `re = slope * im`. -/
def slope (cut : CutInputs D b) (i : Fin 3) (outer : Bool) : ℝ :=
  Real.sinh (signedRadius (cut.q i).val.2 (if outer then w else 0))

/-- Every point in the closed bank outside its open band lies on the
projection of a wall in the cuff frame of that sheet. -/
theorem exists_projected_wall (P : CutPants cut)
    (hL : ∀ i, l.val i = WPLeaf.bolzaLength)
    (m : ℍ ≃ᵢ ℍ) (hm : ∀ j, m ((K).vertex j) = P.G₀.hexagon.vertex j)
    (i : Fin 3) (hw : BankWidth cut i) (t : Triple) (j : Bool)
    (a : Bool × Bool → SL(2, ℝ))
    (ha : ∀ k (v : Piece K), (pieceCover K t).pr (motion a k v.val) = pieceMap K t k v)
    {y : Pants K} (hy : y ∈ range (band P hL m hm i hw))
    (hOpen : y ∉ openPantsBand (band P hL m hm i hw)) :
    ∃ (outer : Bool) (v : ℍ),
      (closedDoubleSurface BolzaFN.lengths t).projection (frame P m i j a v) =
        (closedDoubleHomeomorph BolzaFN.lengths t).symm (incl K t j y) ∧
      v.re = slope cut i outer * v.im := by
  obtain ⟨v, rfl⟩ := hy
  obtain ⟨q, hr, hcoord⟩ := exists_planeBank_coordinate i v
  have hr₀ : 0 ≤ q.1 := by rw [hr]; exact mul_nonneg (by norm_num) v.2.property.1
  have hWidth : 0 ≤ w := by norm_num
  have hr₁ : q.1 ≤ w := by
    calc
      q.1 = w * v.2.val := hr
      _ ≤ w * 1 := mul_le_mul_of_nonneg_left v.2.property.2 hWidth
      _ = w := mul_one w
  have hproj := canonical_bank_projects_closed P hL m hm i hw t j a ha q hr₀ hr₁
  have hBank : planeBank P hL m hm i hw q = band P hL m hm i hw v :=
    congrArg (band P hL m hm i hw) hcoord
  rw [hBank] at hproj
  have hbd : v.2.val = 0 ∨ v.2.val = 1 := by
    by_contra h
    push_neg at h
    exact hOpen ⟨v, ⟨lt_of_le_of_ne v.2.property.1 (Ne.symm h.1),
      lt_of_le_of_ne v.2.property.2 h.2⟩, rfl⟩
  obtain ⟨outer, hq⟩ : ∃ outer : Bool, q.1 = (if outer then w else 0) := by
    rcases hbd with hzero | hone
    · exact ⟨false, by simp [hr, hzero]⟩
    · exact ⟨true, by simp [hr, hone]⟩
  let axis := cut.A.axis (cut.q i).val.1
  let fermi : ThinPartFermi.Plane :=
    (signedRadius (cut.q i).val.2 q.1, cut.s i + angularSign (P.side₀ i) * q.2)
  let z := ThinPartFermi.lift (translationLength X.val (cut.A.deck.element (cut.q i).val.1)) fermi
  refine ⟨outer, z, ?_, ?_⟩
  · change (closedDoubleSurface BolzaFN.lengths t).projection
      (bankMotion P m i j a ((nativeSL2 axis.matrix) z)) = _
    exact hproj
  · have hRatio : z.re / z.im = Real.sinh fermi.1 := ThinPartFermi.lift_ratio _ _
    exact (div_eq_iff z.im_pos.ne').mp (by simpa only [fermi, slope, hq] using hRatio)

#print axioms exists_projected_wall

end Bolza.PaperSkeleton.IntegratedChart.AC0070TwistBankWalls
