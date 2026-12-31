/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionCanonicalShear
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionCanonicalDifferential
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionBankParameters

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionTwistReadout

open Filter Model Theta
open HyperbolicPants.Gluing (Pants Piece)
open MetricPants.ActualCutInputs (CutInputs)
open ThetaFamily.CuffCircle (period)
open ThetaFamily.Double (Double incl)
open ThetaFamily.Dumbbell.RealizeCutPants (CutPants)
open ThetaFamily.OrbitSurface.ClosedDouble (closedDoubleSurface closedDoubleHomeomorph)
open ThetaFamily.OrbitSurface.ConcreteAtlas (thetaHexagon pieceCover)
open ThetaFamily.OrbitSurface.DoublePieces (pieceMap)
open ThinPartFermi (Plane)
open ThinPartUniformizingAction (nativeSL2)
open WPNativeQuadraticPullback (upperExpression)
open AC0070ThetaDistortionBankFrame (frameOrientation)
open AC0070ThetaDistortionBankParameters (liftedShear_right_inv)
open AC0070ThetaDistortionBankPlane (fixedBankPlane openBankPlane plane_shear_mem)
open AC0070ThetaDistortionCanonicalBank (bankMotion)
open AC0070ThetaDistortionCanonicalDifferential (canonical_twist_differential)
open AC0070ThetaDistortionCanonicalShear (canonical_twist_germ)
open AC0070ThetaDistortionFermiFrame (planeFrame liftedShear)
open AC0070ThetaDistortionFixedCut (BankWidth)
open AC0070ThetaDistortionFrames (shearMap)
open AC0070ThetaDistortionLength (intermediate)
open AC0070ThetaDistortionReferenceBands (band)
open AC0070ThetaDistortionSewing (halfTwist)
open AC0070ThetaDistortionShear (shearCoefficient)
open AC0070ThetaDistortionTwistDifferential (bankExpression)
open AC0070ThetaDistortionTwistRegularity (twist_differentiable_of_bank_germ)
open LengthTileDomain (motion)
open scoped UpperHalfPlane MatrixGroups Topology unitInterval

local notation "K" => thetaHexagon BolzaFN.lengths
local notation "w" => (9 / 16 : ℝ)

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {b : Bool} {cut : CutInputs D b}

/-- Read the chosen native twist lift at any specified intermediate
Fermi phase, retaining the deck image and its exact derivative frame. -/
theorem exists_twist_readout (P : CutPants cut) (hL : ∀ j, l.val j = WPLeaf.bolzaLength)
    (m : ℍ ≃ᵢ ℍ) (hm : ∀ j, m ((K).vertex j) = P.G₀.hexagon.vertex j)
    (p : Point) (i : Fin 3) (hw : BankWidth cut i) (j : Bool)
    (a c : Bool × Bool → SL(2, ℝ)) :
    let t := twist BolzaFN.point
    let u := twist (intermediate p)
    let M := closedDoubleSurface BolzaFN.lengths t
    let N := closedDoubleSurface BolzaFN.lengths u
    (∀ k (v : Piece K), (pieceCover K t).pr (motion a k v.val) = pieceMap K t k v) →
    (∀ k (v : Piece K), (pieceCover K u).pr (motion c k v.val) = pieceMap K u k v) →
    ∀ (Q : Pants K ≃ₜ Pants K) (F : Double K t ≃ₜ Double K u) (T : ℍ ≃ₜ ℍ),
      (∀ v : AddCircle (period K i) × unitInterval,
        Q (band P hL m hm i hw v) =
          band P hL m hm i hw (TwistHalfBand.shear (period K i) w (halfTwist p i) v)) →
      (∀ k v, F (incl K t k v) = incl K u k (Q v)) →
      (∀ v, N.projection (T v) = (closedDoubleHomeomorph BolzaFN.lengths u).symm
        (F (closedDoubleHomeomorph BolzaFN.lengths t (M.projection v)))) →
      ∃ flip : Bool, ∀ q : Plane, q ∈ openBankPlane →
        ∃ (z : ℍ) (d : N.group) (α β : ℂ), α ≠ 0 ∧ β ≠ 0 ∧
          T z = (d : ℍ ≃ᵢ ℍ) (bankMotion P m i j c (fixedBankPlane P i q)) ∧
          DifferentiableAt ℝ (upperExpression T) (z : ℂ) ∧
          (∀ v, fderiv ℝ (bankExpression P i ((bankMotion P m i j c).trans (d : ℍ ≃ᵢ ℍ)))
            q (planeFrame (period K i) q.1 v) = β * frameOrientation flip v) ∧
          ∀ v, fderiv ℝ (upperExpression T) (z : ℂ) v =
            β * shearMap (if flip then -shearCoefficient p i else shearCoefficient p i) (α⁻¹ * v) := by
  dsimp only
  intro ha hc Q F T hQ hF hT
  let N := closedDoubleSurface BolzaFN.lengths (twist (intermediate p))
  let A := bankMotion P m i j a
  let B := bankMotion P m i j c
  let V := liftedShear (period K i) w (halfTwist p i)
  obtain ⟨flip, hFrame⟩ := canonical_twist_differential P hL m i
  refine ⟨flip, fun q hq => ?_⟩
  let q₀ := liftedShear (period K i) w (-halfTwist p i) q
  let z := A (fixedBankPlane P i q₀)
  have hq₀ : q₀ ∈ openBankPlane := plane_shear_mem _ _ hq
  have hV : V q₀ = q := liftedShear_right_inv (period K i) (halfTwist p i) q
  obtain ⟨G, hG, hg⟩ := canonical_twist_germ P hL m hm p i hw j a c ha hc Q hQ F T hF hT hq₀
  let d : N.group := (⟨nativeSL2 G, hG⟩ : N.group)⁻¹
  have hv : nativeSL2 G (T z) = B (fixedBankPlane P i q) := by
    have h := hg.self_of_nhds
    change nativeSL2 G (T z) = B (fixedBankPlane P i (V q₀)) at h
    rwa [hV] at h
  have hAt : T z = (d : ℍ ≃ᵢ ℍ) (B (fixedBankPlane P i q)) := by
    change T z = (nativeSL2 G).symm (B (fixedBankPlane P i q))
    rw [← hv, IsometryEquiv.symm_apply_apply]
  have hd := twist_differentiable_of_bank_germ P p i q₀ T A B (nativeSL2 G) hg
  obtain ⟨α, β, hα, hβ, _, hB, hRead⟩ := hFrame p j a c q₀ T G hg
  refine ⟨z, d, α, β, hα, hβ, hAt, hd, ?_, hRead⟩
  have hr : q₀.1 = q.1 := rfl
  change ∀ v, fderiv ℝ (bankExpression P i (B.trans (nativeSL2 G).symm))
    (V q₀) (planeFrame (period K i) q₀.1 v) = β * frameOrientation flip v at hB
  rwa [hV, hr] at hB

end Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionTwistReadout
