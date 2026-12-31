/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.TrialPhysical.FermiCovector
import Bolza.PaperSkeleton.IntegratedChart.TrialPhysical.RuledTrialGerm
import Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.Integrals.PieceGradient

/-! Identify the pointwise kinetic row on the actual placed hexagon. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.TrialPhysical.PlacedKinetic

open HyperbolicPolygons.Hexagon (RightAngledHexagon)
open HyperbolicPolygons.Area (region)
open HyperbolicPants.Gluing
open ThetaFamily.DoubleAtlasBall (pieceInclusion)
open LengthMap (HalfLengths bolza openSq op_sq param pieceMotion height2 toC toC_im)
open LengthMap.Program (om)
open ThinPartUniformizingAction (nativeSL2)
open ThinPartFermi (lift inverse inverse_left inverse_right)
open ThinPartSourceLiftSymmetry (fermiMap fermi_lift)
open ThinPartAmbientSmoothScalar (planarGradient)
open SurfaceTheta.DoubleTrial.Integrals.PieceGradient (pieceScalar pieceEnergyDensity)
open SurfaceTheta.DoubleTrial.Integrals.ChartGradient (planarEnergy_motion)
open KYFiniteReplay.Basic (Trial)
open KYFiniteReplay.Analytic (trialColumn)
open PaperSkeleton.Theta (Triple)
open TrialSquare.Base (areaDensity sheetJet kinetic)
open RuledTrialGerm (ambientValue ambientValue_piece)
open scoped UpperHalfPlane MatrixGroups

private theorem scalar_motion {K : RightAngledHexagon} (J : HalfLengths) (a : SL(2, ℝ))
    (ha : ∀ p, nativeSL2 a p ∈ region K ↔ p ∈ region J.native)
    (g : Pants K → ℝ) (b : Bool) :
    pieceScalar g b ∘ fermiMap (nativeSL2 a) =
      fun v => ambientValue (fun p => g (pieceInclusion K b (pieceMotion a ha p)))
        (lift 1 v : ℂ) := by
  classical
  funext v
  have hL : lift 1 (fermiMap (nativeSL2 a) v) = nativeSL2 a (lift 1 v) := by
    have h : fermiMap (nativeSL2 a) v = inverse 1 (nativeSL2 a (lift 1 v)) := by
      have hv := fermi_lift (nativeSL2 a) (lift 1 v)
      rwa [inverse_left 1 one_ne_zero] at hv
    rw [h, inverse_right 1 one_ne_zero]
  change pieceScalar g b (fermiMap (nativeSL2 a) v) = _
  unfold pieceScalar
  by_cases hv : lift 1 v ∈ region J.native
  · have ht : lift 1 (fermiMap (nativeSL2 a) v) ∈ region K := by rwa [hL, ha]
    rw [dif_pos ht]
    let p : Piece J.native := ⟨lift 1 v, hv⟩
    rw [show (⟨lift 1 (fermiMap (nativeSL2 a) v), ht⟩ : Piece K) = pieceMotion a ha p
      from Subtype.ext hL]
    exact (ambientValue_piece (fun q => g (pieceInclusion K b (pieceMotion a ha q))) p).symm
  · have ht : lift 1 (fermiMap (nativeSL2 a) v) ∉ region K := by rwa [hL, ha]
    rw [dif_neg ht]
    symm
    unfold ambientValue
    refine dif_neg ?_
    rintro ⟨p, hp⟩
    exact hv ((UpperHalfPlane.coe_injective hp) ▸ p.property)

/-- The native kinetic density on the placed hexagon, including the
Jacobian weight, is the sheet kinetic integrand in each open square. -/
theorem energy_density {K : RightAngledHexagon} (J : HalfLengths) (a : SL(2, ℝ))
    (ha : ∀ p, nativeSL2 a p ∈ region K ↔ p ∈ region J.native)
    (hside : ∀ i p, (pieceMotion a ha p).val ∈ K.side i ↔ p.val ∈ J.native.side i)
    {u : Triple} {z : Trial} {f : Pants bolza.native → ℝ}
    (hf : Pullback.Reference u z f) (b : Bool) (s : TrialRows.Piece)
    {x : TrialRows.Plane} (hx : x ∈ openSq) :
    let g := Pullback.target J (pieceMotion a ha) hside f
    let p := J.pointOf (param s ⟨x, op_sq hx⟩)
    let j := sheetJet b (trialColumn u z) s x
    areaDensity J.len s x * pieceEnergyDensity g b (pieceMotion a ha p) =
      om s x * kinetic J.len s x j j := by
  let g := Pullback.target J (pieceMotion a ha) hside f
  let p := J.pointOf (param s ⟨x, op_sq hx⟩)
  let q := inverse 1 p.val
  let j := sheetJet b (trialColumn u z) s x
  obtain ⟨D, hD, hk⟩ := RuledTrialGerm.pointwise_kinetic J (pieceMotion a ha) hside hf b s hx
  have hL : (lift 1 q : ℂ) = J.Φ s x := by
    rw [show lift 1 q = p.val from inverse_right 1 one_ne_zero _]
    exact J.pointOf_param s ⟨x, op_sq hx⟩
  have hh : (lift 1 q).im ^ 2 = height2 (J.Z s x) := by
    have h := congrArg Complex.im hL
    change (lift 1 q).im = (toC (SurfaceTheta.DoubleTrial.KleinDensity.coordinates (J.Z s x))).im at h
    rw [toC_im] at h
    exact congrArg (fun t : ℝ => t ^ 2) h
  rw [← hL] at hD
  have hn := FermiCovector.gradient_norm hD
  change areaDensity J.len s x * pieceEnergyDensity g b (pieceMotion a ha p) =
    om s x * kinetic J.len s x j j
  change kinetic J.len s x j j = _ at hk
  have hEnergy : pieceEnergyDensity g b (pieceMotion a ha p) =
      height2 (J.Z s x) * (D 1 ^ 2 + D Complex.I ^ 2) := by
    unfold pieceEnergyDensity
    change let v := inverse 1 (nativeSL2 a p.val)
           let G := planarGradient (pieceScalar g b) v
           ThinPartCollarCylinder.metric 1 v.1 G G = _
    dsimp only
    rw [← fermi_lift (nativeSL2 a) p.val, planarEnergy_motion, scalar_motion J a ha g b]
    simpa only [hh] using hn
  rw [areaDensity, J.prog_Jl, hEnergy, hk]
  ring

end Bolza.PaperSkeleton.IntegratedChart.TrialPhysical.PlacedKinetic

#print axioms Bolza.PaperSkeleton.IntegratedChart.TrialPhysical.PlacedKinetic.energy_density
