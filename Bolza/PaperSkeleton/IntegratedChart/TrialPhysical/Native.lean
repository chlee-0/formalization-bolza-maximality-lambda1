/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.TrialPhysical.Pullback
import Bolza.PaperSkeleton.IntegratedChart.TrialPhysical.Area
import Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.Integrals.Quotient

/-! Native volume, mass centering and the Dirichlet form on the actual
closed double. The folded-pants comparison uses one half of the surface
deficit, as in KY. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.TrialPhysical.Native

open MeasureTheory Set
open scoped BigOperators NNReal
open PaperSkeleton.Theta (Lengths Triple)
open KYFiniteReplay.Basic (Trial)
open HyperbolicPolygons.Hexagon (RightAngledHexagon)
open HyperbolicPants.Gluing
open ThetaFamily.Double (incl)
open ThetaFamily.DoubleAtlasBall (pieceInclusion)
open ThetaFamily.OrbitSurface.ConcreteAtlas (thetaHexagon thetaHexagon_orientation)
open ThetaFamily.OrbitSurface.ClosedDouble (closedDoubleSurface closedDoubleHomeomorph)
open ThetaFamily.OrbitSurface.DoubleArea (closedDouble_area)
open SurfaceTheta.DoubleTrial.Surface (surfaceTrial surfaceTrial_incl)
open SurfaceTheta.DoubleTrial.Integrals.Quotient
  (centeredMass pantsVariance surfaceTrial_quotient)
open SurfaceTheta.DoubleTrial.Integrals.Energy (pantsEnergy)
open LipschitzNativeH1.Admission (SourceH1 sourceVolume sourceValue sourceDirichlet volume_eq)
open LengthMap (HalfLengths Frame bolza ofLen openSq pieceMotion)
open LengthMap.Program (om Jl)
open Cuff (twist)
open Pullback (Reference target target_compatible target_square target_lipschitz)
open SquareValue (atSquare)

/-- The target placement is realized by a determinant-one motion that
keeps all six labels of the hexagon used by the actual theta surface. -/
theorem exists_marked_placement (l : Lengths) (hl : ∀ i, l.val i ≤ 3.51) :
    let J := ofLen l.val l.property hl
    ∃ e : Piece J.native ≃ᵢ Piece (thetaHexagon l),
      (∀ i p, (e p).val ∈ (thetaHexagon l).side i ↔ p.val ∈ J.native.side i) ∧
      ∀ i, (thetaHexagon l).length (cuffIndex i) = J.a i := by
  let J := ofLen l.val l.property hl
  have hlen (i : Fin 3) : (thetaHexagon l).length (cuffIndex i) = J.a i :=
    HyperbolicPants.Lengths.hexagon_length l.val l.property i
  obtain ⟨a, _, ha, hs⟩ := LengthMapOrientation.exists_native_transport J.native (thetaHexagon l)
    (fun i => (J.native_length i).trans (hlen i).symm)
    (mul_pos J.native_orientation (thetaHexagon_orientation l))
  exact ⟨pieceMotion a ha, fun i p => hs i p.val, hlen⟩

/-- The volume used for centering is the native area of the actual double. -/
theorem native_area (l : Lengths) (t : Triple) :
    (sourceVolume (closedDoubleSurface l t)).real univ = 4 * Real.pi := by
  rw [← volume_eq (closedDoubleSurface l t)]
  exact closedDouble_area l t

/-- At the same input lengths, the exact four-square area is half the
native volume of the closed double. -/
theorem square_area_eq_half_native (l : Lengths) (hl : ∀ i, l.val i ≤ 3.51) (u : Triple) :
    let J := ofLen l.val l.property hl
    (∑ s, ∫ x in openSq, 2 * om s x * Jl J.len s x) =
      (sourceVolume (closedDoubleSurface l (twist (thetaHexagon l) u))).real univ / 2 := by
  dsimp only
  rw [Area.square_area_eq_two_pi, native_area]
  ring

variable (l : Lengths) (J : HalfLengths) (e : Piece J.native ≃ᵢ Piece (thetaHexagon l))
  (hside : ∀ i p, (e p).val ∈ (thetaHexagon l).side i ↔ p.val ∈ J.native.side i)
  (hlen : ∀ i, (thetaHexagon l).length (cuffIndex i) = J.a i)

/-- The same values are read on either pants of the physical surface.
The carrier identification is the canonical homeomorphism of the closed double. -/
theorem surface_trial_square {u : Triple} {z : Trial} {f : Pants bolza.native → ℝ}
    (hf : Reference u z f) (b c : Bool) (x : Frame.Squares) :
    let t := twist (thetaHexagon l) u
    surfaceTrial l t (target J e hside f) (target_compatible J e hside hlen hf)
      ((closedDoubleHomeomorph l t).symm
        (incl (thetaHexagon l) t b (pieceInclusion (thetaHexagon l) c (e (J.pointOf x))))) =
      atSquare u z c x := by
  dsimp only
  rw [surfaceTrial_incl]
  exact target_square J e hside hf c x

/-- Admit the transported trial in full native H¹. The factor one half
converts its physical deficit to the folded-pants deficit; in particular
the pants variance already uses area `2π`. -/
theorem half_native_deficit {u : Triple} {z : Trial} {f : Pants bolza.native → ℝ}
    (hf : Reference u z f) {C : ℝ≥0} (hLip : LipschitzWith C f) :
    let t := twist (thetaHexagon l) u
    let X := closedDoubleSurface l t
    let g := target J e hside f
    ∃ v : SourceH1 X,
      (sourceValue X v =ᵐ[sourceVolume X] surfaceTrial l t g
        (target_compatible J e hside hlen hf)) ∧
      (sourceDirichlet X v v -
          (383818 / 100000 : ℝ) * centeredMass (sourceVolume X) (sourceValue X v)) / 2 =
        pantsEnergy g - (383818 / 100000 : ℝ) * pantsVariance l g := by
  obtain ⟨D, hD⟩ := target_lipschitz J e hside hLip
  obtain ⟨v, hv, hE, hM, _⟩ := surfaceTrial_quotient l (twist (thetaHexagon l) u)
    (target J e hside f) (target_compatible J e hside hlen hf) hD
  exact ⟨v, hv, by rw [hE, hM]; ring⟩

end Bolza.PaperSkeleton.IntegratedChart.TrialPhysical.Native
