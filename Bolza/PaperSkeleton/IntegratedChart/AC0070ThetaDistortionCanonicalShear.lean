/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionCanonicalBank
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionTwistDifferential

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionCanonicalShear

open Filter Set Model Theta
open HyperbolicPants.Gluing (Pants Piece)
open MetricPants.ActualCutInputs (CutInputs)
open ThetaFamily.CuffCircle (period period_pos)
open ThetaFamily.Double (Double incl)
open ThetaFamily.Dumbbell.RealizeCutPants (CutPants)
open ThetaFamily.OrbitSurface.ClosedDouble (closedDoubleSurface closedDoubleHomeomorph)
open ThetaFamily.OrbitSurface.ConcreteAtlas (thetaHexagon pieceCover)
open ThetaFamily.OrbitSurface.DoublePieces (pieceMap)
open ThinPartFermi (Plane)
open ThinPartUniformizingAction (nativeSL2)
open AC0070ThetaDistortionBankPlane
open AC0070ThetaDistortionCanonicalBank
open AC0070ThetaDistortionFermiFrame (liftedShear halfTwist_hasFDerivAt)
open AC0070ThetaDistortionFixedCut (BankWidth)
open AC0070ThetaDistortionLength (intermediate)
open AC0070ThetaDistortionLiftGerm (twist_lift_germ)
open AC0070ThetaDistortionPantsBandCoordinates (bandCoordinates)
open AC0070ThetaDistortionPhysicalTwistGerm (planeBank)
open AC0070ThetaDistortionReferenceBands (band)
open AC0070ThetaDistortionSewing (halfTwist)
open LengthTileDomain (motion)
open scoped UpperHalfPlane MatrixGroups Topology unitInterval

local notation "K" => thetaHexagon BolzaFN.lengths
local notation "w" => (9 / 16 : ℝ)

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {b : Bool} {cut : CutInputs D b}

/-- For the chosen sewn twist lift, both motions in its local shear
germ come from the same fixed cut and corresponding first hexagon. -/
theorem canonical_twist_germ (P : CutPants cut) (hL : ∀ j, l.val j = WPLeaf.bolzaLength)
    (m : ℍ ≃ᵢ ℍ) (hm : ∀ j, m ((K).vertex j) = P.G₀.hexagon.vertex j)
    (p : Point) (i : Fin 3) (hw : BankWidth cut i) (j : Bool)
    (a c : Bool × Bool → SL(2, ℝ))
    (ha : ∀ k (v : Piece K),
      (pieceCover K (twist BolzaFN.point)).pr (motion a k v.val) = pieceMap K (twist BolzaFN.point) k v)
    (hc : ∀ k (v : Piece K),
      (pieceCover K (twist (intermediate p))).pr (motion c k v.val) =
        pieceMap K (twist (intermediate p)) k v)
    (Q : Pants K ≃ₜ Pants K)
    (hQ : ∀ v : AddCircle (period K i) × unitInterval,
      Q (band P hL m hm i hw v) =
        band P hL m hm i hw (TwistHalfBand.shear (period K i) w (halfTwist p i) v))
    (F : Double K (twist BolzaFN.point) ≃ₜ Double K (twist (intermediate p))) (T : ℍ ≃ₜ ℍ)
    (hF : ∀ k v, F (incl K (twist BolzaFN.point) k v) =
      incl K (twist (intermediate p)) k (Q v))
    (hT : ∀ v, (closedDoubleSurface BolzaFN.lengths (twist (intermediate p))).projection (T v) =
      (closedDoubleHomeomorph BolzaFN.lengths (twist (intermediate p))).symm
        (F (closedDoubleHomeomorph BolzaFN.lengths (twist BolzaFN.point)
          ((closedDoubleSurface BolzaFN.lengths (twist BolzaFN.point)).projection v))))
    {q : Plane} (hq : q ∈ openBankPlane) :
    ∃ G : SL(2, ℝ),
      nativeSL2 G ∈ (closedDoubleSurface BolzaFN.lengths (twist (intermediate p))).group ∧
      (fun v => nativeSL2 G (T (bankMotion P m i j a (fixedBankPlane P i v)))) =ᶠ[𝓝 q]
        fun v => bankMotion P m i j c
          (fixedBankPlane P i (liftedShear (period K i) w (halfTwist p i) v)) := by
  let t := twist BolzaFN.point
  let u := twist (intermediate p)
  let M := closedDoubleSurface BolzaFN.lengths t
  let N := closedDoubleSurface BolzaFN.lengths u
  let S := (closedDoubleHomeomorph BolzaFN.lengths u).symm ∘ F ∘
    closedDoubleHomeomorph BolzaFN.lengths t
  let V := liftedShear (period K i) w (halfTwist p i)
  let e := fixedBankPlane P i
  let f := bankMotion P m i j a ∘ e
  let g := bankMotion P m i j c ∘ e ∘ V
  have hV : ContinuousAt V q := (halfTwist_hasFDerivAt (period K i) p i q).continuousAt
  have hf : ContinuousAt f q :=
    (bankMotion P m i j a).continuous.continuousAt.comp (fixedBankPlane_continuous P i).continuousAt
  have hg : ContinuousAt g q := (bankMotion P m i j c).continuous.continuousAt.comp
    ((fixedBankPlane_continuous P i).continuousAt.comp hV)
  have hRead : S ∘ M.projection ∘ f =ᶠ[𝓝 q] N.projection ∘ g := by
    filter_upwards [openBankPlane_isOpen.mem_nhds hq] with v hv
    change (closedDoubleHomeomorph BolzaFN.lengths u).symm
      (F (closedDoubleHomeomorph BolzaFN.lengths t (M.projection (f v)))) = N.projection (g v)
    rw [show M.projection (f v) = _ from canonical_bank_projects P hL m hm i hw t j a ha hv,
      Homeomorph.apply_symm_apply, hF,
      show N.projection (g v) = _ from canonical_bank_projects P hL m hm i hw u j c hc
        (plane_shear_mem _ _ hv)]
    have h := hQ (bandCoordinates (period_pos K i) w (periodPoint v))
    rw [← plane_shear_band (period K i) (halfTwist p i) (period_pos K i) hv] at h
    exact congrArg (fun x => (closedDoubleHomeomorph BolzaFN.lengths u).symm (incl K u j x)) h
  obtain ⟨k, hk⟩ := twist_lift_germ M N T hT hf hg hRead
  obtain ⟨G, hG⟩ := N.orientation k
  rw [← hG] at hk
  exact ⟨G, by rw [hG]; exact k.property, hk⟩

end Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionCanonicalShear
