/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionBankReflectionFrame
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionCanonicalBank
import Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.NextStep.TransferCuffRescale

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionCanonicalReflection

open Set Filter Model Theta ClosedGeodesics
open PaperSkeleton.ClosedGeodesicsLoops (projection_invariant)
open PaperSkeleton.SurfaceTheta.DoubleTrial.NextStep.TransferCuffRescale (rescale_coe)
open PaperSkeleton.Straightening.Carriers (carrier)
open HyperbolicPolygons.Lines (GeodesicLine)
open HyperbolicPants.Gluing (Piece)
open MetricPants.ActualCutInputs (CutInputs)
open MetricPants.FermiStrips (chart)
open MetricPants.SystolicTubeChart (nativeMap)
open ThetaFamily.CuffCircle (period period_pos)
open ThetaFamily.Double (incl)
open ThetaFamily.Dumbbell.RealizeCutPants (CutPants)
open ThetaFamily.OrbitSurface.ClosedDouble (closedDoubleSurface closedDoubleHomeomorph)
open ThetaFamily.OrbitSurface.ConcreteAtlas (thetaHexagon pieceCover)
open ThetaFamily.OrbitSurface.DoublePieces (pieceMap)
open ThetaFamily.Reflection (reflect)
open ThetaFamily.Symmetry.PantsCongruence (seamReflection)
open ThinPartFermi (Plane)
open WPNativeQuadraticPullback (upperExpression upperExpression_apply)
open AC0070ThetaDistortionBankPlane
open AC0070ThetaDistortionBankReflectionFrame (eventually_eq_at_of_projected_germ)
open AC0070ThetaDistortionCanonicalBank (bankMotion canonical_bank_projects)
open AC0070ThetaDistortionFermiFrame (reflectedCoordinates)
open AC0070ThetaDistortionFixedCut (BankWidth)
open AC0070ThetaDistortionPantsBandCoordinates (bandCoordinates)
open AC0070ThetaDistortionPantsBandReflection (seamReflection_band_of_upstream)
open AC0070ThetaDistortionPhysicalTwistGerm (planeBank)
open AC0070ThetaDistortionReferenceBands (band)
open LengthTileDomain (motion)
open scoped UpperHalfPlane MatrixGroups Topology unitInterval

local notation "K" => thetaHexagon BolzaFN.lengths
local notation "w" => (9 / 16 : ℝ)

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {b : Bool} {cut : CutInputs D b}

private theorem reflected_bandCoordinates {ell : ℝ} (hell : 0 < ell) (q : Plane) :
    bandCoordinates hell w (periodPoint (reflectedCoordinates 0 q)) =
      (-(bandCoordinates hell w (periodPoint q)).1, (bandCoordinates hell w (periodPoint q)).2) := by
  refine Prod.ext ?_ (show (bandCoordinates hell w (periodPoint (reflectedCoordinates 0 q))).2 =
    (bandCoordinates hell w (periodPoint q)).2 from rfl)
  change (bandCoordinates hell w (periodPoint (q.1, 2 * 0 - q.2))).1 =
    -(bandCoordinates hell w (periodPoint q)).1
  simp only [bandCoordinates, periodPoint, mul_zero, zero_sub]
  rw [rescale_coe, rescale_coe, mul_neg, AddCircle.coe_neg]

/-- In the outward coordinates of either pant the seam reflection
negates the phase. This is the bank origin used before signed sewing. -/
theorem planeBank_reflect_of_upstream (P : CutPants cut) (hL : ∀ j, l.val j = WPLeaf.bolzaLength)
    (m : ℍ ≃ᵢ ℍ) (hm : ∀ j, m ((K).vertex j) = P.G₀.hexagon.vertex j)
    (i : Fin 3) (hw : BankWidth cut i)
    (project_reflect :
      ∀ {Y : Surface} {g : Y.group} (a : AxisData Y g) (A L : GeodesicLine),
        A.carrier = carrier g → A.Perpendicular L → ∀ t : ℝ,
        chart a (0, t) ∈ L.carrier → ∀ r s : ℝ,
        Y.projection (reflect L (chart a (r, s))) =
          nativeMap a (r, ((2 * t : ℝ) : UnitAddCircle) - (s : UnitAddCircle)))
    {q : Plane} (hq : q ∈ openBankPlane) :
    seamReflection K (planeBank P hL m hm i hw q) =
      planeBank P hL m hm i hw (reflectedCoordinates 0 q) := by
  unfold planeBank
  rw [reflected_bandCoordinates]
  exact seamReflection_band_of_upstream P hL m hm i hw project_reflect _ _
    (plane_band_radius_pos (period_pos K i) hq)

/-- The lifted reflection germ is the phase reflection in the two
developed banks once their central lifts are matched. -/
theorem canonical_reflection_germ_of_upstream (P : CutPants cut)
    (hL : ∀ j, l.val j = WPLeaf.bolzaLength)
    (m : ℍ ≃ᵢ ℍ) (hm : ∀ j, m ((K).vertex j) = P.G₀.hexagon.vertex j)
    (i : Fin 3) (hw : BankWidth cut i) (t : Triple) (j : Bool)
    (a : Bool × Bool → SL(2, ℝ))
    (ha : ∀ k (v : Piece K), (pieceCover K t).pr (motion a k v.val) = pieceMap K t k v)
    (project_reflect :
      ∀ {Y : Surface} {g : Y.group} (a : AxisData Y g) (A L : GeodesicLine),
        A.carrier = carrier g → A.Perpendicular L → ∀ t : ℝ,
        chart a (0, t) ∈ L.carrier → ∀ r s : ℝ,
        Y.projection (reflect L (chart a (r, s))) =
          nativeMap a (r, ((2 * t : ℝ) : UnitAddCircle) - (s : UnitAddCircle)))
    (d₀ d₁ : (closedDoubleSurface BolzaFN.lengths t).group) (sourceReflection : ℍ ≃ᵢ ℍ)
    {q : Plane} (hq : q ∈ openBankPlane) :
    let Y := closedDoubleSurface BolzaFN.lengths t
    let f (v : Plane) := bankMotion P m i j a (fixedBankPlane P i v)
    let f₀ (v : Plane) := (d₀ : ℍ ≃ᵢ ℍ) (f v)
    let f₁ (v : Plane) := (d₁ : ℍ ≃ᵢ ℍ) (f v)
    sourceReflection (f₀ q) = f₁ (reflectedCoordinates 0 q) →
    (∀ᶠ v in 𝓝 q, Y.projection (sourceReflection (f₀ v)) =
      (closedDoubleHomeomorph BolzaFN.lengths t).symm
        (incl K t j (seamReflection K (planeBank P hL m hm i hw v)))) →
    upperExpression sourceReflection ∘ (fun v => (f₀ v : ℂ)) =ᶠ[𝓝 q]
      (fun v => (f₁ v : ℂ)) ∘ reflectedCoordinates 0 := by
  dsimp only
  intro hPoint hLocal
  let Y := closedDoubleSurface BolzaFN.lengths t
  let R := reflectedCoordinates 0
  let e := fixedBankPlane P i
  let f := bankMotion P m i j a ∘ e
  let f₀ := (d₀ : ℍ ≃ᵢ ℍ) ∘ f
  let f₁ := (d₁ : ℍ ≃ᵢ ℍ) ∘ f
  have hProj : Y.projection ∘ sourceReflection ∘ f₀ =ᶠ[𝓝 q] Y.projection ∘ f₁ ∘ R := by
    filter_upwards [hLocal, openBankPlane_isOpen.mem_nhds hq] with v hv hOpen
    have hReflected := planeBank_reflect_of_upstream P hL m hm i hw project_reflect hOpen
    have hBank := canonical_bank_projects P hL m hm i hw t j a ha
      (q := R v) (show R v ∈ openBankPlane from hOpen)
    change Y.projection (sourceReflection (f₀ v)) = Y.projection ((d₁ : ℍ ≃ᵢ ℍ) (f (R v)))
    calc
      _ = (closedDoubleHomeomorph BolzaFN.lengths t).symm
          (incl K t j (seamReflection K (planeBank P hL m hm i hw v))) := hv
      _ = Y.projection (f (R v)) := by rw [hReflected]; exact hBank.symm
      _ = _ := (projection_invariant Y d₁ (f (R v))).symm
  have hf := (bankMotion P m i j a).continuous.comp (fixedBankPlane_continuous P i)
  have h₀ : ContinuousAt (sourceReflection ∘ f₀) q :=
    sourceReflection.continuous.continuousAt.comp (((d₀ : ℍ ≃ᵢ ℍ).continuous.comp hf).continuousAt)
  have hR : Continuous R :=
    continuous_fst.prodMk (continuous_const.sub continuous_snd)
  have h₁ : ContinuousAt (f₁ ∘ R) q :=
    (((d₁ : ℍ ≃ᵢ ℍ).continuous.comp hf).comp hR).continuousAt
  have h := eventually_eq_at_of_projected_germ Y h₀ h₁ hPoint hProj
  refine h.mono fun v hv => ?_
  change upperExpression sourceReflection (f₀ v : ℂ) = (f₁ (R v) : ℂ)
  rw [upperExpression_apply]
  exact congrArg (fun z : ℍ => (z : ℂ)) hv

#print axioms planeBank_reflect_of_upstream
#print axioms canonical_reflection_germ_of_upstream

end Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionCanonicalReflection
