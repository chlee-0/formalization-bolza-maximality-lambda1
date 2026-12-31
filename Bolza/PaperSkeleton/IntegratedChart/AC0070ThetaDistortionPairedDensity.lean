/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionPhysicalPair
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionTwistReadout
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionPairedGoodSet
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionNativePants
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionPositiveDensity

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionPairedDensity

open Set Filter MeasureTheory Model Theta ClosedGeodesics
open PaperSkeleton.ClosedGeodesicsLoops (projection_invariant)
open PaperSkeleton.Straightening.Carriers (carrier)
open HyperbolicPolygons.Hexagon (RightAngledHexagon)
open HyperbolicPolygons.Lines (GeodesicLine)
open HyperbolicPants.Gluing (Piece Pants)
open MetricPants.ActualCutInputs (CutInputs)
open MetricPants.FermiStrips (chart)
open MetricPants.SystolicTubeChart (nativeMap)
open ThetaFamily.CuffCircle (period)
open ThetaFamily.Double (Double incl)
open ThetaFamily.Dumbbell.RealizeCutPants (CutPants)
open ThetaFamily.OrbitSurface.ClosedDouble (closedDoubleSurface closedDoubleHomeomorph)
open ThetaFamily.OrbitSurface.ConcreteAtlas (thetaHexagon pieceCover)
open ThetaFamily.OrbitSurface.DoublePieces (pieceMap)
open ThetaFamily.Reflection (reflect)
open ThetaFamily.Symmetry.PantsCongruence (seamReflection)
open ThetaChart.MarkingReplacement (Fibres)
open ThetaChart.ProjectiveDeckCovariance (coeff)
open ThinPartFermi (Plane)
open WPNativeQuadraticPullback (upperExpression)
open WPNativeBeltramiDifferential (realDet)
open AC0070ThetaDistortionBankParameters (planeBank_surj_open)
open AC0070ThetaDistortionBankPlane (fixedBankPlane openBankPlane)
open AC0070ThetaDistortionCanonicalBank (canonical_bank_projects)
open AC0070ThetaDistortionCanonicalReflection (planeBank_reflect_of_upstream)
open AC0070ThetaDistortionFermiFrame (reflectedCoordinates)
open AC0070ThetaDistortionFixedCut (BankWidth)
open AC0070ThetaDistortionLength (intermediate)
open AC0070ThetaDistortionNativePants (native_reflection_of_halfBand)
open AC0070ThetaDistortionOpenTiles (ae_open_tile)
open AC0070ThetaDistortionPairedGoodSet (ae_good_pair)
open AC0070ThetaDistortionPantsBandCoordinates (openPantsBand)
open AC0070ThetaDistortionPantsBandReflection (openPantsBand_reflection_of_upstream)
open AC0070ThetaDistortionPhysicalPair (physical_bank_pair_of_upstream)
open AC0070ThetaDistortionPhysicalTwistGerm (planeBank)
open AC0070ThetaDistortionPositiveDensity (distortion_nonneg_of_positive composition_positive_of_shear_frame)
open AC0070ThetaDistortionProjectionNull (ae_all_lifts)
open AC0070ThetaDistortionReferenceBands (band band_open_measurable)
open AC0070ThetaDistortionSewing (halfTwist)
open AC0070ThetaDistortionSewnReflection (sewnCollar)
open AC0070ThetaDistortionShear (shearCoefficient)
open AC0070ThetaDistortionTwistReadout (exists_twist_readout)
open LengthTileDomain (motion)
open scoped UpperHalfPlane MatrixGroups unitInterval

local notation "K" => thetaHexagon BolzaFN.lengths
local notation "w" => (9 / 16 : ℝ)

/-- The one measured seam reflection pairs native densities of the two
actual lifts on almost every point of the physical collar. -/
theorem ae_physical_bank_pair_of_upstream {X : GenusTwo} {l : Lengths}
    {D : PantsDecomposition X l} {b : Bool} {cut : CutInputs D b}
    (P : CutPants cut) (hL : ∀ j, l.val j = WPLeaf.bolzaLength)
    (m : ℍ ≃ᵢ ℍ) (hm : ∀ j, m ((K).vertex j) = P.G₀.hexagon.vertex j)
    (p : Point) (i : Fin 3) (hw : BankWidth cut i)
    {J : RightAngledHexagon} (Y : Surface) (L₀ : Piece K ≃ₜ Piece J) (L T : ℍ ≃ₜ ℍ)
    (a c d : Bool × Bool → SL(2, ℝ))
    (project_reflect :
      ∀ {X : Surface} {g : X.group} (a : AxisData X g) (A R : GeodesicLine),
        A.carrier = carrier g → A.Perpendicular R → ∀ s : ℝ,
        chart a (0, s) ∈ R.carrier → ∀ r u : ℝ,
        X.projection (reflect R (chart a (r, u))) =
          nativeMap a (r, ((2 * s : ℝ) : UnitAddCircle) - (u : UnitAddCircle))) :
    let t := twist BolzaFN.point
    let u := twist (intermediate p)
    let M := closedDoubleSurface BolzaFN.lengths t
    let N := closedDoubleSurface BolzaFN.lengths u
    let e := closedDoubleHomeomorph BolzaFN.lengths u
    let E := band P hL m hm i hw
    let B := openPantsBand E
    (∀ k (v : Piece K), (pieceCover K t).pr (motion a k v.val) = pieceMap K t k v) →
    (∀ k (v : Piece K), (pieceCover K u).pr (motion c k v.val) = pieceMap K u k v) →
    (∀ k (v : Piece K), L (motion c k v.val) = motion d k (L₀ v).val) →
    Fibres N Y L →
    (∀ᵐ z : ℍ ∂(volume : Measure ℍ), DifferentiableAt ℝ (upperExpression L) (z : ℂ) ∧
      0 < realDet (fderiv ℝ (upperExpression L) (z : ℂ))) →
    ∀ (Q : Pants K ≃ₜ Pants K) (F : Double K t ≃ₜ Double K u) (δ ε : N.carrier → ℝ),
      (∀ v : AddCircle (period K i) × unitInterval,
        Q (E v) = E (TwistHalfBand.shear (period K i) w (halfTwist p i) v)) →
      (∀ k v, F (incl K t k v) = incl K u k (Q v)) →
      (∀ z, N.projection (T z) =
        e.symm (F (closedDoubleHomeomorph BolzaFN.lengths t (M.projection z)))) →
      (∀ z, CalibrationSum.distortion (coeff L) z = δ (N.projection z)) →
      (∀ z, CalibrationSum.distortion (coeff (T.trans L)) z = ε (N.projection (T z))) →
      ∀ᵐ x ∂(PaperSkeleton.Model.volume N).restrict (e ⁻¹' sewnCollar K u B),
        ∀ j y, y ∈ B → e x = incl K u j y →
          0 ≤ ε x ∧ ε x + ε (e.symm (incl K u j (seamReflection K y))) ≤
            2 * (δ x + shearCoefficient p i ^ 2 / 4 * (11 / 10 * (1 + δ x) + 11 * δ x)) := by
  dsimp only
  intro ha hc hTile hFib hLength Q F δ ε hQ hF hT hδ hε
  let u := twist (intermediate p)
  let N := closedDoubleSurface BolzaFN.lengths u
  let e := closedDoubleHomeomorph BolzaFN.lengths u
  let B := openPantsBand (band P hL m hm i hw)
  obtain ⟨hInside, hInv⟩ := openPantsBand_reflection_of_upstream P hL m hm i hw project_reflect
  have hB : MeasurableSet B := band_open_measurable P hL m hm i hw
  obtain ⟨reflectCollar, _, _, hσ, hOn⟩ := native_reflection_of_halfBand BolzaFN.lengths u hB hInside hInv
  have hTileAE := ae_restrict_of_ae (s := e ⁻¹' sewnCollar K u B)
    (ae_open_tile BolzaFN.lengths u c hc)
  filter_upwards [hTileAE, ae_good_pair hσ (ae_all_lifts N hLength)] with x hxTile hxLengths
  intro j y hy hx
  obtain ⟨q, hq, hqRead⟩ := planeBank_surj_open P hL m hm i hw hy
  obtain ⟨flip, hRead⟩ := exists_twist_readout P hL m hm p i hw j a c ha hc Q F T hQ hF hT
  let q' := reflectedCoordinates 0 q
  have hq' : q' ∈ openBankPlane := ⟨hq.1, mem_univ _⟩
  obtain ⟨z₀, e₀, α₀, β₀, hα₀, hβ₀, h₀, hdT₀, hFrame₀, hT₀⟩ := hRead q hq
  obtain ⟨z₁, e₁, α₁, β₁, hα₁, hβ₁, h₁, hdT₁, hFrame₁, hT₁⟩ := hRead q' hq'
  have hx' : e.symm (incl K u j y) = x := by rw [← hx, e.symm_apply_apply]
  have hp₀ : N.projection (T z₀) = x := by
    rw [h₀, projection_invariant N e₀]
    exact (canonical_bank_projects P hL m hm i hw u j c hc hq).trans
      (by rw [hqRead, hx'])
  have hPairPoint : reflectCollar x = e.symm (incl K u j (seamReflection K y)) := by
    rw [← hx']
    exact hOn j y hy
  have hp₁ : N.projection (T z₁) = reflectCollar x := by
    have hReflected : seamReflection K (planeBank P hL m hm i hw q) =
        planeBank P hL m hm i hw q' :=
      planeBank_reflect_of_upstream P hL m hm i hw project_reflect hq
    rw [h₁, projection_invariant N e₁]
    exact (canonical_bank_projects P hL m hm i hw u j c hc hq').trans
      (by rw [← hReflected, hqRead, hPairPoint])
  obtain ⟨hdL₀, hDet⟩ := hxLengths.1 (T z₀) hp₀
  have hdL₁ := (hxLengths.2 (T z₁) hp₁).1
  obtain ⟨k, v, hv, hkv⟩ := hxTile
  have h := physical_bank_pair_of_upstream P hL m hm p i hw u j Y L₀ L T c d hc hTile hFib
    project_reflect q hq z₀ z₁ flip e₀ e₁ hα₀ hα₁ hβ₀ hβ₁ h₀ h₁ hFrame₀ hFrame₁ hT₀ hT₁
    hdT₀ hdT₁ hdL₀ hdL₁ hDet ⟨k, v, hv, hp₀.trans hkv.symm⟩
  have hDensity₀ : CalibrationSum.distortion (coeff (T.trans L)) z₀ = ε x :=
    (hε z₀).trans (congrArg ε hp₀)
  have hDensity₁ : CalibrationSum.distortion (coeff (T.trans L)) z₁ =
      ε (e.symm (incl K u j (seamReflection K y))) :=
    (hε z₁).trans (congrArg ε (hp₁.trans hPairPoint))
  have hBaseDensity : CalibrationSum.distortion (coeff L) (T z₀) = δ x :=
    (hδ (T z₀)).trans (congrArg δ hp₀)
  refine ⟨?_, ?_⟩
  · have hp := composition_positive_of_shear_frame L T z₀ _ hα₀ hβ₀ hdL₀ hdT₀ hDet hT₀
    exact hDensity₀ ▸ distortion_nonneg_of_positive (T.trans L) z₀ hp
  · simpa only [hBaseDensity, hDensity₀, hDensity₁] using h

#print axioms ae_physical_bank_pair_of_upstream

end Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionPairedDensity
