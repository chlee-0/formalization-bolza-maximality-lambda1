/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionCanonicalPair
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionCanonicalReflection
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionOpenTiles
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionReflectionSandwich
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionTwistDifferential

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionPhysicalPair

open Set Filter Model Theta ClosedGeodesics
open PaperSkeleton.ClosedGeodesicsLoops (projection_invariant)
open PaperSkeleton.Straightening.Carriers (carrier)
open HyperbolicPolygons.Hexagon (RightAngledHexagon)
open HyperbolicPolygons.Lines (GeodesicLine)
open HyperbolicPants.Gluing (Piece)
open MetricPants.ActualCutInputs (CutInputs)
open MetricPants.FermiStrips (chart)
open MetricPants.SystolicTubeChart (nativeMap)
open ThetaFamily.CuffCircle (period period_pos)
open ThetaFamily.Double (incl)
open ThetaFamily.DoubleTopology (incl_closedEmbedding)
open ThetaFamily.Dumbbell.RealizeCutPants (CutPants)
open ThetaFamily.OrbitSurface.ClosedDouble (closedDoubleSurface closedDoubleHomeomorph)
open ThetaFamily.OrbitSurface.ConcreteAtlas (thetaHexagon pieceCover)
open ThetaFamily.OrbitSurface.DoublePieces (pieceMap)
open ThetaFamily.Reflection (reflect)
open ThetaFamily.Symmetry.PantsCongruence (seamReflection)
open ThetaChart.MarkingReplacement (Fibres)
open ThetaChart.ProjectiveDeckCovariance (coeff)
open ThinPartFermi (Plane)
open WPNativeQuadraticPullback (upperExpression upperExpression_apply)
open WPNativeBeltramiDifferential (realDet)
open AC0070ThetaDistortionBankFrame (frameOrientation)
open AC0070ThetaDistortionBankPlane
open AC0070ThetaDistortionBankReflectionFrame (reflected_frame_derivative)
open AC0070ThetaDistortionCanonicalBank (bankMotion canonical_bank_projects)
open AC0070ThetaDistortionCanonicalPair (physical_pair_of_matched_differentials)
open AC0070ThetaDistortionCanonicalReflection
open AC0070ThetaDistortionDeckReflection (deck_adjusted_seam_equivariance)
open AC0070ThetaDistortionFermiFrame (planeFrame reflectedCoordinates)
open AC0070ThetaDistortionFixedCut (BankWidth)
open AC0070ThetaDistortionFrames (shearMap)
open AC0070ThetaDistortionLengthWitness (sheetReflection)
open AC0070ThetaDistortionOpenTiles (open_tile_reads_bank)
open AC0070ThetaDistortionPantsBandCoordinates (bandCoordinates)
open AC0070ThetaDistortionPantsBandReflection (band_positive_off_cuffs)
open AC0070ThetaDistortionPhysicalTwistGerm (planeBank)
open AC0070ThetaDistortionPlacedPieces (openHexagon)
open AC0070ThetaDistortionReflectionSandwich (deck_reflection_hasFDerivAt)
open AC0070ThetaDistortionShear (shearCoefficient)
open AC0070ThetaDistortionTwistDifferential (bankExpression bankExpression_differentiableAt)
open LengthTileDomain (motion)
open scoped UpperHalfPlane MatrixGroups Topology

local notation "K" => thetaHexagon BolzaFN.lengths
local notation "w" => (9 / 16 : ℝ)

variable {X₀ : GenusTwo} {l : Lengths} {D : PantsDecomposition X₀ l}
variable {b₀ : Bool} {cut : CutInputs D b₀}

/-- For the two twist readouts of a physical bank point and its
reflection, the paired estimate uses one native length and twist lift. -/
theorem physical_bank_pair_of_upstream (P : CutPants cut) (hL : ∀ j, l.val j = WPLeaf.bolzaLength)
    (m : ℍ ≃ᵢ ℍ) (hm : ∀ j, m ((K).vertex j) = P.G₀.hexagon.vertex j)
    (p : Point) (i : Fin 3) (hw : BankWidth cut i) (t : Triple) (j : Bool)
    {J : RightAngledHexagon} (Y : Surface) (L₀ : Piece K ≃ₜ Piece J) (L T : ℍ ≃ₜ ℍ)
    (a c : Bool × Bool → SL(2, ℝ))
    (ha : ∀ k (v : Piece K), (pieceCover K t).pr (motion a k v.val) = pieceMap K t k v)
    (hTile : ∀ k (v : Piece K), L (motion a k v.val) = motion c k (L₀ v).val)
    (hFib : Fibres (closedDoubleSurface BolzaFN.lengths t) Y L)
    (project_reflect :
      ∀ {X : Surface} {g : X.group} (a : AxisData X g) (A R : GeodesicLine),
        A.carrier = carrier g → A.Perpendicular R → ∀ s : ℝ,
        chart a (0, s) ∈ R.carrier → ∀ r u : ℝ,
        X.projection (reflect R (chart a (r, u))) =
          nativeMap a (r, ((2 * s : ℝ) : UnitAddCircle) - (u : UnitAddCircle)))
    (q : Plane) (hq : q ∈ openBankPlane) (z₀ z₁ : ℍ) (flip : Bool)
    (e₀ e₁ : (closedDoubleSurface BolzaFN.lengths t).group) {α₀ α₁ β₀ β₁ : ℂ}
    (hα₀ : α₀ ≠ 0) (hα₁ : α₁ ≠ 0) (hβ₀ : β₀ ≠ 0) (hβ₁ : β₁ ≠ 0) :
    let X := closedDoubleSurface BolzaFN.lengths t
    let A := bankMotion P m i j a
    let f := fixedBankPlane P i
    let q' := reflectedCoordinates 0 q
    (T z₀ = (e₀ : ℍ ≃ᵢ ℍ) (A (f q))) →
    (T z₁ = (e₁ : ℍ ≃ᵢ ℍ) (A (f q'))) →
    (∀ v, fderiv ℝ (bankExpression P i (A.trans (e₀ : ℍ ≃ᵢ ℍ))) q
      (planeFrame (period K i) q.1 v) = β₀ * frameOrientation flip v) →
    (∀ v, fderiv ℝ (bankExpression P i (A.trans (e₁ : ℍ ≃ᵢ ℍ))) q'
      (planeFrame (period K i) q'.1 v) = β₁ * frameOrientation flip v) →
    (∀ v, fderiv ℝ (upperExpression T) (z₀ : ℂ) v =
      β₀ * shearMap (if flip then -shearCoefficient p i else shearCoefficient p i) (α₀⁻¹ * v)) →
    (∀ v, fderiv ℝ (upperExpression T) (z₁ : ℂ) v =
      β₁ * shearMap (if flip then -shearCoefficient p i else shearCoefficient p i) (α₁⁻¹ * v)) →
    DifferentiableAt ℝ (upperExpression T) (z₀ : ℂ) →
    DifferentiableAt ℝ (upperExpression T) (z₁ : ℂ) →
    DifferentiableAt ℝ (upperExpression L) (T z₀ : ℂ) →
    DifferentiableAt ℝ (upperExpression L) (T z₁ : ℂ) →
    0 < realDet (fderiv ℝ (upperExpression L) (T z₀ : ℂ)) →
    (∃ (k : Bool × Bool) (v : Piece K), v.val ∈ openHexagon K ∧
      X.projection (T z₀) = X.projection (motion a k v.val)) →
    let d := CalibrationSum.distortion (coeff L) (T z₀)
    CalibrationSum.distortion (coeff (T.trans L)) z₀ +
      CalibrationSum.distortion (coeff (T.trans L)) z₁ ≤
        2 * (d + shearCoefficient p i ^ 2 / 4 * (11 / 10 * (1 + d) + 11 * d)) := by
  dsimp only
  intro h₀ h₁ hFrame₀ hFrame₁ hT₀ hT₁ hdT₀ hdT₁ hdL₀ hdL₁ hDet hHex
  let X := closedDoubleSurface BolzaFN.lengths t
  let e := closedDoubleHomeomorph BolzaFN.lengths t
  let A := bankMotion P m i j a
  let f := fixedBankPlane P i
  let f₀ := (e₀ : ℍ ≃ᵢ ℍ) ∘ A ∘ f
  let f₁ := (e₁ : ℍ ≃ᵢ ℍ) ∘ A ∘ f
  let q' := reflectedCoordinates 0 q
  let E := planeBank P hL m hm i hw
  have hProjects (d : X.group) {v : Plane} (hv : v ∈ openBankPlane) :
      e (X.projection ((d : ℍ ≃ᵢ ℍ) (A (f v)))) = incl K t j (E v) := by
    have hBank : X.projection (A (f v)) = e.symm (incl K t j (E v)) :=
      canonical_bank_projects P hL m hm i hw t j a ha hv
    rw [projection_invariant X d, hBank, e.apply_symm_apply]
  have hProj₀ : e (X.projection (T z₀)) = incl K t j (E q) := by
    rw [h₀]
    exact hProjects e₀ hq
  have hProj₁ : e (X.projection (T z₁)) = incl K t j (seamReflection K (E q)) := by
    have hReflected : seamReflection K (E q) = E q' :=
      planeBank_reflect_of_upstream P hL m hm i hw project_reflect hq
    rw [h₁, hReflected]
    exact hProjects e₁ (show q' ∈ openBankPlane from hq)
  obtain ⟨k, v, hv, hkv⟩ := hHex
  let u := bandCoordinates (period_pos K i) w (periodPoint q)
  have hy := band_positive_off_cuffs P hL m hm i hw u.1 u.2 (plane_band_radius_pos (period_pos K i) hq)
  obtain ⟨hk, hvRead⟩ := open_tile_reads_bank BolzaFN.lengths t a ha k v j (E q) hy
    ((congrArg e hkv).symm.trans hProj₀)
  have hProj₁' : e (X.projection (T z₁)) =
      incl K t k.1 (seamReflection K (ThetaFamily.DoubleAtlasBall.pieceInclusion K k.2 v)) := by
    rw [hProj₁, hk, hvRead]
  obtain ⟨g₀, g₁, d₀, d₁, hPoint, hEq, hLocal⟩ :=
    deck_adjusted_seam_equivariance BolzaFN.lengths t Y L₀ L a c ha hTile hFib
      k v hv (T z₀) (T z₁) hkv hProj₁'
  let sourceReflection := ((g₀ : ℍ ≃ᵢ ℍ).trans (sheetReflection a k)).trans (g₁ : ℍ ≃ᵢ ℍ)
  let R := ((d₀ : ℍ ≃ᵢ ℍ).trans (sheetReflection c k)).trans (d₁ : ℍ ≃ᵢ ℍ)
  have hsourceReflectionPoint : sourceReflection (f₀ q) = f₁ q' := by
    change sourceReflection (T z₀) = T z₁ at hPoint
    rwa [h₀, h₁] at hPoint
  have hf₀ : Continuous f₀ :=
    (e₀ : ℍ ≃ᵢ ℍ).continuous.comp (A.continuous.comp (fixedBankPlane_continuous P i))
  have hAt₀ : T z₀ = f₀ q := h₀
  rw [hAt₀] at hLocal
  have hSewn : ∀ᶠ u in 𝓝 q,
      X.projection (sourceReflection (f₀ u)) = e.symm (incl K t j (seamReflection K (E u))) := by
    filter_upwards [hf₀.continuousAt hLocal, openBankPlane_isOpen.mem_nhds hq] with u hu huBank
    obtain ⟨v', hFirst, hNext⟩ := hu
    have he : ThetaFamily.DoubleAtlasBall.pieceInclusion K k.2 v' = E u := by
      apply (incl_closedEmbedding K t j).injective
      rw [hk] at hFirst
      exact hFirst.symm.trans (hProjects e₀ huBank)
    apply e.injective
    rw [e.apply_symm_apply]
    exact hNext.trans (by rw [hk, he])
  have hGerm := canonical_reflection_germ_of_upstream P hL m hm i hw t j a ha project_reflect
    e₀ e₁ sourceReflection hq hsourceReflectionPoint hSewn
  obtain ⟨C, γ, hγ, hdsourceReflection, hC⟩ := deck_reflection_hasFDerivAt X g₀ g₁ a k (T z₀)
  obtain ⟨B, δ, hδ, hdR, hB⟩ := deck_reflection_hasFDerivAt Y d₀ d₁ c k (L (T z₀))
  have hdsourceReflection' : HasFDerivAt (upperExpression sourceReflection) C (f₀ q : ℂ) := by rwa [← hAt₀]
  have hSource := reflected_frame_derivative (period K i) 0 q
    (bankExpression P i (A.trans (e₀ : ℍ ≃ᵢ ℍ))) (bankExpression P i (A.trans (e₁ : ℍ ≃ᵢ ℍ)))
    (upperExpression sourceReflection) C hdsourceReflection'
    (bankExpression_differentiableAt P i _ q) (bankExpression_differentiableAt P i _ q')
    hGerm flip hβ₀ hFrame₀ hFrame₁
  have hLengthGerm : upperExpression L ∘ upperExpression sourceReflection =ᶠ[𝓝 (T z₀ : ℂ)]
      upperExpression R ∘ upperExpression L := by
    change ∀ᶠ z in 𝓝 (T z₀ : ℂ),
      upperExpression L (upperExpression sourceReflection z) = upperExpression R (upperExpression L z)
    rw [← UpperHalfPlane.isOpenEmbedding_coe.map_nhds_eq (T z₀), Filter.eventually_map]
    refine hEq.mono fun v hv' => ?_
    simp only [Function.comp_apply, upperExpression_apply]
    exact congrArg (fun x : ℍ => (x : ℂ)) hv'
  exact physical_pair_of_matched_differentials p i L T z₀ z₁ flip hα₀ hα₁ hβ₀ hβ₁ hδ
    (by rw [upperExpression_apply, hPoint]) hdL₀ hdL₁ hDet hdT₀ hdT₁ hdsourceReflection
    (by rw [upperExpression_apply]; exact hdR) hLengthGerm hSource hB hT₀ hT₁

#print axioms physical_bank_pair_of_upstream

end Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionPhysicalPair
