/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionDensityDescent
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionOffDensity
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionPairedDensity
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionPantsEnergy

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionSewnEnergy

open Set MeasureTheory Model Theta ClosedGeodesics
open PaperSkeleton.Straightening.Carriers (carrier)
open PaperSkeleton.KYGlobal.ShortestMatching (distortionTest)
open KYFiniteReplay.Order22PhysicalComparison (tests)
open HyperbolicPolygons.Hexagon (RightAngledHexagon)
open HyperbolicPolygons.Lines (GeodesicLine)
open HyperbolicPants.Gluing (Pants Piece)
open MetricPants.ActualCutInputs (CutInputs)
open MetricPants.FermiStrips (chart)
open MetricPants.SystolicTubeChart (nativeMap)
open ThetaFamily.CuffCircle (period)
open ThetaFamily.Double (Double incl)
open ThetaFamily.OrbitSurface.ClosedDouble (closedDoubleSurface closedDoubleHomeomorph)
open ThetaFamily.OrbitSurface.ConcreteAtlas (thetaHexagon pieceCover)
open ThetaFamily.OrbitSurface.DoublePieces (pieceMap)
open ThetaFamily.Dumbbell.RealizeCutPants (CutPants)
open ThetaFamily.Reflection (reflect)
open ThetaFamily.Symmetry.PantsCongruence (seamReflection)
open ThetaChart.MarkingReplacement (Fibres)
open ThetaChart.ProjectiveDeckCovariance (coeff)
open WPNativeQuadraticPullback (upperExpression)
open WPNativeBeltramiDifferential (realDet)
open LengthMap (EnergyOn)
open LengthTileDomain (motion)
open AC0070ThetaDistortionDeckDistortion (ae_regular_of_energyOn)
open AC0070ThetaDistortionDensityDescent (exists_native_distortion)
open AC0070ThetaDistortionFixedCut (BankWidth)
open AC0070ThetaDistortionLength (intermediate)
open AC0070ThetaDistortionOffDensity (ae_physical_off_bank)
open AC0070ThetaDistortionPairedDensity (ae_physical_bank_pair_of_upstream)
open AC0070ThetaDistortionPantsBandCoordinates (openPantsBand)
open AC0070ThetaDistortionPantsBandReflection (openPantsBand_reflection_of_upstream)
open AC0070ThetaDistortionPantsEnergy (composition_energy_lt_of_pants_pair)
open AC0070ThetaDistortionPositiveDensity (ae_distortion_nonneg)
open AC0070ThetaDistortionReferenceBands (band band_open_measurable band_ranges_disjoint)
open AC0070ThetaDistortionReferenceBandArea (reference_band_area)
open AC0070ThetaDistortionSewing (halfTwist composition_fibres)
open AC0070ThetaDistortionSewnReflection (sewnCollar)
open AC0070ThetaDistortionShear (shearCoefficient)
open scoped UpperHalfPlane unitInterval MatrixGroups

local notation "K" => thetaHexagon BolzaFN.lengths
local notation "w" => (9 / 16 : ℝ)

private theorem density_nonneg_of_parts {M : Type*} [MeasurableSpace M]
    (μ : Measure M) (C : Fin 3 → Set M) (hC : ∀ i, MeasurableSet (C i))
    {ε δ : M → ℝ} (hδ : ∀ᵐ x ∂μ, 0 ≤ δ x)
    (hOn : ∀ i, ∀ᵐ x ∂μ.restrict (C i), 0 ≤ ε x)
    (hOff : ∀ᵐ x ∂μ, x ∉ ⋃ i, C i → ε x = δ x) :
    ∀ᵐ x ∂μ, 0 ≤ ε x := by
  let V := ⋃ i, C i
  have hV : ∀ᵐ x ∂μ.restrict V, 0 ≤ ε x := (ae_restrict_iUnion_iff C _).mpr hOn
  have hVc : ∀ᵐ x ∂μ.restrict Vᶜ, 0 ≤ ε x := by
    have hNot : ∀ᵐ x ∂μ.restrict Vᶜ, x ∉ V :=
      ae_restrict_mem (MeasurableSet.iUnion hC).compl
    filter_upwards [ae_restrict_of_ae hδ, ae_restrict_of_ae hOff, hNot] with x hx he hn
    rwa [he hn]
  rw [ae_iff] at hV hVc ⊢
  rw [← Measure.restrict_add_restrict_compl (μ := μ) (MeasurableSet.iUnion hC),
    Measure.add_apply, hV, hVc, add_zero]

/-- Physical energy of the chosen sewn length and twist lifts. The
literal scalar test controls their native composition on a source
fundamental domain. -/
theorem composition_energy_of_fixed_banks_of_upstream {X : GenusTwo} {l : Lengths}
    {D : PantsDecomposition X l} {b : Bool} {cut : CutInputs D b}
    (P : CutPants cut) (hL : ∀ j, l.val j = WPLeaf.bolzaLength)
    (m : ℍ ≃ᵢ ℍ) (hm : ∀ j, m ((K).vertex j) = P.G₀.hexagon.vertex j)
    (hw : ∀ i, BankWidth cut i) (p : Point) (htest : distortionTest tests p < 0)
    {J : RightAngledHexagon} (Y : Surface) (L₀ : Piece K ≃ₜ Piece J) (L T : ℍ ≃ₜ ℍ)
    (a c d : Bool × Bool → SL(2, ℝ))
    (project_reflect :
      ∀ {X : Surface} {g : X.group} (a : AxisData X g) (A R : GeodesicLine),
        A.carrier = carrier g → A.Perpendicular R → ∀ s : ℝ,
        chart a (0, s) ∈ R.carrier → ∀ r u : ℝ,
        X.projection (reflect R (chart a (r, u))) =
          nativeMap a (r, ((2 * s : ℝ) : UnitAddCircle) - (u : UnitAddCircle)))
    (k : ℝ) (hk : k < 1) (A B : Set ℍ) (hMeas : MeasurableSet A)
    (hLength : EnergyOn k (tests.lengthEnergy p) L A) :
    let t := twist BolzaFN.point
    let u := twist (intermediate p)
    let M := closedDoubleSurface BolzaFN.lengths t
    let N := closedDoubleSurface BolzaFN.lengths u
    let E (i : Fin 3) := band P hL m hm i (hw i)
    (letI := ThinPartAmbientCharts.action N.group; IsFundamentalDomain N.group A (volume : Measure ℍ)) →
    (letI := ThinPartAmbientCharts.action M.group; IsFundamentalDomain M.group B (volume : Measure ℍ)) →
    (∀ j (v : Piece K), (pieceCover K t).pr (motion a j v.val) = pieceMap K t j v) →
    (∀ j (v : Piece K), (pieceCover K u).pr (motion c j v.val) = pieceMap K u j v) →
    (∀ j (v : Piece K), L (motion c j v.val) = motion d j (L₀ v).val) →
    ∀ (R : N.carrier ≃ₜ Y.carrier) (Q : Pants K ≃ₜ Pants K) (F : Double K t ≃ₜ Double K u),
      let S := ((closedDoubleHomeomorph BolzaFN.lengths t).trans F).trans
        (closedDoubleHomeomorph BolzaFN.lengths u).symm
      (∀ z, Y.projection (L z) = R (N.projection z)) →
      (∀ i v, Q (E i v) = E i (TwistHalfBand.shear (period K i) w (halfTwist p i) v)) →
      (∀ x, (∀ i, x ∉ range (E i)) → Q x = x) →
      (∀ j v, F (incl K t j v) = incl K u j (Q v)) →
      (∀ z, N.projection (T z) = S (M.projection z)) →
      MeasurePreserving S (PaperSkeleton.Model.volume M) (PaperSkeleton.Model.volume N) →
      (∫ z in B, CalibrationSum.distortion (coeff (T.trans L)) z) < 0.09 := by
  dsimp only
  intro hA hB ha hc hTile R Q F hLproj hQ hOff hF hT hS
  let t := twist BolzaFN.point
  let u := twist (intermediate p)
  let M := closedDoubleSurface BolzaFN.lengths t
  let N := closedDoubleSurface BolzaFN.lengths u
  let e := closedDoubleHomeomorph BolzaFN.lengths u
  let S := ((closedDoubleHomeomorph BolzaFN.lengths t).trans F).trans e.symm
  let E (i : Fin 3) := band P hL m hm i (hw i)
  let U (i : Fin 3) := openPantsBand (E i)
  let C (i : Fin 3) := e ⁻¹' sewnCollar K u (U i)
  have hLengthProjection (z : ℍ) : Y.projection (L z) = R (N.projection z) := hLproj z
  have hFib : Fibres N Y L := fun z v => by simp only [hLengthProjection, R.injective.eq_iff]
  have hReg := ae_regular_of_energyOn L hFib hMeas hA hLength
  obtain ⟨δ, hδ, hδL⟩ := exists_native_distortion L hFib
  obtain ⟨ε₀, hε₀, hεTL⟩ := exists_native_distortion (T.trans L) (composition_fibres S R hT hLproj)
  let ε := ε₀ ∘ S.symm
  have hε : Measurable ε := hε₀.comp S.symm.continuous.measurable
  have hε' (z : ℍ) : CalibrationSum.distortion (coeff (T.trans L)) z = ε (N.projection (T z)) := by
    change _ = ε₀ (S.symm (N.projection (T z)))
    rw [hT, S.symm_apply_apply]
    exact hεTL z
  have hU (i : Fin 3) : MeasurableSet (U i) := band_open_measurable P hL m hm i (hw i)
  have hDisj : Pairwise fun i j => Disjoint (U i) (U j) :=
    fun i j hij => (band_ranges_disjoint P hL m hm hw hij).mono (image_subset_range _ _) (image_subset_range _ _)
  have hPair i := ae_physical_bank_pair_of_upstream P hL m hm p i (hw i) Y L₀ L T a c d project_reflect
    ha hc hTile hFib (hReg.mono fun _ hz => ⟨hz.1, hz.2.1⟩) Q F δ ε (hQ i) hF hT hδL hε'
  have hOff' := ae_physical_off_bank P hL m hm hw t u L T a c ha hc Q F (halfTwist p)
    hQ hOff hF hT hS (hReg.mono fun _ hz => hz.1) δ ε hδL hε'
  have hδ₀ := ae_distortion_nonneg L (hReg.mono fun _ hz => hz.2.1) hδL
  have hBoth i := openPantsBand_reflection_of_upstream P hL m hm i (hw i) project_reflect
  have hC (i : Fin 3) : MeasurableSet (C i) := by
    have hIncl (j : Bool) : MeasurableSet (incl K u j '' U i) :=
      (ThetaFamily.DoubleTopology.incl_closedEmbedding K u j).measurableEmbedding.measurableSet_image.mpr (hU i)
    exact ((hIncl false).union (hIncl true)).preimage e.continuous.measurable
  have hεOn (i : Fin 3) : ∀ᵐ x ∂(PaperSkeleton.Model.volume N).restrict (C i), 0 ≤ ε x := by
    filter_upwards [hPair i, ae_restrict_mem (hC i)] with x h hx
    change e x ∈ sewnCollar K u (U i) at hx
    rcases hx with ⟨y, hy, he⟩ | ⟨y, hy, he⟩
    · exact (h false y hy he.symm).1
    · exact (h true y hy he.symm).1
  apply composition_energy_lt_of_pants_pair p htest t u hA hB hS hT hk hLength hU hDisj
    (fun i => (hBoth i).1) (fun i => (hBoth i).2) (fun i => reference_band_area P hL m hm i (hw i))
    hδ hε (density_nonneg_of_parts _ C hC hδ₀ hεOn hOff')
    (ae_of_all _ hδL) (ae_of_all _ hε') hOff'
  exact fun i => (hPair i).mono fun _ h j y hy hx => (h j y hy hx).2

#print axioms composition_energy_of_fixed_banks_of_upstream

end Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionSewnEnergy
