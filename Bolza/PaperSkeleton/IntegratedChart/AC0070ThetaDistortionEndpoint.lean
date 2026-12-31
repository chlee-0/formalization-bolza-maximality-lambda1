/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionSewnEnergy
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionTwistWitness
import Bolza.PaperSkeleton.MetricPants.NativeSeamReflection
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionCompositeCap
import Bolza.PaperSkeleton.IntegratedChart.AC0070TwistWallRegularity

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionEndpoint

open Set MeasureTheory Model Theta ClosedGeodesics
open PaperSkeleton.KYGlobal.ShortestMatching (distortionTest)
open KYFiniteReplay.Order22PhysicalComparison (tests)
open HyperbolicPants.Gluing (Piece)
open ThetaFamily.OrbitSurface.ClosedDouble
  (closedDoubleSurface closedDoubleHomeomorph closedDoubleHomeomorph_projection)
open ThetaFamily.OrbitSurface.ConcreteAtlas (thetaHexagon pieceCover)
open ThetaFamily.OrbitSurface.DoublePieces (pieceMap)
open ThetaChart.ProjectiveDeckCovariance (coeff)
open ThetaChart.MarkingReplacement (Fibres)
open WPNativeQuadraticPullback (upperExpression)
open WPNativeBeltramiDifferential (realDet)
open LengthMap (EnergyOn)
open LengthTileDomain (motion)
open LengthTilePlacement (exists_placements)
open AC0070ThetaDistortionCutCongruence (exists_labelled_motion)
open AC0070ThetaDistortionFixedCut (exists_fixed_cut bolza_length)
open AC0070ThetaDistortionLength (intermediate exists_reflecting_test_length_lift)
open AC0070ThetaDistortionSewnEnergy (composition_energy_of_fixed_banks_of_upstream)
open AC0070ThetaDistortionTwistWitness (exists_fixed_cut_twist_witness)
open AC0070ThetaDistortionCompositeCap (ae_regular_of_sewn_lifts)
open AC0070ThetaDistortionDeckDistortion (ae_regular_of_energyOn)
open AC0070ThetaDistortionSewing (composition_fibres)
open AC0070ThetaDistortionShear (locally_lipschitz_composition)
open AC0070TwistWallRegularity (locally_lipschitz_of_sewn_twist)
open scoped UpperHalfPlane MatrixGroups Topology

/-- The strict literal S42 distortion test gives the native length and
twist comparison with physical energy below `0.09`. Both lift equations
use the same intermediate closed double and the length leg has the
literal certified energy. The composition bound holds for every
fundamental domain of the source. -/
theorem exists_physical_distortion_lift_of_upstream (p : Point) (htest : distortionTest tests p < 0)
    :
    let M := closedDoubleSurface BolzaFN.lengths (twist BolzaFN.point)
    let N := closedDoubleSurface BolzaFN.lengths (twist (intermediate p))
    let Y := closedDoubleSurface p.lengths (twist p)
    letI := ThinPartAmbientCharts.action M.group
    letI := ThinPartAmbientCharts.action N.group
    ∃ (S : M.carrier ≃ₜ N.carrier) (R : N.carrier ≃ₜ Y.carrier) (T L : ℍ ≃ₜ ℍ)
      (A : Set ℍ) (k κ : ℝ),
      (∀ z, N.projection (T z) = S (M.projection z)) ∧
      (∀ z, Y.projection (L z) = R (N.projection z)) ∧
      MeasurePreserving S (PaperSkeleton.Model.volume M) (PaperSkeleton.Model.volume N) ∧
      IsFundamentalDomain N.group A (volume : Measure ℍ) ∧
      k < 1 ∧ EnergyOn k (tests.lengthEnergy p) L A ∧
      0 < κ ∧ κ < 1 ∧
      (∀ z : ℍ, ∃ C, ∃ s ∈ 𝓝 (z : ℂ), LipschitzOnWith C (upperExpression (T.trans L)) s) ∧
      (∀ᵐ z : ℍ ∂(volume : Measure ℍ),
        DifferentiableAt ℝ (upperExpression (T.trans L)) (z : ℂ) ∧
        0 < realDet (fderiv ℝ (upperExpression (T.trans L)) (z : ℂ)) ∧
        ‖coeff (T.trans L) (z : ℂ)‖ ≤ κ) ∧
      (∀ B : Set ℍ, IsFundamentalDomain M.group B (volume : Measure ℍ) →
        (∫ z in B, CalibrationSum.distortion (coeff (T.trans L)) z) < 0.09) := by
  dsimp only
  let K := thetaHexagon BolzaFN.lengths
  let J := thetaHexagon p.lengths
  let t := twist BolzaFN.point
  let u := twist (intermediate p)
  let M := closedDoubleSurface BolzaFN.lengths t
  let N := closedDoubleSurface BolzaFN.lengths u
  let Y := closedDoubleSurface p.lengths (twist p)
  obtain ⟨_, _, ⟨P⟩, hw⟩ := exists_fixed_cut
  obtain ⟨m, hm⟩ := exists_labelled_motion P bolza_length
  obtain ⟨Q, F, T, hQ, hOff, hF, hT, hS⟩ := exists_fixed_cut_twist_witness P bolza_length m hm hw p
  obtain ⟨L₀, _, G, L, k, A, c, d, _, _, hG, hc, hTile, hLocalL, hk₀, hk, hCompact, hA, hLength⟩ :=
    exists_reflecting_test_length_lift p htest
  obtain ⟨a, ha⟩ := exists_placements K t
  let S := ((closedDoubleHomeomorph BolzaFN.lengths t).trans F).trans
    (closedDoubleHomeomorph BolzaFN.lengths u).symm
  let R := ((closedDoubleHomeomorph BolzaFN.lengths u).trans G).trans
    (closedDoubleHomeomorph p.lengths (twist p)).symm
  have hR (z : ℍ) : Y.projection (L z) = R (N.projection z) := by
    apply (closedDoubleHomeomorph p.lengths (twist p)).injective
    change closedDoubleHomeomorph p.lengths (twist p) (Y.projection (L z)) =
      closedDoubleHomeomorph p.lengths (twist p)
        ((closedDoubleHomeomorph p.lengths (twist p)).symm
          (G (closedDoubleHomeomorph BolzaFN.lengths u (N.projection z))))
    rw [Homeomorph.apply_symm_apply, closedDoubleHomeomorph_projection, closedDoubleHomeomorph_projection]
    exact hG z
  have hFibL : Fibres N Y L := fun z v => by simp only [hR, R.injective.eq_iff]
  have hRegL := ae_regular_of_energyOn L hFibL hCompact.isClosed.measurableSet hA hLength
  have hFib := composition_fibres S R hT hR
  obtain ⟨κ, hκ₀, hκ₁, hReg⟩ := ae_regular_of_sewn_lifts P bolza_length m hm hw p a c
    L T Y hk₀ hk hRegL ha hc hFib Q F hQ hOff hF hT hS
  have hLocalT := locally_lipschitz_of_sewn_twist P bolza_length m hm hw p a c
    ha hc Q F T hQ hOff hF hT
  refine ⟨S, R, T, L, A, k, κ, hT, hR, hS, hA, hk, hLength, hκ₀, hκ₁,
    locally_lipschitz_composition L T hLocalL hLocalT, hReg, ?_⟩
  intro B hB
  exact composition_energy_of_fixed_banks_of_upstream P bolza_length m hm hw p htest
    Y L₀ L T a c d MetricPants.NativeSeamReflection.project_reflect
    k hk A B hCompact.isClosed.measurableSet hLength
    hA hB ha hc hTile R Q F hR hQ hOff hF hT hS

end Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionEndpoint

#print axioms Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionEndpoint.exists_physical_distortion_lift_of_upstream
