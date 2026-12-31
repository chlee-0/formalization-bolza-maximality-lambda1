/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.R2TriangleMap.TauCetiR2
import Bolza.R2EOctagonBelyiSide.DeckComplex
import Bolza.SpectralTrace.NativeDeckLift
import Bolza.SpectralTrace.BolzaTriangleGeometryOrbifold

/-! Retain the normalized Belyi comparison from the R2 proof and use it
on a fixed Bolza geometry. The deck action permits a prescribed point
in a fiber of the comparison. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.OctagonMarkedDeveloping

open Topology GluedCurve
open scoped UpperHalfPlane Manifold ContDiff
open R2CCyclicCoverIdentification (betaC betaC_first betaC_infinity)
open R2EOctagonBelyiSide.Points (center midpoint)
open R2EOctagonBelyiSide.Action (XOct pOct pTriangle triangleMap triangleMap_pOct)
open R2EOctagonBelyiSide.NormalizedMap (Normalization betaOct octagonQuotient
  normalization_of_conformalSphere)
open R2EOctagonBelyiSide.Deck (DeckGroup triangleMap_eq_iff_orbit triangleMap_deck_invariant)
open R2EOctagonBelyiSide.DeckComplex (deck_smul_analytic)
open R2FMetricTransport.Base (BiholomorphicComparison)
open WPNativeBolzaEvaluation (Geometry)

theorem normalization_nonempty : Nonempty Normalization := by
  obtain ⟨F⟩ := R2ConformalSphere.ThreeCorners.conformalSphere_of_triangleMap
    (R2TriangleMap.Assembly.hasTriangleMap_of_closedDiscCoordinate
      R2TriangleMap.TauCetiClosedDisc.hasClosedDiscCoordinate)
  exact normalization_of_conformalSphere F

private def deckHomeomorph (g : DeckGroup) : XOct ≃ₜ XOct where
  toFun x := g • x
  invFun x := g⁻¹ • x
  left_inv x := inv_smul_smul g x
  right_inv x := smul_inv_smul g x
  continuous_toFun := continuous_const_smul g
  continuous_invFun := continuous_const_smul g⁻¹

/-- A point of the curve with the prescribed Belyi value can be the
image of the specified arithmetic point in the same fiber. -/
theorem comparison_at (N : Normalization) (z : ℍ) (p : Space)
    (h : betaC p = N.map (pTriangle z)) :
    ∃ F : BiholomorphicComparison (octagonQuotient N), F.homeomorph (pOct z) = p := by
  obtain ⟨F⟩ := R2EOctagonBelyiSide.ConformalComparison.exists_biholomorphicComparison N
  let x := F.homeomorph.symm p
  have hv := congrFun F.beta_comp x
  change betaC (F.homeomorph (F.homeomorph.symm p)) = N.map (triangleMap x) at hv
  rw [F.homeomorph.apply_symm_apply] at hv
  have hx : triangleMap x = triangleMap (pOct z) :=
    N.map.injective (hv.symm.trans (h.trans (congrArg N.map (triangleMap_pOct z)).symm))
  obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (triangleMap_eq_iff_orbit.mp hx)
  let D := deckHomeomorph g
  refine ⟨{
    homeomorph := D.trans F.homeomorph
    holomorphic := F.holomorphic.comp (deck_smul_analytic g)
    inverseHolomorphic := (deck_smul_analytic g⁻¹).comp F.inverseHolomorphic
    beta_comp := ?_
  }, ?_⟩
  · funext y
    change betaC (F.homeomorph (g • y)) = N.map (triangleMap y)
    calc
      _ = N.map (triangleMap (g • y)) := congrFun F.beta_comp (g • y)
      _ = _ := congrArg N.map (triangleMap_deck_invariant g y)
  · change F.homeomorph (g • pOct z) = p
    rw [hg, F.homeomorph.apply_symm_apply]

/-- The midpoint mark used for the real ray from the north pole to the
positive X-axis of the marked sphere. -/
def eastPoint : Space := inclusion false
  (⟨(1, 0), by norm_num [InfinityChart.curve]⟩ : Affine)

/-- The endpoint marking fixes the choice of the positive real axis
among the four finite points over the Belyi value one. -/
theorem exists_axis_comparison (N : Normalization) :
    ∃ F : BiholomorphicComparison (octagonQuotient N),
      BranchProjection.branch (F.homeomorph (pOct center)) = ((0 : ℂ) : OnePoint ℂ) ∧
      BranchProjection.branch (F.homeomorph (pOct midpoint)) = ((1 : ℂ) : OnePoint ℂ) := by
  have he : betaC eastPoint = N.map (pTriangle midpoint) := by
    rw [N.midpoint_one, eastPoint, betaC_first]
    norm_num
  obtain ⟨F, hF⟩ := comparison_at N midpoint eastPoint he
  refine ⟨F, ?_, ?_⟩
  · have h : betaC (F.homeomorph (pOct center)) = ((0 : ℂ) : OnePoint ℂ) :=
      (congrFun F.beta_comp (pOct center)).trans N.center_zero
    rcases point_cases (F.homeomorph (pOct center)) with ⟨v, hv⟩ | hv
    · rw [← hv, betaC_first, OnePoint.coe_eq_coe] at h
      rw [← hv, BranchProjection.branch_first]
      have hzero : v.val.1 = 0 := by
        by_contra hn
        exact pow_ne_zero 4 hn h
      exact congrArg ((↑) : ℂ → OnePoint ℂ) hzero
    · rw [hv, betaC_infinity] at h
      exact (OnePoint.coe_ne_infty (0 : ℂ) h.symm).elim
  · rw [hF, eastPoint, BranchProjection.branch_first]
    rfl

/-- Transfer the arithmetic upper half-plane to the same fixed Bolza cover. -/
def comparisonIsometry (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) : ℍ ≃ᵢ ℍ :=
  BolzaCoverUniqueness.witnessIsometry G (R2FMetricTransport.geometry F)

theorem projection_comparisonIsometry (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) (z : ℍ) :
    G.projection (comparisonIsometry G F z) = F.homeomorph (pOct z) :=
  BolzaCoverUniqueness.witnessIsometry_project G (R2FMetricTransport.geometry F) z

theorem beta_projection (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) (z : ℍ) :
    betaC (G.projection (comparisonIsometry G F z)) = N.map (pTriangle z) := by
  rw [projection_comparisonIsometry]
  exact (congrFun F.beta_comp (pOct z)).trans (congrArg N.map (triangleMap_pOct z))

/-- One marking applies throughout the cover, with the prescribed point
on that same cover. -/
theorem exists_anchored_isometry (G : Geometry) (N : Normalization) (z : ℍ) (p : Space)
    (h : betaC p = N.map (pTriangle z)) :
    ∃ J : ℍ ≃ᵢ ℍ, G.projection (J z) = p ∧
      ∀ w, betaC (G.projection (J w)) = N.map (pTriangle w) := by
  obtain ⟨F, hF⟩ := comparison_at N z p h
  exact ⟨comparisonIsometry G F, (projection_comparisonIsometry G F z).trans hF,
    beta_projection G F⟩

open SpectralTrace.BolzaTriangleGeometryInvariant (curveInvariant)
open SpectralTrace.BolzaTriangleGeometryOrbifold (orbitProjection curveOrbifoldProjection
  curveOrbifoldProjection_apply curveOrbifoldProjection_fiber)
open SpectralTrace.NativeDeckLift (exists_deck_at_ordinary_fiber)
open SpectralTrace.NativeDeckLiftInvariantAction (curveDeckAction_preserves_invariant)

/-- On ordinary fibers the rational octahedral invariant has precisely
the fibers of the finer oriented triangle quotient. -/
theorem invariant_fiber (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) {t : ℂ} (h0 : t ≠ 0) (h1 : t ≠ 1)
    (z w : ℍ) (hz : curveInvariant (G.projection (comparisonIsometry G F z)) = (t : OnePoint ℂ)) :
    curveInvariant (G.projection (comparisonIsometry G F w)) = (t : OnePoint ℂ) ↔
      orbitProjection z = orbitProjection w := by
  let G₀ := R2FMetricTransport.geometry F
  have hp (v : ℍ) : G.projection (comparisonIsometry G F v) = G₀.projection v :=
    BolzaCoverUniqueness.witnessIsometry_project G G₀ v
  rw [hp] at hz
  rw [hp, ← curveOrbifoldProjection_apply F z, ← curveOrbifoldProjection_apply F w,
    curveOrbifoldProjection_fiber]
  constructor
  · intro hw
    exact exists_deck_at_ordinary_fiber F h0 h1 ⟨G₀.projection z, hz⟩ ⟨G₀.projection w, hw⟩
  · rintro ⟨a, ha⟩
    rw [← ha]
    exact (congrFun (curveDeckAction_preserves_invariant F a) (G₀.projection z)).trans hz

end Bolza.KYBall.OctagonMarkedDeveloping

#print axioms Bolza.KYBall.OctagonMarkedDeveloping.normalization_nonempty
#print axioms Bolza.KYBall.OctagonMarkedDeveloping.comparison_at
#print axioms Bolza.KYBall.OctagonMarkedDeveloping.exists_axis_comparison
#print axioms Bolza.KYBall.OctagonMarkedDeveloping.beta_projection
#print axioms Bolza.KYBall.OctagonMarkedDeveloping.exists_anchored_isometry
#print axioms Bolza.KYBall.OctagonMarkedDeveloping.invariant_fiber
