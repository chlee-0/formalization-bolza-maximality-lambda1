/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.SpectralTrace.NativeDeckLiftSphereNormalizer
public import Bolza.SpectralTrace.NativeDeckLiftSphereAffine
public import Bolza.SpectralTrace.NativeDeckLiftAffineMarks

/-! The exact geometric deck action preserves the literal degree-48 invariant. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.NativeDeckLiftInvariantAction

open Set Topology GluedCurve
open scoped ContDiff Manifold
open R2EOctagonBelyiSide.SphereAffine (SphereAut)
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2FMetricTransport.Base (BiholomorphicComparison)
open BolzaTriangleGeometryQuotient (deckQuotient)
open BolzaTriangleGeometryDeckAction (curveDeckAction)
open BolzaTriangleGeometrySphereAction (sphereAction sphereAction_branch)
open BolzaTriangleGeometryInvariant (curveInvariant sphereInvariant)
open NativeDeckLiftInvariance (sphereInvariant_eq_of_fourth_power)
open NativeDeckLiftSphereAffine (exists_affine_of_fixes_infty)
open NativeDeckLiftSphereHolomorphic
  (branchPoints sphereAction_holomorphic sphereAction_mem_branchPoints_iff)
open NativeDeckLiftSphereNormalizer (sphereInvariant_eq_infty_iff exists_normalizer_at_mark)
open NativeDeckLiftAffineMarks (finiteMarks mem_finiteMarks_iff affine_of_mapsTo_finiteMarks)

local notation "IC" => 𝓘(ℂ)

theorem sphereAut_preserves_invariant_of_fixes_infty (e : SphereAut)
    (he : e OnePoint.infty = OnePoint.infty) (hm : MapsTo e branchPoints branchPoints) (z : OnePoint ℂ) :
    sphereInvariant (e z) = sphereInvariant z := by
  obtain ⟨a, b, ha, hf⟩ := exists_affine_of_fixes_infty e.toHomeomorph he
    e.contMDiff e.symm.contMDiff
  have hmaps (x : ℂ) (hx : x ∈ finiteMarks) : a * x + b ∈ finiteMarks := by
    have hx' : (x : OnePoint ℂ) ∈ branchPoints :=
      Or.inr ⟨x, rfl, (mem_finiteMarks_iff x).mp hx⟩
    have he' := hm hx'
    change e (x : OnePoint ℂ) ∈ branchPoints at he'
    rw [show e (x : OnePoint ℂ) = ((a * x + b : ℂ) : OnePoint ℂ) from hf x] at he'
    rcases he' with hi | ⟨y, hy, h⟩
    · exact (OnePoint.coe_ne_infty _ hi).elim
    · apply (mem_finiteMarks_iff _).mpr
      rwa [OnePoint.coe_eq_coe.mp hy]
  obtain ⟨hb, ha4⟩ := affine_of_mapsTo_finiteMarks ha hmaps
  induction z using OnePoint.rec with
  | infty => rw [he]
  | coe z =>
    rw [show e (z : OnePoint ℂ) = ((a * z + b : ℂ) : OnePoint ℂ) from hf z, hb, add_zero]
    exact sphereInvariant_eq_of_fourth_power (by rw [mul_pow, ha4, one_mul])

theorem sphereAction_preserves_invariant {N : Normalization}
    (B : BiholomorphicComparison (octagonQuotient N)) (a : deckQuotient) (z : OnePoint ℂ) :
    sphereInvariant (sphereAction B a z) = sphereInvariant z := by
  let e : SphereAut :=
    { toEquiv := (sphereAction B a).toEquiv
      contMDiff_toFun := sphereAction_holomorphic B a
      contMDiff_invFun := by
        change ContMDiff IC IC ω ((sphereAction B a).symm : OnePoint ℂ → OnePoint ℂ)
        have h := sphereAction_holomorphic B a⁻¹
        rwa [map_inv] at h }
  have hinf : e OnePoint.infty ∈ branchPoints :=
    (sphereAction_mem_branchPoints_iff B a OnePoint.infty).mpr (Or.inl rfl)
  obtain ⟨d, hd, hinv⟩ := exists_normalizer_at_mark _ hinf
  have hm : MapsTo (e.trans d) branchPoints branchPoints := by
    intro w hw
    apply (sphereInvariant_eq_infty_iff _).mp
    change sphereInvariant (d (e w)) = OnePoint.infty
    rw [hinv]
    exact (sphereInvariant_eq_infty_iff _).mpr ((sphereAction_mem_branchPoints_iff B a w).mpr hw)
  exact (hinv (e z)).symm.trans (sphereAut_preserves_invariant_of_fixes_infty (e.trans d) hd hm z)

theorem curveDeckAction_preserves_invariant {N : Normalization}
    (B : BiholomorphicComparison (octagonQuotient N)) (a : deckQuotient) :
    curveInvariant ∘ curveDeckAction B a = curveInvariant := by
  funext p
  change sphereInvariant (BranchProjection.branch (curveDeckAction B a p)) =
    sphereInvariant (BranchProjection.branch p)
  rw [← sphereAction_branch]
  exact sphereAction_preserves_invariant B a (BranchProjection.branch p)

end Bolza.SpectralTrace.NativeDeckLiftInvariantAction
