/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.SpectralTrace.NativeDeckLiftBranchGerms
public import Bolza.SpectralTrace.NativeDeckLiftHolomorphic
public import Bolza.SpectralTrace.BolzaTriangleGeometrySphereAction
public import Bolza.R2EOctagonBelyiSide.RemovableComparison

/-! Analytic descent of the geometric action to the branch sphere. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.NativeDeckLiftSphereHolomorphic

open Set Filter Topology Complex GluedCurve
open scoped ContDiff Manifold
open BranchProjection (branch singleton_coordinate_fiber fourth_roots)
open GlobalReciprocal (hyperelliptic)
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2EOctagonBelyiSide.RemovableComparison (contMDiff_of_finite_exceptional)
open R2FMetricTransport.Base (BiholomorphicComparison)
open BolzaTriangleGeometryQuotient (deckQuotient)
open BolzaTriangleGeometryDeckAction (curveDeckAction curveDeckAction_commutes_hyperelliptic)
open BolzaTriangleGeometrySphereAction (sphereAction sphereAction_branch branch_surjective)
open NativeDeckLiftBranchGerms (branch_analyticAt_nonfixed branch_right_inverse_germ)
open NativeDeckLiftHolomorphic (curveDeckAction_holomorphic)

local notation "IC" => 𝓘(ℂ)

def branchPoints : Set (OnePoint ℂ) :=
  {z | z = OnePoint.infty ∨ ∃ x : ℂ, z = (x : OnePoint ℂ) ∧ (x = 0 ∨ x ^ 4 = 1)}

theorem branchPoints_finite : branchPoints.Finite := by
  refine (show ({OnePoint.infty, ((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ),
    ((-1 : ℂ) : OnePoint ℂ), (I : OnePoint ℂ), ((-I : ℂ) : OnePoint ℂ)} : Set (OnePoint ℂ)).Finite
    from by simp).subset ?_
  rintro z (rfl | ⟨x, rfl, hx⟩)
  · simp
  · rw [fourth_roots] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp

theorem branch_mem_branchPoints_iff (p : Space) :
    branch p ∈ branchPoints ↔ hyperelliptic p = p :=
  (singleton_coordinate_fiber p).symm.trans (HyperellipticQuotient.singleton_fiber p)

theorem sphereAction_mem_branchPoints_iff {N : Normalization}
    (B : BiholomorphicComparison (octagonQuotient N)) (a : deckQuotient) (z : OnePoint ℂ) :
    sphereAction B a z ∈ branchPoints ↔ z ∈ branchPoints := by
  obtain ⟨p, rfl⟩ := branch_surjective z
  rw [sphereAction_branch, branch_mem_branchPoints_iff, branch_mem_branchPoints_iff,
    ← curveDeckAction_commutes_hyperelliptic]
  exact (curveDeckAction B a).injective.eq_iff

theorem sphereAction_holomorphic {N : Normalization}
    (B : BiholomorphicComparison (octagonQuotient N)) (a : deckQuotient) :
    ContMDiff IC IC ω (sphereAction B a : OnePoint ℂ → OnePoint ℂ) := by
  apply contMDiff_of_finite_exceptional (sphereAction B a).continuous branchPoints_finite
  intro z hz
  obtain ⟨p, rfl⟩ := branch_surjective z
  have hp : hyperelliptic p ≠ p := fun h => hz ((branch_mem_branchPoints_iff p).mpr h)
  obtain ⟨s, he, hs, hright⟩ := branch_right_inverse_germ p hp
  have ha : hyperelliptic (curveDeckAction B a p) ≠ curveDeckAction B a p := by
    rw [← curveDeckAction_commutes_hyperelliptic]
    exact fun h => hp ((curveDeckAction B a).injective h)
  have hd := (curveDeckAction_holomorphic B a) (s (branch p))
  have hb := branch_analyticAt_nonfixed (curveDeckAction B a p) ha
  rw [← he] at hb
  apply (hb.comp (branch p) (hd.comp (branch p) hs)).congr_of_eventuallyEq
  filter_upwards [hright] with w hw
  change sphereAction B a w = branch (curveDeckAction B a (s w))
  change branch (s w) = w at hw
  exact (congrArg (sphereAction B a) hw).symm.trans (sphereAction_branch B a (s w))

end Bolza.SpectralTrace.NativeDeckLiftSphereHolomorphic
