/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.EigenGradient
import Bolza.SpectralTrace.LineCellIntegral
import Bolza.SpectralTrace.LineNativeExclusion
import Bolza.SpectralTrace.PlaneCap
import Bolza.SpectralTrace.PlaneExclusion
import Bolza.SpectralTrace.SigmaExclusionVolume

/-! Exclusion of invariant planes in the marked Bolza eigenspaces for nonzero eigenvalues at most four. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.PlaneNativeExclusion

open GluedCurve MeasureTheory Module
open scoped UpperHalfPlane InnerProductSpace
open PlaneTestMargins (w2Trace)
open BolzaTriangleGeometry (orientedFundamentalPolygon)
open BolzaTriangleGeometryDeckAction (curveDeckAction curveDeckAction_projection)
open BolzaTriangleGeometryNormalizer (orientedGroup)
open BolzaTriangleGeometryQuotient (deckQuotient deckProjection abstractProjection abstractProjection_surjective)
open EigenRegularityNative (eigenspaceAt nativeVolume)
open FirstEigenspace.Deck (eigenspaceAction)
open FirstEigenspace.Invariant (Stable)
open R2FMetricTransport (geometry)
open SigmaCapClassesElliptic (coneOrder coneRotation)
open SigmaLiftBase (markedComparison)
open TauCeti (TriangleGroup)
open ThinPartAmbientCharts (action)

private abbrev G := geometry markedComparison
local instance : MulAction orientedGroup ℍ := action orientedGroup

/-- The deck group preserves the inner product of the native eigenspace. -/
theorem action_inner (A : ThinPartAmbientL2.Cover G.group G.disjoint) (e : ℝ) (d : deckQuotient) (x y : eigenspaceAt G A e) :
    ⟪eigenspaceAction markedComparison A e d x, eigenspaceAction markedComparison A e d y⟫_ℝ = ⟪x, y⟫_ℝ :=
  (Lp.compMeasurePreservingₗᵢ ℝ (curveDeckAction markedComparison d⁻¹)
    (NativeDeckLiftVolume.deck_measurePreserving markedComparison d⁻¹)).inner_map_map (x : Lp ℝ 2 (nativeVolume G)) y

theorem deck_generators :
    Subgroup.closure {abstractProjection (TriangleGroup.x 8 3 2), abstractProjection (TriangleGroup.y 8 3 2)} = ⊤ := by
  have h := MonoidHom.map_closure abstractProjection {TriangleGroup.x 8 3 2, TriangleGroup.y 8 3 2}
  rw [TriangleGroup.closure_x_y, Set.image_pair] at h
  rw [← h]
  exact Subgroup.map_top_of_surjective _ abstractProjection_surjective

/-- Every invariant plane of the native oriented action has an eigenvalue outside the interval of nonzero eigenvalues at most four. -/
theorem not_invariant_plane (A : ThinPartAmbientL2.Cover G.group G.disjoint) {e : ℝ} (he : e ≠ 0) (hle : e ≤ 4)
    (S : Submodule ℝ (eigenspaceAt G A e)) (hd : finrank ℝ S = 2)
    (hS : ∀ d, Stable S (eigenspaceAction markedComparison A e d)) : False := by
  have hS' : ∀ d, SmallRepresentation.Stable S (eigenspaceAction markedComparison A e d) := hS
  have P := PlaneExclusion.traces (eigenspaceAction markedComparison A e)
    (x := abstractProjection (TriangleGroup.x 8 3 2)) (y := abstractProjection (TriangleGroup.y 8 3 2))
    (z := abstractProjection (TriangleGroup.z 8 3 2))
    (by rw [← map_pow, TriangleGroup.x_pow, map_one]) (by rw [← map_pow, TriangleGroup.y_pow, map_one])
    (by rw [← map_pow, TriangleGroup.z_pow, map_one])
    (by rw [← map_mul, ← map_mul, TriangleGroup.z_mul_y_mul_x, map_one]) deck_generators
    (fun L hL h1 => LineNativeExclusion.not_invariant_line A he hle L h1 hL) hS' hd
  obtain ⟨b, R, χ, hb, -, hχ, hinv, htr⟩ := PlaneFrame.exists_unitary (eigenspaceAction markedComparison A e) S hS'
    (action_inner A e) hd
  have hp := SigmaLiftMeasure.projection_quasiMeasurePreserving markedComparison
  -- the lifts
  have hl (j : Fin 2) := EigenGradient.exists_smooth_lift G A ((eigenspaceAt G A e).smul_mem (Real.sqrt 24) (b j).2)
  choose f hf hfb _ hfe using hl
  have hfb' (j : Fin 2) : f j =ᵐ[volume] fun z => Real.sqrt 24 * (b j : Lp ℝ 2 (nativeVolume G)) (G.projection z) := by
    filter_upwards [hfb j, hp.ae (Lp.coeFn_smul (Real.sqrt 24) (b j : Lp ℝ 2 (nativeVolume G)))] with z h1 h2
    rw [h1]
    exact h2
  -- the deck action on the basis
  have hdeck (γ : orientedGroup) (j : Fin 2) :
      (fun z : ℍ => (b j : Lp ℝ 2 (nativeVolume G)) (G.projection (γ • z))) =ᵐ[volume]
        fun z => ∑ i, R (deckProjection γ) j i * (b i : Lp ℝ 2 (nativeVolume G)) (G.projection z) := by
    have h1 := NativeSectorEquivarianceL2.inversePullback_inv_ae (nativeVolume G) (curveDeckAction markedComparison)
      (NativeDeckLiftVolume.deck_measurePreserving markedComparison) (deckProjection γ) (b j : Lp ℝ 2 (nativeVolume G))
    have h2 := congrArg (Subtype.val : eigenspaceAt G A e → Lp ℝ 2 (nativeVolume G)) (hinv (deckProjection γ) j)
    rw [Fin.sum_univ_two] at h2
    change NativeSectorEquivarianceL2.inversePullback (nativeVolume G) (curveDeckAction markedComparison)
      (NativeDeckLiftVolume.deck_measurePreserving markedComparison) ℝ (deckProjection γ)⁻¹ (b j : Lp ℝ 2 (nativeVolume G)) =
        R (deckProjection γ) j 0 • (b 0 : Lp ℝ 2 (nativeVolume G)) + R (deckProjection γ) j 1 • (b 1 : Lp ℝ 2 (nativeVolume G)) at h2
    rw [h2] at h1
    filter_upwards [hp.ae h1, hp.ae (Lp.coeFn_add (R (deckProjection γ) j 0 • (b 0 : Lp ℝ 2 (nativeVolume G)))
      (R (deckProjection γ) j 1 • (b 1 : Lp ℝ 2 (nativeVolume G)))),
      hp.ae (Lp.coeFn_smul (R (deckProjection γ) j 0) (b 0 : Lp ℝ 2 (nativeVolume G))),
      hp.ae (Lp.coeFn_smul (R (deckProjection γ) j 1) (b 1 : Lp ℝ 2 (nativeVolume G)))] with z a1 a2 a3 a4
    rw [a2, Pi.add_apply, a3, a4, curveDeckAction_projection] at a1
    rw [Fin.sum_univ_two]
    exact a1.symm
  letI : (volume : Measure ℍ).IsOpenPosMeasure := SigmaExclusionVolume.hyperbolicVolume_isOpenPosMeasure
  obtain ⟨v, u, hv, hu, hsm, hlap, hvu⟩ := PlaneExclusion.exists_plane_mode (F := orientedFundamentalPolygon)
    (b := fun j => (b j : Lp ℝ 2 (nativeVolume G))) (hb.comp_linearIsometry (eigenspaceAt G A e).subtypeₗᵢ)
    (χ.comp deckProjection) (fun γ => R (deckProjection γ)) (fun γ => hχ _)
    (fun γ => (γ : ℍ ≃ᵢ ℍ).continuous) OrientedTriangleDomainAction.oriented_measurePreserving hdeck
    (fun g hg hi => LineCellIntegral.polygon_integral g hg hi) hf hfb' hfe
  refine absurd hle (not_le.mpr (PlaneCap.four_lt_of_plane_mode (χ.comp deckProjection) ?_ e v u hv hu hsm hlap hvu))
  intro i n hn
  obtain ⟨t8, t3⟩ := P.table
  have key (g : deckQuotient) : (χ (g ^ n)).val.trace = ((LinearMap.trace ℝ S ((hS' g).act ^ n) : ℝ) : ℂ) := by
    rw [htr, ← PlaneExclusion.restricted_pow (eigenspaceAction markedComparison A e) hS' g n]
    rfl
  rw [MonoidHom.comp_apply, map_pow]
  refine (key _).trans ?_
  fin_cases i
  · refine (congrArg Complex.ofReal (t8 n)).trans ?_
    change _ = (if n % 2 = 0 then (2 : ℂ) else 0)
    split_ifs <;> simp
  · refine (congrArg Complex.ofReal (t3 n hn)).trans ?_
    change _ = (-1 : ℂ)
    simp
  · obtain rfl : n = 1 := by
      have := Finset.mem_Ico.mp hn
      change 1 ≤ n ∧ n < 2 at this
      omega
    refine (congrArg Complex.ofReal ((congrArg (LinearMap.trace ℝ S) (pow_one _)).trans P.half)).trans ?_
    change _ = (0 : ℂ)
    simp

end Bolza.SpectralTrace.PlaneNativeExclusion

#print axioms Bolza.SpectralTrace.PlaneNativeExclusion.action_inner
#print axioms Bolza.SpectralTrace.PlaneNativeExclusion.deck_generators
#print axioms Bolza.SpectralTrace.PlaneNativeExclusion.not_invariant_plane
