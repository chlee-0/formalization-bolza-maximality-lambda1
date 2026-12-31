/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.FirstEigenspace.Deck
import Bolza.SpectralTrace.SigmaLiftBase
import Bolza.SpectralTrace.FirstEigenspace.Invariant
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.LineCharacter

open FirstEigenspace.Invariant (Stable)

/-- An invariant real line for a norm-preserving representation is acted on
by a real character of absolute value one. -/
theorem exists_character {D W : Type*} [Group D] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (U : Representation ℝ D W) (S : Submodule ℝ W)
    (hd : Module.finrank ℝ S = 1) (hS : ∀ d, Stable S (U d))
    (hNorm : ∀ d w, ‖U d w‖ = ‖w‖) :
    ∃ (w : W) (χ : D →* ℝ), w ∈ S ∧ w ≠ 0 ∧
      (∀ d, U d w = χ d • w) ∧ ∀ d, ‖χ d‖ = 1 := by
  letI : Nontrivial S := Module.nontrivial_of_finrank_pos (by rw [hd]; exact Nat.zero_lt_succ 0)
  obtain ⟨v, hv⟩ := exists_ne (0 : S)
  let w : W := v
  have hw : w ≠ 0 := fun h => hv (Subtype.ext h)
  have hm (d : D) : ∃ c : ℝ, c • w = U d w := by
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' v hv).mp hd
      ⟨U d w, hS d w v.property⟩
    exact ⟨c, congrArg (fun x : S => (x : W)) hc⟩
  choose c hc using hm
  let χ : D →* ℝ :=
    { toFun := c
      map_one' := by
        apply smul_left_injective ℝ hw
        change c 1 • w = (1 : ℝ) • w
        rw [hc 1, map_one, Module.End.one_apply, one_smul]
      map_mul' := fun d g => by
        apply smul_left_injective ℝ hw
        change c (d * g) • w = (c d * c g) • w
        calc
          _ = U (d * g) w := hc (d * g)
          _ = U d (U g w) := by rw [map_mul, Module.End.mul_apply]
          _ = c g • (c d • w) := by rw [← hc g, map_smul, ← hc d]
          _ = _ := by rw [smul_smul, mul_comm (c g) (c d)] }
  refine ⟨w, χ, v.property, hw, fun d => (hc d).symm, fun d => ?_⟩
  change ‖c d‖ = 1
  have h := congrArg norm (hc d)
  rw [norm_smul, hNorm] at h
  exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hw) (h.trans (one_mul ‖w‖).symm)

open GluedCurve MeasureTheory
open scoped UpperHalfPlane
open R2FMetricTransport (geometry)
open SigmaLiftBase (markedComparison)
open EigenRegularityNative (eigenspaceAt nativeVolume)
open BolzaTriangleGeometryNormalizer (orientedGroup)
open BolzaTriangleGeometryQuotient (deckQuotient deckProjection)
open BolzaTriangleGeometryDeckAction (curveDeckAction)
open FirstEigenspace.Deck (eigenspaceAction pullback)
open NativeSectorEquivarianceL2 (inversePullback_inv_ae)

local notation "B" => markedComparison
private abbrev G := geometry markedComparison

/-- On the marked geometry, turn the inverse pullback of an invariant
eigenline into the forward almost-everywhere character of the scalar lift. -/
theorem native_character_of_line (A : ThinPartAmbientL2.Cover G.group G.disjoint) (e : ℝ)
    (S : Submodule ℝ (eigenspaceAt G A e)) (hd : Module.finrank ℝ S = 1)
    (hS : ∀ d, Stable S (eigenspaceAction B A e d)) :
    ∃ (v : Lp ℝ 2 (nativeVolume G)) (χ : orientedGroup →* ℝ),
      v ∈ eigenspaceAt G A e ∧ v ≠ 0 ∧ (∀ γ, ‖χ γ‖ = 1) ∧
      ∀ γ : orientedGroup,
        (fun x => v (curveDeckAction B (deckProjection γ) x)) =ᵐ[nativeVolume G]
          fun x => χ γ * v x := by
  have hNorm (d : deckQuotient) (v : eigenspaceAt G A e) :
      ‖eigenspaceAction B A e d v‖ = ‖v‖ := by
    change ‖Lp.compMeasurePreserving (curveDeckAction B d⁻¹)
      (NativeDeckLiftVolume.deck_measurePreserving B d⁻¹) (v : Lp ℝ 2 (nativeVolume G))‖ = ‖(v : Lp ℝ 2 (nativeVolume G))‖
    exact Lp.norm_compMeasurePreserving _ _
  obtain ⟨v, c, _, hv, hc, hAbs⟩ := exists_character (eigenspaceAction B A e) S hd hS hNorm
  let χ : orientedGroup →* ℝ :=
    { toFun := fun γ => c ((deckProjection γ)⁻¹)
      map_one' := by simp
      map_mul' := fun γ δ => by simp only [map_mul, mul_inv_rev, mul_comm] }
  refine ⟨v, χ, v.property, fun h => hv (Subtype.ext h), fun γ => hAbs _, fun γ => ?_⟩
  let d := deckProjection γ
  let f : Lp ℝ 2 (nativeVolume G) := v
  have h := inversePullback_inv_ae (nativeVolume G) (curveDeckAction B)
    (NativeDeckLiftVolume.deck_measurePreserving B) d f
  change (pullback B d⁻¹ f : Space → ℝ) =ᵐ[nativeVolume G] fun x => f (curveDeckAction B d x) at h
  have he : pullback B d⁻¹ f = χ γ • f := congrArg (fun a : eigenspaceAt G A e => (a : Lp ℝ 2 (nativeVolume G))) (hc d⁻¹)
  rw [he] at h
  exact h.symm.trans (Lp.coeFn_smul (χ γ) f)

set_option pp.fullNames true in
#print axioms exists_character
set_option pp.fullNames true in
#print axioms native_character_of_line

end Bolza.SpectralTrace.LineCharacter
