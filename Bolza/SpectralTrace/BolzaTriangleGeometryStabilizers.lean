/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.SpectralTrace.BolzaTriangleGeometryOrbifold
public import Bolza.SpectralTrace.BolzaTriangleGeometryChamber

/-! Exact stabilizer transport from the triangle to the curve action. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.BolzaTriangleGeometryStabilizers

open Topology GluedCurve
open scoped UpperHalfPlane
open Bolza.R2EOctagonBelyiSide.Action (octagonGroup pOct)
open Bolza.R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open Bolza.R2EOctagonBelyiSide.OctagonTopology (octagon_free)
open Bolza.R2EOctagonBelyiSide.Points (center)
open Bolza.SpectralTrace.BolzaTriangleGeometry (nativeProjective_apply vertex_stabilizer_orders)
open Bolza.SpectralTrace.BolzaTriangleGeometryBase (edgeMidpoint)
open Bolza.SpectralTrace.BolzaTriangleGeometryChamber (faceCenter)
open Bolza.SpectralTrace.BolzaTriangleGeometryMirrors (polygon)
open Bolza.SpectralTrace.BolzaTriangleGeometryNormalizer (orientedGroup octagon_le_orientedGroup)
open Bolza.SpectralTrace.BolzaTriangleGeometryPresentation
open Bolza.SpectralTrace.BolzaTriangleGeometryQuotient (octagonDeck deckQuotient deckProjection)
open Bolza.SpectralTrace.BolzaTriangleGeometryIndex (deckQuotient_card)
open Bolza.SpectralTrace.BolzaTriangleGeometryDeckAction
open Bolza.SpectralTrace.BolzaTriangleGeometryOrbifold
open Bolza.R2FMetricTransport (geometry)
open Bolza.R2FMetricTransport.Base (BiholomorphicComparison)

variable {N : Normalization} (B : BiholomorphicComparison (octagonQuotient N))

abbrev CurveStabilizer (p : Space) := {a : deckQuotient // curveDeckAction B a p = p}

def native : polygon.triangleGroup ≃* orientedGroup :=
  projectivePresentation.symm.trans nativePresentation

theorem native_move (g : polygon.triangleGroup) (z : ℍ) :
    (native g : ℍ ≃ᵢ ℍ) z = g • z := by
  change (nativePresentation (projectivePresentation.symm g) : ℍ ≃ᵢ ℍ) z = _
  rw [nativePresentation_apply, nativeProjective_apply, projectivePresentation.apply_symm_apply]
  <;> rfl

def stabilizerMap (z : ℍ) :
    MulAction.stabilizer polygon.triangleGroup z → CurveStabilizer B ((geometry B).projection z) :=
  fun g => ⟨deckProjection (native g.val), by
    rw [curveDeckAction_projection, native_move, MulAction.mem_stabilizer_iff.mp g.property]⟩

theorem native_fix_eq_of_deck_eq {z : ℍ} {g h : orientedGroup}
    (hg : (g : ℍ ≃ᵢ ℍ) z = z) (hh : (h : ℍ ≃ᵢ ℍ) z = z)
    (hproj : deckProjection g = deckProjection h) : g = h := by
  have hker : g * h⁻¹ ∈ octagonDeck := by
    apply (QuotientGroup.eq_one_iff (N := octagonDeck) _).mp
    change deckProjection (g * h⁻¹) = 1
    rw [map_mul, map_inv, hproj, mul_inv_cancel]
  let k : octagonGroup := ⟨((g * h⁻¹ : orientedGroup) : ℍ ≃ᵢ ℍ), hker⟩
  have hk : (k : ℍ ≃ᵢ ℍ) z = z := by
    change (g : ℍ ≃ᵢ ℍ) ((h : ℍ ≃ᵢ ℍ).symm z) = z
    rw [← hh, (h : ℍ ≃ᵢ ℍ).symm_apply_apply, hh, hg]
  have h1 := congrArg (fun k : octagonGroup => (k : ℍ ≃ᵢ ℍ)) (octagon_free k z hk)
  exact eq_of_mul_inv_eq_one (Subtype.ext h1)

theorem stabilizerMap_injective (z : ℍ) : Function.Injective (stabilizerMap B z) := by
  intro g h hgh
  apply Subtype.ext
  apply native.injective
  apply native_fix_eq_of_deck_eq (z := z)
  · rw [native_move, MulAction.mem_stabilizer_iff.mp g.property]
  · rw [native_move, MulAction.mem_stabilizer_iff.mp h.property]
  · exact congrArg Subtype.val hgh

theorem stabilizerMap_surjective (z : ℍ) : Function.Surjective (stabilizerMap B z) := by
  rintro ⟨a, ha⟩
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective octagonDeck a
  rw [curveDeckAction_projection] at ha
  have he : pOct ((g : ℍ ≃ᵢ ℍ) z) = pOct z := B.homeomorph.injective ha
  obtain ⟨k, hk⟩ := (ThinPartEmbeddedCollar.ambientProjection_eq_iff octagonGroup _ _).mp he
  let l : orientedGroup := ⟨(k : ℍ ≃ᵢ ℍ), octagon_le_orientedGroup k.property⟩
  have hl : l ∈ octagonDeck := k.property
  have hfix : ((l * g : orientedGroup) : ℍ ≃ᵢ ℍ) z = z := hk
  refine ⟨⟨native.symm (l * g), MulAction.mem_stabilizer_iff.mpr ?_⟩, ?_⟩
  · rwa [← native_move, native.apply_symm_apply]
  · apply Subtype.ext
    change deckProjection (native (native.symm (l * g))) = deckProjection g
    have hl1 : deckProjection l = 1 := (QuotientGroup.eq_one_iff (N := octagonDeck) l).mpr hl
    rw [native.apply_symm_apply, map_mul, hl1, one_mul]

/-- Freeness of the surface deck group identifies each upstairs stabilizer
with the stabilizer on the actual Bolza curve. -/
def stabilizerEquiv (z : ℍ) :
    MulAction.stabilizer polygon.triangleGroup z ≃ CurveStabilizer B ((geometry B).projection z) :=
  Equiv.ofBijective (stabilizerMap B z)
    ⟨stabilizerMap_injective B z, stabilizerMap_surjective B z⟩

theorem curve_stabilizer_orders :
    Nat.card (CurveStabilizer B ((geometry B).projection center)) = 8 ∧
      Nat.card (CurveStabilizer B ((geometry B).projection faceCenter)) = 3 ∧
      Nat.card (CurveStabilizer B ((geometry B).projection edgeMidpoint)) = 2 := by
  simpa only [← Nat.card_congr (stabilizerEquiv B center),
    ← Nat.card_congr (stabilizerEquiv B faceCenter), ← Nat.card_congr (stabilizerEquiv B edgeMidpoint)]
    using vertex_stabilizer_orders

/-- Ordinary fibers of the geometric orbifold map contain 48 points. -/
theorem curveOrbifoldProjection_free_fiber_card (p : Space)
    (hfree : ∀ a : deckQuotient, curveDeckAction B a p = p → a = 1) :
    Nat.card {q : Space // curveOrbifoldProjection B q = curveOrbifoldProjection B p} = 48 := by
  let f := fun a : deckQuotient =>
    (⟨curveDeckAction B a p,
      ((curveOrbifoldProjection_fiber B p _).mpr ⟨a, rfl⟩).symm⟩ :
      {q : Space // curveOrbifoldProjection B q = curveOrbifoldProjection B p})
  have hf : Function.Injective f := by
    intro a b hh
    have h := congrArg Subtype.val hh
    have he : curveDeckAction B (b⁻¹ * a) p = p := by
      change curveDeckAction B a p = curveDeckAction B b p at h
      rw [map_mul, Homeomorph.mul_apply, h, ← Homeomorph.mul_apply, ← map_mul,
        inv_mul_cancel, map_one] <;> rfl
    exact (inv_mul_eq_one.mp (hfree _ he)).symm
  have hs : Function.Surjective f := by
    rintro ⟨q, hq⟩
    obtain ⟨a, ha⟩ := (curveOrbifoldProjection_fiber B p q).mp hq.symm
    exact ⟨a, Subtype.ext ha⟩
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨hf, hs⟩)]
  exact deckQuotient_card

end Bolza.SpectralTrace.BolzaTriangleGeometryStabilizers
