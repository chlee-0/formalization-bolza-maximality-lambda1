/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.SpectralTrace.BolzaTriangleGeometryDeckAction
public import Bolza.SpectralTrace.BolzaTriangleGeometrySignature

/-!
The action on the marked curve has exactly the fibers of the actual TauCeti
triangle orbit projection, including the elliptic fibers.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.BolzaTriangleGeometryOrbifold

open Topology GluedCurve
open scoped UpperHalfPlane
open Bolza.R2EOctagonBelyiSide.Action (XOct octagonGroup pOct)
open Bolza.R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open Bolza.SpectralTrace.BolzaTriangleGeometry (nativeProjective_apply)
open Bolza.SpectralTrace.BolzaTriangleGeometryMirrors (polygon)
open Bolza.SpectralTrace.BolzaTriangleGeometryNormalizer (orientedGroup octagon_le_orientedGroup)
open Bolza.SpectralTrace.BolzaTriangleGeometryPresentation
open Bolza.SpectralTrace.BolzaTriangleGeometryQuotient (deckQuotient deckProjection)
open Bolza.SpectralTrace.BolzaTriangleGeometryCurveAction (curve_projection_surjective)
open Bolza.SpectralTrace.BolzaTriangleGeometryDeckAction
open Bolza.R2FMetricTransport (geometry)
open Bolza.R2FMetricTransport.Base (BiholomorphicComparison)
open ThinPartEmbeddedCollar (ambientOrbit)

abbrev Orbifold := MulAction.orbitRel.Quotient polygon.triangleGroup ℍ

abbrev orbitProjection (z : ℍ) : Orbifold := Quotient.mk'' z

/-- The pinned projective action and the native effective action have identical orbits. -/
theorem orbitProjection_eq_iff (z w : ℍ) :
    orbitProjection z = orbitProjection w ↔
      ∃ g : orientedGroup, (g : ℍ ≃ᵢ ℍ) z = w := by
  constructor
  · intro h
    have hw : w ∈ MulAction.orbit polygon.triangleGroup z := Quotient.exact h.symm
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp hw
    let a := projectivePresentation.symm g
    refine ⟨nativePresentation a, ?_⟩
    rw [nativePresentation_apply, nativeProjective_apply, projectivePresentation.apply_symm_apply]
    exact hg
  · rintro ⟨g, hg⟩
    obtain ⟨a, rfl⟩ := nativePresentation.surjective g
    rw [nativePresentation_apply, nativeProjective_apply] at hg
    have hw : w ∈ MulAction.orbit polygon.triangleGroup z :=
      MulAction.mem_orbit_iff.mpr ⟨projectivePresentation a, hg⟩
    exact (Quotient.sound hw).symm

/-- Public because the exposed `curveOrbifoldProjection` uses it (4.37 module system). -/
def fromOctagon : XOct → Orbifold :=
  Quotient.lift orbitProjection (by
    rintro z w ⟨g, hg⟩
    exact (orbitProjection_eq_iff z w).mpr
      ⟨⟨(g : ℍ ≃ᵢ ℍ), octagon_le_orientedGroup g.property⟩, hg⟩)

variable {N : Normalization} (B : BiholomorphicComparison (octagonQuotient N))

/-- The whole Bolza curve maps to the oriented triangle orbit quotient. -/
def curveOrbifoldProjection : Space → Orbifold := fromOctagon ∘ B.homeomorph.symm

theorem curveOrbifoldProjection_apply (z : ℍ) :
    curveOrbifoldProjection B ((geometry B).projection z) = orbitProjection z := by
  change fromOctagon (B.homeomorph.symm (B.homeomorph (pOct z))) = _
  rw [B.homeomorph.symm_apply_apply] <;> rfl

theorem curveOrbifoldProjection_isQuotientMap : IsQuotientMap (curveOrbifoldProjection B) := by
  have hp : IsQuotientMap (geometry B).projection :=
    B.homeomorph.isQuotientMap.comp (isQuotientMap_quotient_mk' (s := ambientOrbit octagonGroup))
  apply IsQuotientMap.of_comp_isQuotientMap hp
  have he : curveOrbifoldProjection B ∘ (geometry B).projection = orbitProjection :=
    funext (curveOrbifoldProjection_apply B)
  rw [he]
  exact isQuotientMap_quotient_mk'

/-- Every fiber of the triangle projection on the actual curve is precisely
one orbit of the faithful degree-48 group. -/
theorem curveOrbifoldProjection_fiber (p q : Space) :
    curveOrbifoldProjection B p = curveOrbifoldProjection B q ↔
      ∃ a : deckQuotient, curveDeckAction B a p = q := by
  have hs := curve_projection_surjective (G := geometry B) B.homeomorph (fun _ => rfl)
  obtain ⟨z, rfl⟩ := hs p
  obtain ⟨w, rfl⟩ := hs q
  rw [curveOrbifoldProjection_apply, curveOrbifoldProjection_apply, orbitProjection_eq_iff]
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨deckProjection g, ?_⟩
    rw [curveDeckAction_projection, hg]
  · rintro ⟨a, ha⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ a
    rw [curveDeckAction_projection] at ha
    have he : pOct ((g : ℍ ≃ᵢ ℍ) z) = pOct w := B.homeomorph.injective ha
    obtain ⟨k, hk⟩ := (ThinPartEmbeddedCollar.ambientProjection_eq_iff octagonGroup _ _).mp he
    let l : orientedGroup := ⟨(k : ℍ ≃ᵢ ℍ), octagon_le_orientedGroup k.property⟩
    exact ⟨l * g, hk⟩

end Bolza.SpectralTrace.BolzaTriangleGeometryOrbifold
