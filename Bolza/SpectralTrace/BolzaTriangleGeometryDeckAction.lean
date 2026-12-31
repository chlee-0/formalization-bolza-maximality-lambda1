/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.SpectralTrace.BolzaTriangleGeometryHyperelliptic

/-! The order-48 group acting on the marked curve and its central involution. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.BolzaTriangleGeometryDeckAction

open Topology GluedCurve
open scoped UpperHalfPlane
open Bolza.R2EOctagonBelyiSide.Action (pOct)
open Bolza.R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open Bolza.SpectralTrace.BolzaTriangleGeometryNormalizer (orientedGroup)
open Bolza.SpectralTrace.BolzaTriangleGeometryPresentation (nativePresentation)
open Bolza.SpectralTrace.BolzaTriangleGeometryQuotient
open Bolza.SpectralTrace.BolzaTriangleGeometryCurveAction
open Bolza.SpectralTrace.BolzaTriangleGeometryHyperelliptic (fourth_rotation_projects)
open Bolza.R2FMetricTransport (geometry geometry_group_eq)
open Bolza.R2FMetricTransport.Base (BiholomorphicComparison)
open Bolza.GlobalReciprocal (hyperelliptic)
open TauCeti (TriangleGroup)

variable {N : Normalization} (B : BiholomorphicComparison (octagonQuotient N))

/-- The quotient by the literal side-pairing deck group acts on the actual curve. -/
def curveDeckAction : deckQuotient →* (Space ≃ₜ Space) :=
  QuotientGroup.lift octagonDeck (curveAction (G := geometry B) B.homeomorph (fun _ => rfl))
    (le_of_eq (curveAction_kernel B.homeomorph (fun _ => rfl) (geometry_group_eq B)).symm)

theorem curveDeckAction_projection (g : orientedGroup) (z : ℍ) :
    curveDeckAction B (deckProjection g) ((geometry B).projection z) =
      (geometry B).projection ((g : ℍ ≃ᵢ ℍ) z) := by
  rw [curveDeckAction, QuotientGroup.mk'_apply, QuotientGroup.lift_mk]
  exact curveAction_apply B.homeomorph (fun _ => rfl) g z

theorem curveDeckAction_injective : Function.Injective (curveDeckAction B) := by
  apply (injective_iff_map_eq_one _).mpr
  intro a ha
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective octagonDeck a
  rw [curveDeckAction, QuotientGroup.mk'_apply, QuotientGroup.lift_mk] at ha
  apply (QuotientGroup.eq_one_iff (N := octagonDeck) g).mpr
  have hg : g ∈ (curveAction (G := geometry B) B.homeomorph (fun _ => rfl)).ker :=
    MonoidHom.mem_ker.mpr ha
  rw [curveAction_kernel B.homeomorph (fun _ => rfl) (geometry_group_eq B)] at hg
  exact hg

private theorem centralTurn_eq_projection :
    centralTurn = deckProjection (nativePresentation (TriangleGroup.x 8 3 2) ^ 4) := by
  simp only [centralTurn, map_pow, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]

/-- The central involution of the generated quotient is the actual
hyperelliptic involution, at every point of the algebraic curve. -/
theorem centralTurn_acts_as_hyperelliptic (p : Space) :
    curveDeckAction B centralTurn p = hyperelliptic p := by
  obtain ⟨z, rfl⟩ :=
    curve_projection_surjective (G := geometry B) B.homeomorph (fun _ => rfl) p
  rw [centralTurn_eq_projection, curveDeckAction_projection, native_x_four]
  exact fourth_rotation_projects N B.homeomorph B.beta_comp z

theorem curveDeckAction_commutes_hyperelliptic (a : deckQuotient) (p : Space) :
    curveDeckAction B a (hyperelliptic p) = hyperelliptic (curveDeckAction B a p) := by
  have hc := (Subgroup.mem_center_iff.mp centralTurn_mem_center) a
  rw [← centralTurn_acts_as_hyperelliptic B p,
    ← centralTurn_acts_as_hyperelliptic B (curveDeckAction B a p),
    ← Homeomorph.mul_apply, ← Homeomorph.mul_apply, ← map_mul, ← map_mul]
  exact congrArg (fun x => curveDeckAction B x p) hc

end Bolza.SpectralTrace.BolzaTriangleGeometryDeckAction
