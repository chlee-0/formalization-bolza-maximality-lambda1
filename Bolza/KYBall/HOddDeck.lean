/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.HOddPullback
import Bolza.KYBall.FrameRealizeColumns

/-! The central deck action on the rotation copy and the antipodal commutation
laws for the three rotations used to prove irreducibility. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.HOddDeck

open GluedCurve MeasureTheory SpectralTrace
open scoped ENNReal
open MarkedFrameTypes
open FrameRealizeColumns (Cover Volume ColumnSpace)
open GeneratorTransport (Generator)
open BolzaTriangleGeometryDeckAction (curveDeckAction centralTurn_acts_as_hyperelliptic)
open BolzaTriangleGeometryQuotient (deckQuotient centralTurn)
open BolzaTriangleGeometryIndex (reduceDeck reduceDeck_centralTurn)
open NativeOctahedralRowsRepresentation (rho)
open NativeSectorEquivarianceL2 (inversePullback_inv_ae)

local notation "B" => SigmaLiftBase.markedComparison
local notation "U" => FirstEigenspace.Deck.pullback B
local notation "a" => Antipodal.antipodal

theorem first_eq_range (A : Cover) (T : Intertwiner) (hspan : SpansFirst A T) :
    BolzaSpectralInput.eigenspace markedGeometry A = LinearMap.range T.toLinearMap := by
  let L := T.toLinearMap
  let b := Pi.basisFun ℝ (Fin 3)
  have hb : L '' Set.range b = Set.range (fun i => L (b i)) := (Set.range_comp' L b).symm
  rw [← hspan]
  change Submodule.span ℝ (Set.range (fun i => L (b i))) = LinearMap.range L
  rw [← hb, ← Submodule.map_span, Module.Basis.span_eq, Submodule.map_top]

/-- The intertwiner factors through the octahedral quotient on its input,
so the central lift acts trivially on its entire range. -/
theorem first_hyperelliptic_even (A : Cover) (T : Intertwiner) (hspan : SpansFirst A T)
    {x : ColumnSpace} (hx : x ∈ BolzaSpectralInput.eigenspace markedGeometry A) :
    (fun p : Space => x (GlobalReciprocal.hyperelliptic p)) =ᵐ[Volume] x := by
  rw [first_eq_range A T hspan] at hx
  obtain ⟨v, rfl⟩ := hx
  have ht := DFunLike.congr_fun (T.isIntertwining' centralTurn⁻¹) v
  change T.toLinearMap (rho B (reduceDeck centralTurn⁻¹) v) =
    U centralTurn⁻¹ (T.toLinearMap v) at ht
  rw [map_inv, reduceDeck_centralTurn, inv_one, map_one, Module.End.one_apply] at ht
  have he := inversePullback_inv_ae Volume (curveDeckAction B)
    (NativeDeckLiftVolume.deck_measurePreserving B) centralTurn (T.toLinearMap v)
  change (U centralTurn⁻¹ (T.toLinearMap v) : Space → ℝ) =ᵐ[Volume]
    (fun p => T.toLinearMap v (curveDeckAction B centralTurn p)) at he
  rw [← ht] at he
  simpa only [centralTurn_acts_as_hyperelliptic] using he.symm

/-- The two compositions have the same sphere projection, hence are in one
hyperelliptic fiber. This applies also at the branch points. -/
theorem generator_commutes_mod_hyperelliptic (g : Generator) (p : Space) :
    g.homeomorph (a p) = a (g.homeomorph p) ∨
      g.homeomorph (a p) = GlobalReciprocal.hyperelliptic (a (g.homeomorph p)) := by
  have hs : SphereMarking.surface (g.homeomorph (a p)) =
      SphereMarking.surface (a (g.homeomorph p)) := by
    apply Subtype.ext
    rw [SphereGeneratorAction.actual_action g (a p), Antipodal.sphere_action (g.homeomorph p)]
    change SphereGeneratorAction.rotation g (SphereMarking.surface (a p) : SphereMarking.Ambient) =
      -(SphereMarking.surface (g.homeomorph p) : SphereMarking.Ambient)
    rw [Antipodal.sphere_action p, SphereGeneratorAction.actual_action g p]
    exact (SphereGeneratorAction.rotation g).toLinearEquiv.map_neg _
  have hmem : g.homeomorph (a p) ∈
      SphereMarking.surface ⁻¹' {SphereMarking.surface (a (g.homeomorph p))} := hs
  rw [SphereMarking.surface_fiber] at hmem
  simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hmem

/-- For hyperelliptic-even classes the deck ambiguity disappears in L². -/
theorem generator_pullback_commutes (A : Cover) (g : Generator) (d : deckQuotient)
    (hd : curveDeckAction B d = g.homeomorph) (x : ColumnSpace)
    (hx : (fun p : Space => x (GlobalReciprocal.hyperelliptic p)) =ᵐ[Volume] x) :
    HOddPullback.pullback markedGeometry A (U d⁻¹ x) =
      U d⁻¹ (HOddPullback.pullback markedGeometry A x) := by
  let F := HOddPullback.pullback markedGeometry A
  have hA := HOddPullback.preserving markedGeometry A
  have hdV := NativeDeckLiftVolume.deck_measurePreserving B d
  have hU (y : ColumnSpace) : (U d⁻¹ y : Space → ℝ) =ᵐ[Volume]
      fun p => y (curveDeckAction B d p) :=
    inversePullback_inv_ae Volume (curveDeckAction B)
      (NativeDeckLiftVolume.deck_measurePreserving B) d y
  apply Lp.ext
  filter_upwards [HOddPullback.pullback_ae markedGeometry A (U d⁻¹ x),
    hA.quasiMeasurePreserving.ae_eq_comp (hU x), hU (F x),
    hdV.quasiMeasurePreserving.ae_eq_comp (HOddPullback.pullback_ae markedGeometry A x),
    (hA.comp hdV).quasiMeasurePreserving.ae_eq_comp hx] with p h₁ h₂ h₃ h₄ h₅
  simp only [Function.comp_apply] at h₂ h₄ h₅
  rw [h₁, h₂, h₃, h₄]
  have hf := generator_commutes_mod_hyperelliptic g p
  rw [← hd] at hf
  rcases hf with hf | hf
  · exact congrArg (fun q : Space => x q) hf
  · rw [hf]
    exact h₅

end Bolza.KYBall.HOddDeck
