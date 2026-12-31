/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.WPNativeComplexCover
public import Mathlib.Geometry.Manifold.Diffeomorph
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace Bolza.WPNativeComplexDeckAction
open Complex Set Topology Filter Bundle
open scoped Manifold ContDiff ComplexConjugate UpperHalfPlane
open GluedCurve CurveAtlas LocalConformalFrame
open WPNativeCoverOrientation WPNativeCoverLocalInverse WPNativeComplexCover
local notation "Ir" => 𝓘(ℝ,ℂ)
local notation "P" => 𝓘(ℝ,ThinPartFermi.Plane)
local notation "CC" => 𝓘(ℂ,ℂ)
section Topological
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
theorem deck_germ (f : X→Y) (g : X→X) (v : OpenPartialHomeomorph Y X)
    (hl : ∀ u,u∈v.target→v (f u)=u) (hdeck : ∀ u,f (g u)=f u)
    (x : X) (hx : g x∈v.target) (hg : ContinuousAt g x) :
    g=ᶠ[nhds x] (v : Y→X) ∘ f := by
  filter_upwards [hg.preimage_mem_nhds (v.open_target.mem_nhds hx)] with u hu
  change g u=v (f u)
  rw [←hdeck u]
  exact (hl (g u) hu).symm

end Topological
section Native
variable (pr0 : ℍ→Space)
  (sm0 : letI := LocalMaximalityCurveModelVolume.baseMetric
    letI := ThinPartRealModel.chartedSpace Space
    IsLocalDiffeomorph Ir P ω pr0)
  (Γ0 : Subgroup (ℍ ≃ᵢ ℍ))
  (e0 : ThinPartEmbeddedCollar.Ambient Γ0 ≃ₜ Space)
  (ep0 : ∀ z,e0 (ThinPartEmbeddedCollar.ambientProjection Γ0 z)=pr0 z)

include ep0 in
theorem actual_deck_germ (g : Γ0) (z : ℍ) :
    (g : ℍ≃ᵢℍ)=ᶠ[nhds z]
      (inverseHomeomorph pr0 sm0 ((g : ℍ≃ᵢℍ) z) : Space→ℍ) ∘ pr0 :=
  deck_germ pr0 (g : ℍ≃ᵢℍ) (inverseHomeomorph pr0 sm0 ((g : ℍ≃ᵢℍ) z))
    (inverse_left pr0 sm0 ((g : ℍ≃ᵢℍ) z))
    (actual_deck_invariant Γ0 pr0 e0 ep0 g) z
    (inverse_target_mem pr0 sm0 ((g : ℍ≃ᵢℍ) z))
    (g : ℍ≃ᵢℍ).continuous.continuousAt

variable (C : MeasurableFrame.Cover) (rho : ∀ i k,FrameRegularity.Patch i k→ℝ)
  (hr : FrameChange.Compatible rho) (hpos : ∀ i k p,0<rho i k p)
  (g0 : RiemannianBundle (fun p : Space=>TangentSpace Ir p))
  (hbase : ∀ p v w,g0.g.inner p v w=FrameChange.assembledMetric C rho p v w)
  (hg0 : ∀ (z : ℍ) (v w : TangentSpace Ir z),g0.g.inner (pr0 z)
    (mfderiv Ir Ir pr0 z v) (mfderiv Ir Ir pr0 z w)=
    ThinPartFermi.upperMetric z (ThinPartFermiCovering.realTangent z v)
      (ThinPartFermiCovering.realTangent z w))
  (zbase : ℍ) (hpositive : globalSign pr0 zbase=1)

include sm0 ep0 hr hpos hbase hg0 hpositive in
theorem actual_deck_analyticAt (g : Γ0) (z : ℍ) :
    ContMDiffAt CC CC ω (g : ℍ≃ᵢℍ) z := by
  have hp : pr0 z∈(inverseHomeomorph pr0 sm0 ((g : ℍ≃ᵢℍ) z)).source := by
    rw [←actual_deck_invariant Γ0 pr0 e0 ep0 g z]
    exact inverse_source_mem pr0 sm0 ((g : ℍ≃ᵢℍ) z)
  have hi := actual_inverse_complex_analytic pr0 sm0 C rho hr hpos g0 hbase hg0
    zbase hpositive ((g : ℍ≃ᵢℍ) z) (pr0 z) hp
  have hf := actual_complex_analytic pr0 sm0 C rho hr hpos g0 hbase hg0 zbase hpositive
  exact (hi.comp z (hf z)).congr_of_eventuallyEq (actual_deck_germ pr0 sm0 Γ0 e0 ep0 g z)

include sm0 ep0 hr hpos hbase hg0 hpositive in
theorem actual_deck_analytic (g : Γ0) : ContMDiff CC CC ω (g : ℍ≃ᵢℍ) :=
  fun z=>actual_deck_analyticAt pr0 sm0 Γ0 e0 ep0 C rho hr hpos g0 hbase hg0 zbase hpositive g z

include sm0 ep0 hr hpos hbase hg0 hpositive in
theorem actual_inverse_deck_analytic (g : Γ0) : ContMDiff CC CC ω ((g : ℍ≃ᵢℍ).symm) :=
  actual_deck_analytic pr0 sm0 Γ0 e0 ep0 C rho hr hpos g0 hbase hg0 zbase hpositive g⁻¹

/-- SAME actual group isometry, with its actual inverse; no new point map. -/
def deckDiffeomorph (g : Γ0) : Diffeomorph CC CC ℍ ℍ ω where
  toEquiv := (g : ℍ≃ᵢℍ).toEquiv
  contMDiff_toFun :=
    actual_deck_analytic pr0 sm0 Γ0 e0 ep0 C rho hr hpos g0 hbase hg0 zbase hpositive g
  contMDiff_invFun :=
    actual_inverse_deck_analytic pr0 sm0 Γ0 e0 ep0 C rho hr hpos g0 hbase hg0 zbase hpositive g

theorem deckDiffeomorph_apply (g : Γ0) (z : ℍ) :
    deckDiffeomorph pr0 sm0 Γ0 e0 ep0 C rho hr hpos g0 hbase hg0 zbase hpositive g z=
      (g : ℍ≃ᵢℍ) z := rfl

theorem deckDiffeomorph_inverse_apply (g : Γ0) (z : ℍ) :
    (deckDiffeomorph pr0 sm0 Γ0 e0 ep0 C rho hr hpos g0 hbase hg0 zbase hpositive g).symm z=
      (g : ℍ≃ᵢℍ).symm z := rfl

theorem deckDiffeomorph_toEquiv (g : Γ0) :
    (deckDiffeomorph pr0 sm0 Γ0 e0 ep0 C rho hr hpos g0 hbase hg0 zbase hpositive g).toEquiv=
      (g : ℍ≃ᵢℍ).toEquiv := rfl

theorem deckDiffeomorph_one :
    deckDiffeomorph pr0 sm0 Γ0 e0 ep0 C rho hr hpos g0 hbase hg0 zbase hpositive 1=
      Diffeomorph.refl CC ℍ ω := by
  apply Diffeomorph.ext
  intro z
  rfl

theorem deckDiffeomorph_mul (g h : Γ0) :
    deckDiffeomorph pr0 sm0 Γ0 e0 ep0 C rho hr hpos g0 hbase hg0 zbase hpositive (g*h)=
      (deckDiffeomorph pr0 sm0 Γ0 e0 ep0 C rho hr hpos g0 hbase hg0 zbase hpositive h).trans
      (deckDiffeomorph pr0 sm0 Γ0 e0 ep0 C rho hr hpos g0 hbase hg0 zbase hpositive g) := by
  apply Diffeomorph.ext
  intro z
  rfl

theorem deckDiffeomorph_inv (g : Γ0) :
    deckDiffeomorph pr0 sm0 Γ0 e0 ep0 C rho hr hpos g0 hbase hg0 zbase hpositive g⁻¹=
      (deckDiffeomorph pr0 sm0 Γ0 e0 ep0 C rho hr hpos g0 hbase hg0 zbase hpositive g).symm := by
  apply Diffeomorph.ext
  intro z
  rfl

include ep0 in
theorem deckDiffeomorph_invariant (g : Γ0) (z : ℍ) :
    pr0 (deckDiffeomorph pr0 sm0 Γ0 e0 ep0 C rho hr hpos g0 hbase hg0 zbase hpositive g z)=pr0 z :=
  actual_deck_invariant Γ0 pr0 e0 ep0 g z
end Native
end Bolza.WPNativeComplexDeckAction

run_cmd do
  for n in [
      ``Bolza.WPNativeComplexDeckAction.deck_germ,
      ``Bolza.WPNativeComplexDeckAction.actual_deck_germ,
      ``Bolza.WPNativeComplexDeckAction.actual_deck_analyticAt,
      ``Bolza.WPNativeComplexDeckAction.actual_deck_analytic,
      ``Bolza.WPNativeComplexDeckAction.actual_inverse_deck_analytic,
      ``Bolza.WPNativeComplexDeckAction.deckDiffeomorph,
      ``Bolza.WPNativeComplexDeckAction.deckDiffeomorph_apply,
      ``Bolza.WPNativeComplexDeckAction.deckDiffeomorph_inverse_apply,
      ``Bolza.WPNativeComplexDeckAction.deckDiffeomorph_toEquiv,
      ``Bolza.WPNativeComplexDeckAction.deckDiffeomorph_one,
      ``Bolza.WPNativeComplexDeckAction.deckDiffeomorph_mul,
      ``Bolza.WPNativeComplexDeckAction.deckDiffeomorph_inv,
      ``Bolza.WPNativeComplexDeckAction.deckDiffeomorph_invariant] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

#print Bolza.WPNativeComplexDeckAction.deck_germ
#print axioms Bolza.WPNativeComplexDeckAction.deck_germ
#print Bolza.WPNativeComplexDeckAction.actual_deck_germ
#print axioms Bolza.WPNativeComplexDeckAction.actual_deck_germ
#print Bolza.WPNativeComplexDeckAction.actual_deck_analyticAt
#print axioms Bolza.WPNativeComplexDeckAction.actual_deck_analyticAt
#print Bolza.WPNativeComplexDeckAction.actual_deck_analytic
#print axioms Bolza.WPNativeComplexDeckAction.actual_deck_analytic
#print Bolza.WPNativeComplexDeckAction.actual_inverse_deck_analytic
#print axioms Bolza.WPNativeComplexDeckAction.actual_inverse_deck_analytic
#print Bolza.WPNativeComplexDeckAction.deckDiffeomorph
#print axioms Bolza.WPNativeComplexDeckAction.deckDiffeomorph
#print Bolza.WPNativeComplexDeckAction.deckDiffeomorph_apply
#print axioms Bolza.WPNativeComplexDeckAction.deckDiffeomorph_apply
#print Bolza.WPNativeComplexDeckAction.deckDiffeomorph_inverse_apply
#print axioms Bolza.WPNativeComplexDeckAction.deckDiffeomorph_inverse_apply
#print Bolza.WPNativeComplexDeckAction.deckDiffeomorph_toEquiv
#print axioms Bolza.WPNativeComplexDeckAction.deckDiffeomorph_toEquiv
#print Bolza.WPNativeComplexDeckAction.deckDiffeomorph_one
#print axioms Bolza.WPNativeComplexDeckAction.deckDiffeomorph_one
#print Bolza.WPNativeComplexDeckAction.deckDiffeomorph_mul
#print axioms Bolza.WPNativeComplexDeckAction.deckDiffeomorph_mul
#print Bolza.WPNativeComplexDeckAction.deckDiffeomorph_inv
#print axioms Bolza.WPNativeComplexDeckAction.deckDiffeomorph_inv
#print Bolza.WPNativeComplexDeckAction.deckDiffeomorph_invariant
#print axioms Bolza.WPNativeComplexDeckAction.deckDiffeomorph_invariant
