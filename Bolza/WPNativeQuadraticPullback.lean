/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.WPNativeComplexDeckMetric
public import Bolza.H0RegularSectionCoefficients
public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
public import Mathlib.Analysis.Complex.CauchyIntegral
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
namespace Bolza.WPNativeQuadraticPullback
open Complex Set Topology Filter Bundle
open scoped Manifold ContDiff UpperHalfPlane
open GluedCurve CurveAtlas LocalConformalFrame
open H0ComplexRegularBundle H0RegularSectionCoefficients
open WPNativeCoverDifferential WPNativeCoverCoordinates WPNativeCoverOrientation
open WPNativeComplexCover WPNativeComplexDeckAction
local notation "CC" => 𝓘(ℂ,ℂ)
local notation "Ir" => 𝓘(ℝ,ℂ)
local notation "P" => 𝓘(ℝ,ThinPartFermi.Plane)

theorem scalar_agree (qi qj di dj m : ℂ) (hq : qi=qj*m^2) (hd : dj=m*di) :
    qi*di^2=qj*dj^2 := by rw [hq,hd];ring

theorem holomorphic_pull (q f : ℂ→ℂ) (U V : Set ℂ) (hU : IsOpen U)
    (hq : DifferentiableOn ℂ q V) (hf : DifferentiableOn ℂ f U) (hm : MapsTo f U V) :
    DifferentiableOn ℂ (fun w=>q (f w)*(deriv f w)^2) U :=
  (hq.comp hf hm).mul ((hf.deriv hU).pow 2)

theorem upper_source_mem (z : ℍ) : (z:ℂ)∈UpperHalfPlane.ofComplex.source :=
  UpperHalfPlane.ofComplex.map_target (mem_univ z)

theorem chart_inverse_on_source (zc : ℍ) {w : ℂ} (hw : w∈UpperHalfPlane.ofComplex.source) :
    (chartAt ℂ zc).symm w=UpperHalfPlane.ofComplex w := by
  have h : (chartAt ℂ zc) (UpperHalfPlane.ofComplex w)=w :=
    UpperHalfPlane.ofComplex.left_inv hw
  calc
    (chartAt ℂ zc).symm w=(chartAt ℂ zc).symm ((chartAt ℂ zc) (UpperHalfPlane.ofComplex w)) := congrArg _ h.symm
    _ = UpperHalfPlane.ofComplex w :=
      (chartAt ℂ zc).left_inv (mem_chart_source ℂ (UpperHalfPlane.ofComplex w))

/-- The actual map in the actual upper-half-plane coordinate extension.
Analytic regularity is asserted only at genuine upper-half-plane points. -/
def upperExpression (g : ℍ→ℍ) : ℂ→ℂ := fun w=>(g (UpperHalfPlane.ofComplex w) : ℂ)

theorem upperExpression_apply (g : ℍ→ℍ) (z : ℍ) : upperExpression g (z:ℂ)=(g z:ℂ) := by
  simp only [upperExpression,UpperHalfPlane.ofComplex_apply]

theorem upper_expression_analytic (g : ℍ→ℍ) (hg : ContMDiff CC CC ω g) (z : ℍ) :
    ContDiffAt ℂ ω (upperExpression g) (z:ℂ) := by
  have h : ContMDiffAt CC CC ω (fun u : ℍ=>(g u:ℂ)) z :=
    (UpperHalfPlane.contMDiff_coe (g z)).comp z (hg z)
  exact UpperHalfPlane.contMDiffAt_iff.mp h

section Coefficients
variable (pr0 : ℍ→Space)

def localValue (s : RegularTensorSection) (i : Bool) (k : Kind) (z : ℍ)
    (hp : pr0 z∈(chart i k).source) : ℂ :=
  coefficientAt s i k (pr0 z)*(coordinateDifferential pr0 i k z hp 1)^2

theorem localValue_agree (s : RegularTensorSection) (i j : Bool) (k l : Kind) (z : ℍ)
    (hp : pr0 z∈(chart i k).source) (hq : pr0 z∈(chart j l).source) :
    localValue pr0 s i k z hp=localValue pr0 s j l z hq := by
  unfold localValue
  exact scalar_agree _ _ _ _ (FrameChange.multiplier i j k l (pr0 z))
    (coefficientAt_overlap s i j k l (pr0 z) hp hq)
    (coordinate_change pr0 i j k l z hp hq 1)

/-- Actual quadratic coefficient pulled back through the native cover. -/
def pullback (s : RegularTensorSection) (z : ℍ) : ℂ :=
  localValue pr0 s (chosenSide (pr0 z)) (chosenKind (pr0 z)) z (chosen_source (pr0 z))

theorem pullback_in_chart (s : RegularTensorSection) (i : Bool) (k : Kind) (z : ℍ)
    (hp : pr0 z∈(chart i k).source) :
    pullback pr0 s z=localValue pr0 s i k z hp :=
  localValue_agree pr0 s (chosenSide (pr0 z)) i (chosenKind (pr0 z)) k z (chosen_source (pr0 z)) hp

/-- The SAME native cover in a fixed genuine curve chart. -/
def coverExpression (i : Bool) (k : Kind) : ℂ→ℂ :=
  fun w=>chart i k (pr0 (UpperHalfPlane.ofComplex w))

def coverDomain (i : Bool) (k : Kind) : Set ℂ :=
  UpperHalfPlane.ofComplex.source ∩ UpperHalfPlane.ofComplex ⁻¹' (pr0 ⁻¹' (chart i k).source)

theorem coverExpression_apply (i : Bool) (k : Kind) (z : ℍ) :
    coverExpression pr0 i k (z:ℂ)=chart i k (pr0 z) := by
  simp only [coverExpression,UpperHalfPlane.ofComplex_apply]

theorem coverDomain_mem (i : Bool) (k : Kind) (z : ℍ)
    (hp : pr0 z∈(chart i k).source) : (z:ℂ)∈coverDomain pr0 i k :=
  ⟨upper_source_mem z,by simpa only [Set.mem_preimage,UpperHalfPlane.ofComplex_apply] using hp⟩

theorem coverExpression_mapsTo (i : Bool) (k : Kind) :
    MapsTo (coverExpression pr0 i k) (coverDomain pr0 i k) (parameters k) := by
  intro w hw
  have h := (chart i k).map_source hw.2
  simpa only [coverExpression,chart_target] using h

/-- Literal regular coefficient and complex derivative SQUARE on genuine domains. -/
def expressionValue (s : RegularTensorSection) (i : Bool) (k : Kind) : ℂ→ℂ :=
  fun w=>parameterCoefficient s i k (coverExpression pr0 i k w)*
    (deriv (coverExpression pr0 i k) w)^2

variable (sm0 : letI := LocalMaximalityCurveModelVolume.baseMetric
    letI := ThinPartRealModel.chartedSpace Space
    IsLocalDiffeomorph Ir P ω pr0)

include sm0 in
theorem coverDomain_open (i : Bool) (k : Kind) : IsOpen (coverDomain pr0 i k) :=
  UpperHalfPlane.ofComplex.isOpen_inter_preimage
    ((chart i k).open_source.preimage (cover_analytic pr0 sm0).continuous)

theorem coverExpression_germ (i : Bool) (k : Kind) (z : ℍ) :
    coverExpression pr0 i k=ᶠ[nhds (z:ℂ)] coordinateMap pr0 i k z := by
  filter_upwards [UpperHalfPlane.ofComplex.open_source.mem_nhds (upper_source_mem z)] with w hw
  change chart i k (pr0 (UpperHalfPlane.ofComplex w))=
    chart i k (pr0 ((chartAt ℂ z).symm w))
  rw [chart_inverse_on_source z hw]

variable (C : MeasurableFrame.Cover) (rho : ∀ i k,FrameRegularity.Patch i k→ℝ)
  (hr : FrameChange.Compatible rho) (hpos : ∀ i k p,0<rho i k p)
  (g0 : RiemannianBundle (fun p : Space=>TangentSpace Ir p))
  (hbase : ∀ p v w,g0.g.inner p v w=FrameChange.assembledMetric C rho p v w)
  (hg0 : ∀ (z : ℍ) (v w : TangentSpace Ir z),g0.g.inner (pr0 z)
    (mfderiv Ir Ir pr0 z v) (mfderiv Ir Ir pr0 z w)=
    ThinPartFermi.upperMetric z (ThinPartFermiCovering.realTangent z v)
      (ThinPartFermiCovering.realTangent z w))
  (zbase : ℍ) (hpositive : globalSign pr0 zbase=1)

include sm0 hr hpos hbase hg0 hpositive in
theorem coverExpression_hasDerivAt (i : Bool) (k : Kind) (z : ℍ)
    (hp : pr0 z∈(chart i k).source) :
    HasDerivAt (coverExpression pr0 i k) (coordinateDifferential pr0 i k z hp 1) (z:ℂ) := by
  have h := actual_positive_hasFDerivAt pr0 sm0 C rho hr hpos g0 hbase hg0 zbase hpositive i k z z hp
  have hh := (h.congr_of_eventuallyEq (coverExpression_germ pr0 i k z)).hasDerivAt
  simpa [complexDerivative] using hh

include sm0 hr hpos hbase hg0 hpositive in
theorem coverExpression_deriv (i : Bool) (k : Kind) (z : ℍ)
    (hp : pr0 z∈(chart i k).source) :
    deriv (coverExpression pr0 i k) (z:ℂ)=coordinateDifferential pr0 i k z hp 1 :=
  (coverExpression_hasDerivAt pr0 sm0 C rho hr hpos g0 hbase hg0 zbase hpositive i k z hp).deriv

include sm0 hr hpos hbase hg0 hpositive in
theorem coverExpression_holomorphic (i : Bool) (k : Kind) :
    DifferentiableOn ℂ (coverExpression pr0 i k) (coverDomain pr0 i k) := by
  intro w hw
  let z := UpperHalfPlane.ofComplex w
  have hp : pr0 z∈(chart i k).source := hw.2
  have hd := (coverExpression_hasDerivAt pr0 sm0 C rho hr hpos g0 hbase hg0 zbase hpositive i k z hp).differentiableAt
  have hz : (z:ℂ)=w := UpperHalfPlane.ofComplex.left_inv hw.1
  rw [hz] at hd
  exact hd.differentiableWithinAt

include sm0 hr hpos hbase hg0 hpositive in
theorem expressionValue_holomorphic (s : RegularTensorSection) (i : Bool) (k : Kind) :
    DifferentiableOn ℂ (expressionValue pr0 s i k) (coverDomain pr0 i k) :=
  holomorphic_pull (parameterCoefficient s i k) (coverExpression pr0 i k)
    (coverDomain pr0 i k) (parameters k) (coverDomain_open pr0 sm0 i k)
    (parameterCoefficient_holomorphic s i k)
    (coverExpression_holomorphic pr0 sm0 C rho hr hpos g0 hbase hg0 zbase hpositive i k)
    (coverExpression_mapsTo pr0 i k)

include sm0 hr hpos hbase hg0 hpositive in
theorem expressionValue_eq (s : RegularTensorSection) (i : Bool) (k : Kind) (z : ℍ)
    (hp : pr0 z∈(chart i k).source) : expressionValue pr0 s i k (z:ℂ)=pullback pr0 s z := by
  unfold expressionValue
  rw [coverExpression_apply,coverExpression_deriv pr0 sm0 C rho hr hpos g0 hbase hg0 zbase hpositive i k z hp]
  unfold parameterCoefficient
  rw [(chart i k).left_inv hp]
  exact (pullback_in_chart pr0 s i k z hp).symm

include sm0 hr hpos hbase hg0 hpositive in
theorem pullback_analytic (s : RegularTensorSection) : ContMDiff CC CC ω (pullback pr0 s) := by
  intro z
  obtain ⟨i,k,hp⟩ := CurveAtlas.cover (pr0 z)
  have h := expressionValue_holomorphic pr0 sm0 C rho hr hpos g0 hbase hg0 zbase hpositive s i k
  have ha := (h.analyticOnNhd (coverDomain_open pr0 sm0 i k)) (z:ℂ) (coverDomain_mem pr0 i k z hp)
  have heq : pullback pr0 s=ᶠ[nhds z] (fun u : ℍ=>expressionValue pr0 s i k (u:ℂ)) := by
    filter_upwards [((chart i k).open_source.preimage (cover_analytic pr0 sm0).continuous).mem_nhds hp] with u hu
    exact (expressionValue_eq pr0 sm0 C rho hr hpos g0 hbase hg0 zbase hpositive s i k u hu).symm
  exact (ha.contDiffAt.contMDiffAt.comp z (UpperHalfPlane.contMDiff_coe z)).congr_of_eventuallyEq heq
end Coefficients

/-- Actual deck derivative in the actual coordinate extension; no Mobius formula. -/
def deckDerivative (g : ℍ≃ᵢℍ) (z : ℍ) : ℂ := deriv (upperExpression g) (z:ℂ)

section Deck
variable (pr0 : ℍ→Space)
  (sm0 : letI := LocalMaximalityCurveModelVolume.baseMetric
    letI := ThinPartRealModel.chartedSpace Space
    IsLocalDiffeomorph Ir P ω pr0)
  (Γ0 : Subgroup (ℍ ≃ᵢ ℍ)) (e0 : ThinPartEmbeddedCollar.Ambient Γ0 ≃ₜ Space)
  (ep0 : ∀ z,e0 (ThinPartEmbeddedCollar.ambientProjection Γ0 z)=pr0 z)

include ep0 in
theorem coverExpression_deck (g : Γ0) (i : Bool) (k : Kind) :
    coverExpression pr0 i k ∘ upperExpression (g : ℍ≃ᵢℍ)=coverExpression pr0 i k := by
  funext w
  simp only [Function.comp_apply,coverExpression,upperExpression,UpperHalfPlane.ofComplex_apply]
  rw [actual_deck_invariant Γ0 pr0 e0 ep0 g]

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
theorem actual_deck_hasDerivAt (g : Γ0) (z : ℍ) :
    HasDerivAt (upperExpression (g : ℍ≃ᵢℍ)) (deckDerivative (g : ℍ≃ᵢℍ) z) (z:ℂ) :=
  ((upper_expression_analytic (g : ℍ≃ᵢℍ)
    (actual_deck_analytic pr0 sm0 Γ0 e0 ep0 C rho hr hpos g0 hbase hg0 zbase hpositive g) z).differentiableAt (by simp)).hasDerivAt

include sm0 ep0 hr hpos hbase hg0 hpositive in
theorem actual_derivative_chain (g : Γ0) (i : Bool) (k : Kind) (z : ℍ)
    (hp : pr0 z∈(chart i k).source) (hpg : pr0 ((g : ℍ≃ᵢℍ) z)∈(chart i k).source) :
    coordinateDifferential pr0 i k ((g : ℍ≃ᵢℍ) z) hpg 1*deckDerivative (g : ℍ≃ᵢℍ) z=
      coordinateDifferential pr0 i k z hp 1 := by
  have ho := coverExpression_hasDerivAt pr0 sm0 C rho hr hpos g0 hbase hg0 zbase hpositive i k ((g : ℍ≃ᵢℍ) z) hpg
  rw [← upperExpression_apply (g : ℍ≃ᵢℍ) z] at ho
  have hc := ho.comp (z:ℂ) (actual_deck_hasDerivAt pr0 sm0 Γ0 e0 ep0 C rho hr hpos g0 hbase hg0 zbase hpositive g z)
  change HasDerivAt (coverExpression pr0 i k ∘ upperExpression (g : ℍ≃ᵢℍ)) _ _ at hc
  rw [coverExpression_deck pr0 Γ0 e0 ep0 g i k] at hc
  exact hc.unique (coverExpression_hasDerivAt pr0 sm0 C rho hr hpos g0 hbase hg0 zbase hpositive i k z hp)

include sm0 ep0 hr hpos hbase hg0 hpositive in
theorem actual_deck_derivative_ne_zero (g : Γ0) (z : ℍ) : deckDerivative (g : ℍ≃ᵢℍ) z≠0 := by
  obtain ⟨i,k,hp⟩ := CurveAtlas.cover (pr0 z)
  have hpg : pr0 ((g : ℍ≃ᵢℍ) z)∈(chart i k).source :=
    (actual_deck_invariant Γ0 pr0 e0 ep0 g z).symm ▸ hp
  intro hz
  have h := actual_derivative_chain pr0 sm0 Γ0 e0 ep0 C rho hr hpos g0 hbase hg0 zbase hpositive g i k z hp hpg
  rw [hz,mul_zero] at h
  exact (actual_first_nonzero pr0 C rho hr hpos g0 hbase hg0 hp) h.symm

include sm0 ep0 hr hpos hbase hg0 hpositive in
theorem pullback_covariant (s : RegularTensorSection) (g : Γ0) (z : ℍ) :
    pullback pr0 s ((g : ℍ≃ᵢℍ) z)*(deckDerivative (g : ℍ≃ᵢℍ) z)^2=pullback pr0 s z := by
  obtain ⟨i,k,hp⟩ := CurveAtlas.cover (pr0 z)
  have hpg : pr0 ((g : ℍ≃ᵢℍ) z)∈(chart i k).source :=
    (actual_deck_invariant Γ0 pr0 e0 ep0 g z).symm ▸ hp
  have hq : coefficientAt s i k (pr0 ((g : ℍ≃ᵢℍ) z))=coefficientAt s i k (pr0 z) :=
    congrArg (coefficientAt s i k) (actual_deck_invariant Γ0 pr0 e0 ep0 g z)
  calc
    _=(coefficientAt s i k (pr0 ((g : ℍ≃ᵢℍ) z))*
        (coordinateDifferential pr0 i k ((g : ℍ≃ᵢℍ) z) hpg 1)^2)*
          (deckDerivative (g : ℍ≃ᵢℍ) z)^2 := by rw [pullback_in_chart pr0 s i k _ hpg];rfl
    _=coefficientAt s i k (pr0 z)*
        (coordinateDifferential pr0 i k ((g : ℍ≃ᵢℍ) z) hpg 1*deckDerivative (g : ℍ≃ᵢℍ) z)^2 := by rw [hq];ring
    _=coefficientAt s i k (pr0 z)*(coordinateDifferential pr0 i k z hp 1)^2 := by
      rw [actual_derivative_chain pr0 sm0 Γ0 e0 ep0 C rho hr hpos g0 hbase hg0 zbase hpositive g i k z hp hpg]
    _=pullback pr0 s z := (pullback_in_chart pr0 s i k z hp).symm
end Deck
end Bolza.WPNativeQuadraticPullback

run_cmd do
  for n in [
      ``Bolza.WPNativeQuadraticPullback.scalar_agree,
      ``Bolza.WPNativeQuadraticPullback.holomorphic_pull,
      ``Bolza.WPNativeQuadraticPullback.upper_source_mem,
      ``Bolza.WPNativeQuadraticPullback.chart_inverse_on_source,
      ``Bolza.WPNativeQuadraticPullback.upperExpression,
      ``Bolza.WPNativeQuadraticPullback.upperExpression_apply,
      ``Bolza.WPNativeQuadraticPullback.upper_expression_analytic,
      ``Bolza.WPNativeQuadraticPullback.localValue,
      ``Bolza.WPNativeQuadraticPullback.localValue_agree,
      ``Bolza.WPNativeQuadraticPullback.pullback,
      ``Bolza.WPNativeQuadraticPullback.pullback_in_chart,
      ``Bolza.WPNativeQuadraticPullback.coverExpression,
      ``Bolza.WPNativeQuadraticPullback.coverDomain,
      ``Bolza.WPNativeQuadraticPullback.coverExpression_apply,
      ``Bolza.WPNativeQuadraticPullback.coverDomain_mem,
      ``Bolza.WPNativeQuadraticPullback.coverExpression_mapsTo,
      ``Bolza.WPNativeQuadraticPullback.expressionValue,
      ``Bolza.WPNativeQuadraticPullback.coverDomain_open,
      ``Bolza.WPNativeQuadraticPullback.coverExpression_germ,
      ``Bolza.WPNativeQuadraticPullback.coverExpression_hasDerivAt,
      ``Bolza.WPNativeQuadraticPullback.coverExpression_deriv,
      ``Bolza.WPNativeQuadraticPullback.coverExpression_holomorphic,
      ``Bolza.WPNativeQuadraticPullback.expressionValue_holomorphic,
      ``Bolza.WPNativeQuadraticPullback.expressionValue_eq,
      ``Bolza.WPNativeQuadraticPullback.pullback_analytic,
      ``Bolza.WPNativeQuadraticPullback.deckDerivative,
      ``Bolza.WPNativeQuadraticPullback.coverExpression_deck,
      ``Bolza.WPNativeQuadraticPullback.actual_deck_hasDerivAt,
      ``Bolza.WPNativeQuadraticPullback.actual_derivative_chain,
      ``Bolza.WPNativeQuadraticPullback.actual_deck_derivative_ne_zero,
      ``Bolza.WPNativeQuadraticPullback.pullback_covariant] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

#print Bolza.WPNativeQuadraticPullback.scalar_agree
#print axioms Bolza.WPNativeQuadraticPullback.scalar_agree
#print Bolza.WPNativeQuadraticPullback.holomorphic_pull
#print axioms Bolza.WPNativeQuadraticPullback.holomorphic_pull
#print Bolza.WPNativeQuadraticPullback.upper_source_mem
#print axioms Bolza.WPNativeQuadraticPullback.upper_source_mem
#print Bolza.WPNativeQuadraticPullback.chart_inverse_on_source
#print axioms Bolza.WPNativeQuadraticPullback.chart_inverse_on_source
#print Bolza.WPNativeQuadraticPullback.upperExpression
#print axioms Bolza.WPNativeQuadraticPullback.upperExpression
#print Bolza.WPNativeQuadraticPullback.upperExpression_apply
#print axioms Bolza.WPNativeQuadraticPullback.upperExpression_apply
#print Bolza.WPNativeQuadraticPullback.upper_expression_analytic
#print axioms Bolza.WPNativeQuadraticPullback.upper_expression_analytic
#print Bolza.WPNativeQuadraticPullback.localValue
#print axioms Bolza.WPNativeQuadraticPullback.localValue
#print Bolza.WPNativeQuadraticPullback.localValue_agree
#print axioms Bolza.WPNativeQuadraticPullback.localValue_agree
#print Bolza.WPNativeQuadraticPullback.pullback
#print axioms Bolza.WPNativeQuadraticPullback.pullback
#print Bolza.WPNativeQuadraticPullback.pullback_in_chart
#print axioms Bolza.WPNativeQuadraticPullback.pullback_in_chart
#print Bolza.WPNativeQuadraticPullback.coverExpression
#print axioms Bolza.WPNativeQuadraticPullback.coverExpression
#print Bolza.WPNativeQuadraticPullback.coverDomain
#print axioms Bolza.WPNativeQuadraticPullback.coverDomain
#print Bolza.WPNativeQuadraticPullback.coverExpression_apply
#print axioms Bolza.WPNativeQuadraticPullback.coverExpression_apply
#print Bolza.WPNativeQuadraticPullback.coverDomain_mem
#print axioms Bolza.WPNativeQuadraticPullback.coverDomain_mem
#print Bolza.WPNativeQuadraticPullback.coverExpression_mapsTo
#print axioms Bolza.WPNativeQuadraticPullback.coverExpression_mapsTo
#print Bolza.WPNativeQuadraticPullback.expressionValue
#print axioms Bolza.WPNativeQuadraticPullback.expressionValue
#print Bolza.WPNativeQuadraticPullback.coverDomain_open
#print axioms Bolza.WPNativeQuadraticPullback.coverDomain_open
#print Bolza.WPNativeQuadraticPullback.coverExpression_germ
#print axioms Bolza.WPNativeQuadraticPullback.coverExpression_germ
#print Bolza.WPNativeQuadraticPullback.coverExpression_hasDerivAt
#print axioms Bolza.WPNativeQuadraticPullback.coverExpression_hasDerivAt
#print Bolza.WPNativeQuadraticPullback.coverExpression_deriv
#print axioms Bolza.WPNativeQuadraticPullback.coverExpression_deriv
#print Bolza.WPNativeQuadraticPullback.coverExpression_holomorphic
#print axioms Bolza.WPNativeQuadraticPullback.coverExpression_holomorphic
#print Bolza.WPNativeQuadraticPullback.expressionValue_holomorphic
#print axioms Bolza.WPNativeQuadraticPullback.expressionValue_holomorphic
#print Bolza.WPNativeQuadraticPullback.expressionValue_eq
#print axioms Bolza.WPNativeQuadraticPullback.expressionValue_eq
#print Bolza.WPNativeQuadraticPullback.pullback_analytic
#print axioms Bolza.WPNativeQuadraticPullback.pullback_analytic
#print Bolza.WPNativeQuadraticPullback.deckDerivative
#print axioms Bolza.WPNativeQuadraticPullback.deckDerivative
#print Bolza.WPNativeQuadraticPullback.coverExpression_deck
#print axioms Bolza.WPNativeQuadraticPullback.coverExpression_deck
#print Bolza.WPNativeQuadraticPullback.actual_deck_hasDerivAt
#print axioms Bolza.WPNativeQuadraticPullback.actual_deck_hasDerivAt
#print Bolza.WPNativeQuadraticPullback.actual_derivative_chain
#print axioms Bolza.WPNativeQuadraticPullback.actual_derivative_chain
#print Bolza.WPNativeQuadraticPullback.actual_deck_derivative_ne_zero
#print axioms Bolza.WPNativeQuadraticPullback.actual_deck_derivative_ne_zero
#print Bolza.WPNativeQuadraticPullback.pullback_covariant
#print axioms Bolza.WPNativeQuadraticPullback.pullback_covariant
