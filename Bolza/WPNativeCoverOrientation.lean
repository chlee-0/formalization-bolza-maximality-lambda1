/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.WPNativeCoverCoordinates
public import Mathlib.Topology.Connected.TotallyDisconnected
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace Bolza.WPNativeCoverOrientation
open Complex Metric Set Topology Filter Bundle
open scoped Manifold ContDiff ComplexConjugate UpperHalfPlane
open GluedCurve CurveAtlas LocalConformalFrame
open WPNativeCoverDifferential WPNativeCoverCoordinates
local notation "Ir" => 𝓘(ℝ,ℂ)
local notation "P" => 𝓘(ℝ,ThinPartFermi.Plane)

def pairSign (a b : ℂ) : ℝ := (conj a*b).im / normSq a

def sigma (T : ℂ→L[ℝ]ℂ) : ℝ := pairSign (T 1) (T I)

def complexDerivative (T : ℂ→L[ℝ]ℂ) : ℂ→L[ℂ]ℂ :=
  ContinuousLinearMap.toSpanSingleton ℂ (T 1)

theorem cross_scale (d a b : ℂ) :
    (conj (d*a)*(d*b)).im=normSq d*(conj a*b).im := by
  simp [Complex.mul_im,Complex.mul_re,Complex.normSq_apply]
  ring

theorem pairSign_scale (d a b : ℂ) (hd : d≠0) :
    pairSign (d*a) (d*b)=pairSign a b := by
  unfold pairSign
  rw [cross_scale,Complex.normSq_mul]
  exact mul_div_mul_left _ _ (ne_of_gt (Complex.normSq_pos.mpr hd))

theorem pairSign_positive (a : ℂ) (ha : a≠0) : pairSign a (I*a)=1 := by
  have h : (conj a*(I*a)).im=normSq a := by
    simp [Complex.mul_im,Complex.mul_re,Complex.normSq_apply]
  rw [pairSign,h]
  exact div_self (ne_of_gt (Complex.normSq_pos.mpr ha))

theorem pairSign_negative (a : ℂ) (ha : a≠0) : pairSign a (-I*a)= -1 := by
  have h : (conj a*(-I*a)).im= -normSq a := by
    simp [Complex.mul_im,Complex.mul_re,Complex.normSq_apply]
  rw [pairSign,h,neg_div]
  rw [div_self (ne_of_gt (Complex.normSq_pos.mpr ha))]

theorem sigma_norm_formula (T : ℂ→L[ℝ]ℂ) :
    sigma T=(conj (T 1)*T I).im/‖T 1‖^2 := by
  rw [sigma,pairSign,Complex.normSq_eq_norm_sq]

theorem sigma_cases (T : ℂ→L[ℝ]ℂ) (hn : T 1≠0)
    (h : (∀ w,T w=T 1*w) ∨ (∀ w,T w=T 1*conj w)) :
    sigma T=1 ∨ sigma T= -1 := by
  rcases h with h | h
  · left
    unfold sigma
    rw [h I,mul_comm (T 1) I]
    exact pairSign_positive _ hn
  · right
    unfold sigma
    rw [h I,Complex.conj_I,mul_comm (T 1) (-I)]
    exact pairSign_negative _ hn

theorem positive_whole (T : ℂ→L[ℝ]ℂ) (hn : T 1≠0)
    (h : (∀ w,T w=T 1*w) ∨ (∀ w,T w=T 1*conj w)) (hs : sigma T=1) :
    ∀ w,T w=T 1*w := by
  rcases h with h | h
  · exact h
  · have hm : sigma T= -1 := by
      unfold sigma
      rw [h I,Complex.conj_I,mul_comm (T 1) (-I)]
      exact pairSign_negative _ hn
    linarith

theorem negative_whole (T : ℂ→L[ℝ]ℂ) (hn : T 1≠0)
    (h : (∀ w,T w=T 1*w) ∨ (∀ w,T w=T 1*conj w)) (hs : sigma T= -1) :
    ∀ w,T w=T 1*conj w := by
  rcases h with h | h
  · have hm : sigma T=1 := by
      unfold sigma
      rw [h I,mul_comm (T 1) I]
      exact pairSign_positive _ hn
    linarith
  · exact h


theorem positive_restriction (T : ℂ→L[ℝ]ℂ)
    (h : ∀ w,T w=T 1*w) : (complexDerivative T).restrictScalars ℝ=T := by
  ext w
  change w • T 1=T w
  rw [h w,smul_eq_mul,mul_comm]

theorem positive_hasFDerivAt (f : ℂ→ℂ) (z : ℂ) (T : ℂ→L[ℝ]ℂ)
    (hf : HasFDerivAt f T z) (h : ∀ w,T w=T 1*w) :
    HasFDerivAt f (complexDerivative T) z :=
  hasFDerivAt_of_restrictScalars ℝ hf (positive_restriction T h)

theorem sigma_continuousAt {X : Type*} [TopologicalSpace X]
    (D : X→ℂ→L[ℝ]ℂ) (x : X) (hD : ContinuousAt D x) (hn : D x 1≠0) :
    ContinuousAt (fun y=>sigma (D y)) x := by
  have hA := hD.clm_apply (continuousAt_const (y:=(1:ℂ)))
  have hB := hD.clm_apply (continuousAt_const (y:=I))
  have hnum := Complex.continuous_im.continuousAt.comp
    ((Complex.continuous_conj.continuousAt.comp hA).mul hB)
  exact hnum.div (Complex.continuous_normSq.continuousAt.comp hA)
    (ne_of_gt (Complex.normSq_pos.mpr hn))

theorem continuous_of_local_models {X J : Type*} [TopologicalSpace X]
    (f : X→ℝ) (U : J→Set X) (g : J→X→ℝ) (hU : ∀ j,IsOpen (U j))
    (hcover : ∀ x,∃ j,x∈U j) (hg : ∀ j x,x∈U j→ContinuousAt (g j) x)
    (heq : ∀ j x,x∈U j→f x=g j x) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨j,hx⟩ := hcover x
  have he : f =ᶠ[𝓝 x] g j := by
    filter_upwards [(hU j).mem_nhds hx] with y hy
    exact heq j y hy
  exact (hg j x hx).congr_of_eventuallyEq he


theorem finite_constancy {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (f : X→ℝ) (hf : Continuous f) (hv : ∀ x,f x=1 ∨ f x= -1) (x y : X) :
    f x=f y := by
  apply (isPreconnected_univ : IsPreconnected (univ : Set X)).constant_of_mapsTo
    (T:=({1,-1}:Set ℝ)) (Set.toFinite _).isDiscrete hf.continuousOn
    (fun z _=>by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using hv z)
    (mem_univ x) (mem_univ y)

theorem upper_constancy (f : UpperHalfPlane→ℝ) (hf : Continuous f)
    (hv : ∀ x,f x=1 ∨ f x= -1) (x y : UpperHalfPlane) : f x=f y :=
  finite_constancy f hf hv x y

/-- Actual chart choice from the existing genuine curve coverage. -/
def chosenSide (p : Space) : Bool := Classical.choose (CurveAtlas.cover p)

def chosenKind (p : Space) : Kind := Classical.choose (Classical.choose_spec (CurveAtlas.cover p))

theorem chosen_source (p : Space) : p∈(chart (chosenSide p) (chosenKind p)).source :=
  Classical.choose_spec (Classical.choose_spec (CurveAtlas.cover p))

/-- A global value chosen from actual chart differentials; no continuity of the
chart choice is assumed. Chart independence and continuity are proved below. -/
def globalSign (pr0 : ℍ→Space) (z : ℍ) : ℝ :=
  sigma (coordinateDifferential pr0 (chosenSide (pr0 z)) (chosenKind (pr0 z)) z
    (chosen_source (pr0 z)))

/-- Actual local fderiv expression. The upper-half-plane chart is the existing
singleton chart, so changing its base point does not change this function. -/
def localSign (pr0 : ℍ→Space) (i : Bool) (k : Kind) (z : ℍ) : ℝ :=
  sigma (fderiv ℝ (coordinateMap pr0 i k z) (z:ℂ))

variable (pr0 : ℍ→Space)

theorem coordinate_change (i j : Bool) (k l : Kind) (z : ℍ)
    (hp : pr0 z∈(chart i k).source) (hq : pr0 z∈(chart j l).source) (w : ℂ) :
    coordinateDifferential pr0 j l z hq w=
      FrameChange.multiplier i j k l (pr0 z)*coordinateDifferential pr0 i k z hp w :=
  FrameChange.coordinates_change i j k l (pr0 z) hp hq
    (mfderiv Ir Ir pr0 z ((ThinPartFermiCovering.complexTangent z).symm w))

theorem sigma_chart (i j : Bool) (k l : Kind) (z : ℍ)
    (hp : pr0 z∈(chart i k).source) (hq : pr0 z∈(chart j l).source) :
    sigma (coordinateDifferential pr0 j l z hq)=
      sigma (coordinateDifferential pr0 i k z hp) := by
  unfold sigma
  rw [coordinate_change pr0 i j k l z hp hq 1,coordinate_change pr0 i j k l z hp hq I]
  exact pairSign_scale _ _ _ (FrameChange.multiplier_ne_zero i j k l (pr0 z) hp hq)

theorem globalSign_chart (i : Bool) (k : Kind) (z : ℍ)
    (hp : pr0 z∈(chart i k).source) :
    globalSign pr0 z=sigma (coordinateDifferential pr0 i k z hp) :=
  sigma_chart pr0 i (chosenSide (pr0 z)) k (chosenKind (pr0 z)) z hp (chosen_source (pr0 z))

variable (sm0 : letI := LocalMaximalityCurveModelVolume.baseMetric
    letI := ThinPartRealModel.chartedSpace Space
    IsLocalDiffeomorph Ir P ω pr0)

include sm0 in
theorem localSign_eq (i : Bool) (k : Kind) (z : ℍ)
    (hp : pr0 z∈(chart i k).source) :
    localSign pr0 i k z=sigma (coordinateDifferential pr0 i k z hp) := by
  unfold localSign
  rw [coordinateMap_fderiv pr0 sm0 i k z z hp]

variable (C : MeasurableFrame.Cover) (rho : ∀ i k,FrameRegularity.Patch i k→ℝ)
    (hr : FrameChange.Compatible rho) (hpos : ∀ i k p,0<rho i k p)
    (g0 : RiemannianBundle (fun p : Space=>TangentSpace Ir p))
    (hbase : ∀ p v w,g0.g.inner p v w=FrameChange.assembledMetric C rho p v w)
    (hg0 : ∀ (z : ℍ) (v w : TangentSpace Ir z),g0.g.inner (pr0 z)
      (mfderiv Ir Ir pr0 z v) (mfderiv Ir Ir pr0 z w)=
      ThinPartFermi.upperMetric z (ThinPartFermiCovering.realTangent z v)
        (ThinPartFermiCovering.realTangent z w))

include hr hpos hbase hg0 in
theorem actual_sign_cases (z : ℍ) : globalSign pr0 z=1 ∨ globalSign pr0 z= -1 :=
  sigma_cases _
    (actual_first_nonzero pr0 C rho hr hpos g0 hbase hg0 (chosen_source (pr0 z)))
    (actual_whole_alternative pr0 C rho hr hpos g0 hbase hg0 (chosen_source (pr0 z)))

include sm0 hr hpos hbase hg0 in
theorem actual_localSign_continuousAt (i : Bool) (k : Kind) (z : ℍ)
    (hp : pr0 z∈(chart i k).source) : ContinuousAt (localSign pr0 i k) z := by
  let D : ℍ→ℂ→L[ℝ]ℂ := fun w=>fderiv ℝ (coordinateMap pr0 i k z) (w:ℂ)
  have hD : ContinuousAt D z :=
    (coordinateMap_derivative_continuous pr0 sm0 i k z z hp).comp
      UpperHalfPlane.continuous_coe.continuousAt
  have hn : D z 1≠0 := by
    dsimp [D]
    rw [coordinateMap_fderiv pr0 sm0 i k z z hp]
    exact actual_first_nonzero pr0 C rho hr hpos g0 hbase hg0 hp
  change ContinuousAt (fun w=>sigma (D w)) z
  exact sigma_continuousAt D z hD hn

include sm0 hr hpos hbase hg0 in
theorem actual_sign_continuous : Continuous (globalSign pr0) := by
  let U : Bool×Kind→Set ℍ := fun j=>pr0 ⁻¹' (chart j.1 j.2).source
  let g : Bool×Kind→ℍ→ℝ := fun j=>localSign pr0 j.1 j.2
  apply continuous_of_local_models (globalSign pr0) U g
  · intro j
    exact (chart j.1 j.2).open_source.preimage (cover_analytic pr0 sm0).continuous
  · intro z
    obtain ⟨i,k,hp⟩ := CurveAtlas.cover (pr0 z)
    exact ⟨(i,k),hp⟩
  · intro j z hz
    exact actual_localSign_continuousAt pr0 sm0 C rho hr hpos g0 hbase hg0 j.1 j.2 z hz
  · intro j z hz
    exact (globalSign_chart pr0 j.1 j.2 z hz).trans (localSign_eq pr0 sm0 j.1 j.2 z hz).symm

include sm0 hr hpos hbase hg0 in
theorem actual_sign_constant (z w : ℍ) : globalSign pr0 z=globalSign pr0 w :=
  upper_constancy _ (actual_sign_continuous pr0 sm0 C rho hr hpos g0 hbase hg0)
    (actual_sign_cases pr0 C rho hr hpos g0 hbase hg0) z w

include sm0 hr hpos hbase hg0 in
theorem actual_positive_sigma (zbase : ℍ) (hpositive : globalSign pr0 zbase=1)
    (i : Bool) (k : Kind) (z : ℍ) (hp : pr0 z∈(chart i k).source) :
    sigma (coordinateDifferential pr0 i k z hp)=1 :=
  (globalSign_chart pr0 i k z hp).symm.trans
    ((actual_sign_constant pr0 sm0 C rho hr hpos g0 hbase hg0 z zbase).trans hpositive)

include sm0 hr hpos hbase hg0 in
theorem actual_positive_whole (zbase : ℍ) (hpositive : globalSign pr0 zbase=1)
    (i : Bool) (k : Kind) (z : ℍ) (hp : pr0 z∈(chart i k).source) :
    ∀ w,coordinateDifferential pr0 i k z hp w=coordinateDifferential pr0 i k z hp 1*w :=
  positive_whole _ (actual_first_nonzero pr0 C rho hr hpos g0 hbase hg0 hp)
    (actual_whole_alternative pr0 C rho hr hpos g0 hbase hg0 hp)
    (actual_positive_sigma pr0 sm0 C rho hr hpos g0 hbase hg0 zbase hpositive i k z hp)

include sm0 hr hpos hbase hg0 in
theorem actual_positive_restriction (zbase : ℍ) (hpositive : globalSign pr0 zbase=1)
    (i : Bool) (k : Kind) (z : ℍ) (hp : pr0 z∈(chart i k).source) :
    (complexDerivative (coordinateDifferential pr0 i k z hp)).restrictScalars ℝ=
      coordinateDifferential pr0 i k z hp :=
  positive_restriction _ (actual_positive_whole pr0 sm0 C rho hr hpos g0 hbase hg0 zbase hpositive i k z hp)

include sm0 hr hpos hbase hg0 in
theorem actual_positive_hasFDerivAt (zbase : ℍ) (hpositive : globalSign pr0 zbase=1)
    (i : Bool) (k : Kind) (z0 z : ℍ) (hp : pr0 z∈(chart i k).source) :
    HasFDerivAt (coordinateMap pr0 i k z0)
      (complexDerivative (coordinateDifferential pr0 i k z hp)) (z:ℂ) :=
  hasFDerivAt_of_restrictScalars ℝ (coordinateMap_hasFDerivAt pr0 sm0 i k z0 z hp)
    (actual_positive_restriction pr0 sm0 C rho hr hpos g0 hbase hg0 zbase hpositive i k z hp)

include sm0 hr hpos hbase hg0 in
theorem actual_positive_differentiableAt (zbase : ℍ) (hpositive : globalSign pr0 zbase=1)
    (i : Bool) (k : Kind) (z0 z : ℍ) (hp : pr0 z∈(chart i k).source) :
    DifferentiableAt ℂ (coordinateMap pr0 i k z0) (z:ℂ) :=
  (actual_positive_hasFDerivAt pr0 sm0 C rho hr hpos g0 hbase hg0 zbase hpositive i k z0 z hp).differentiableAt

include sm0 hr hpos hbase hg0 in
theorem actual_negative_sigma (zbase : ℍ) (hnegative : globalSign pr0 zbase= -1)
    (i : Bool) (k : Kind) (z : ℍ) (hp : pr0 z∈(chart i k).source) :
    sigma (coordinateDifferential pr0 i k z hp)= -1 :=
  (globalSign_chart pr0 i k z hp).symm.trans
    ((actual_sign_constant pr0 sm0 C rho hr hpos g0 hbase hg0 z zbase).trans hnegative)

include sm0 hr hpos hbase hg0 in
theorem actual_negative_whole (zbase : ℍ) (hnegative : globalSign pr0 zbase= -1)
    (i : Bool) (k : Kind) (z : ℍ) (hp : pr0 z∈(chart i k).source) :
    ∀ w,coordinateDifferential pr0 i k z hp w=coordinateDifferential pr0 i k z hp 1*conj w :=
  negative_whole _ (actual_first_nonzero pr0 C rho hr hpos g0 hbase hg0 hp)
    (actual_whole_alternative pr0 C rho hr hpos g0 hbase hg0 hp)
    (actual_negative_sigma pr0 sm0 C rho hr hpos g0 hbase hg0 zbase hnegative i k z hp)

include sm0 hr hpos hbase hg0 in
theorem actual_global_alternative (zbase : ℍ) :
    (∀ i k z (hp : pr0 z∈(chart i k).source) w,
      coordinateDifferential pr0 i k z hp w=coordinateDifferential pr0 i k z hp 1*w) ∨
    (∀ i k z (hp : pr0 z∈(chart i k).source) w,
      coordinateDifferential pr0 i k z hp w=coordinateDifferential pr0 i k z hp 1*conj w) := by
  rcases actual_sign_cases pr0 C rho hr hpos g0 hbase hg0 zbase with h | h
  · exact Or.inl (actual_positive_whole pr0 sm0 C rho hr hpos g0 hbase hg0 zbase h)
  · exact Or.inr (actual_negative_whole pr0 sm0 C rho hr hpos g0 hbase hg0 zbase h)

end Bolza.WPNativeCoverOrientation

run_cmd do
  for n in [
      ``Bolza.WPNativeCoverOrientation.pairSign,
      ``Bolza.WPNativeCoverOrientation.sigma,
      ``Bolza.WPNativeCoverOrientation.complexDerivative,
      ``Bolza.WPNativeCoverOrientation.cross_scale,
      ``Bolza.WPNativeCoverOrientation.pairSign_scale,
      ``Bolza.WPNativeCoverOrientation.pairSign_positive,
      ``Bolza.WPNativeCoverOrientation.pairSign_negative,
      ``Bolza.WPNativeCoverOrientation.sigma_norm_formula,
      ``Bolza.WPNativeCoverOrientation.sigma_cases,
      ``Bolza.WPNativeCoverOrientation.positive_whole,
      ``Bolza.WPNativeCoverOrientation.negative_whole,
      ``Bolza.WPNativeCoverOrientation.positive_restriction,
      ``Bolza.WPNativeCoverOrientation.positive_hasFDerivAt,
      ``Bolza.WPNativeCoverOrientation.sigma_continuousAt,
      ``Bolza.WPNativeCoverOrientation.continuous_of_local_models,
      ``Bolza.WPNativeCoverOrientation.finite_constancy,
      ``Bolza.WPNativeCoverOrientation.upper_constancy,
      ``Bolza.WPNativeCoverOrientation.chosenSide,
      ``Bolza.WPNativeCoverOrientation.chosenKind,
      ``Bolza.WPNativeCoverOrientation.chosen_source,
      ``Bolza.WPNativeCoverOrientation.globalSign,
      ``Bolza.WPNativeCoverOrientation.localSign,
      ``Bolza.WPNativeCoverOrientation.coordinate_change,
      ``Bolza.WPNativeCoverOrientation.sigma_chart,
      ``Bolza.WPNativeCoverOrientation.globalSign_chart,
      ``Bolza.WPNativeCoverOrientation.localSign_eq,
      ``Bolza.WPNativeCoverOrientation.actual_sign_cases,
      ``Bolza.WPNativeCoverOrientation.actual_localSign_continuousAt,
      ``Bolza.WPNativeCoverOrientation.actual_sign_continuous,
      ``Bolza.WPNativeCoverOrientation.actual_sign_constant,
      ``Bolza.WPNativeCoverOrientation.actual_positive_sigma,
      ``Bolza.WPNativeCoverOrientation.actual_positive_whole,
      ``Bolza.WPNativeCoverOrientation.actual_positive_restriction,
      ``Bolza.WPNativeCoverOrientation.actual_positive_hasFDerivAt,
      ``Bolza.WPNativeCoverOrientation.actual_positive_differentiableAt,
      ``Bolza.WPNativeCoverOrientation.actual_negative_sigma,
      ``Bolza.WPNativeCoverOrientation.actual_negative_whole,
      ``Bolza.WPNativeCoverOrientation.actual_global_alternative] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

#print Bolza.WPNativeCoverOrientation.pairSign
#print axioms Bolza.WPNativeCoverOrientation.pairSign
#print Bolza.WPNativeCoverOrientation.sigma
#print axioms Bolza.WPNativeCoverOrientation.sigma
#print Bolza.WPNativeCoverOrientation.complexDerivative
#print axioms Bolza.WPNativeCoverOrientation.complexDerivative
#print Bolza.WPNativeCoverOrientation.cross_scale
#print axioms Bolza.WPNativeCoverOrientation.cross_scale
#print Bolza.WPNativeCoverOrientation.pairSign_scale
#print axioms Bolza.WPNativeCoverOrientation.pairSign_scale
#print Bolza.WPNativeCoverOrientation.pairSign_positive
#print axioms Bolza.WPNativeCoverOrientation.pairSign_positive
#print Bolza.WPNativeCoverOrientation.pairSign_negative
#print axioms Bolza.WPNativeCoverOrientation.pairSign_negative
#print Bolza.WPNativeCoverOrientation.sigma_norm_formula
#print axioms Bolza.WPNativeCoverOrientation.sigma_norm_formula
#print Bolza.WPNativeCoverOrientation.sigma_cases
#print axioms Bolza.WPNativeCoverOrientation.sigma_cases
#print Bolza.WPNativeCoverOrientation.positive_whole
#print axioms Bolza.WPNativeCoverOrientation.positive_whole
#print Bolza.WPNativeCoverOrientation.negative_whole
#print axioms Bolza.WPNativeCoverOrientation.negative_whole
#print Bolza.WPNativeCoverOrientation.positive_restriction
#print axioms Bolza.WPNativeCoverOrientation.positive_restriction
#print Bolza.WPNativeCoverOrientation.positive_hasFDerivAt
#print axioms Bolza.WPNativeCoverOrientation.positive_hasFDerivAt
#print Bolza.WPNativeCoverOrientation.sigma_continuousAt
#print axioms Bolza.WPNativeCoverOrientation.sigma_continuousAt
#print Bolza.WPNativeCoverOrientation.continuous_of_local_models
#print axioms Bolza.WPNativeCoverOrientation.continuous_of_local_models
#print Bolza.WPNativeCoverOrientation.finite_constancy
#print axioms Bolza.WPNativeCoverOrientation.finite_constancy
#print Bolza.WPNativeCoverOrientation.upper_constancy
#print axioms Bolza.WPNativeCoverOrientation.upper_constancy
#print Bolza.WPNativeCoverOrientation.chosenSide
#print axioms Bolza.WPNativeCoverOrientation.chosenSide
#print Bolza.WPNativeCoverOrientation.chosenKind
#print axioms Bolza.WPNativeCoverOrientation.chosenKind
#print Bolza.WPNativeCoverOrientation.chosen_source
#print axioms Bolza.WPNativeCoverOrientation.chosen_source
#print Bolza.WPNativeCoverOrientation.globalSign
#print axioms Bolza.WPNativeCoverOrientation.globalSign
#print Bolza.WPNativeCoverOrientation.localSign
#print axioms Bolza.WPNativeCoverOrientation.localSign
#print Bolza.WPNativeCoverOrientation.coordinate_change
#print axioms Bolza.WPNativeCoverOrientation.coordinate_change
#print Bolza.WPNativeCoverOrientation.sigma_chart
#print axioms Bolza.WPNativeCoverOrientation.sigma_chart
#print Bolza.WPNativeCoverOrientation.globalSign_chart
#print axioms Bolza.WPNativeCoverOrientation.globalSign_chart
#print Bolza.WPNativeCoverOrientation.localSign_eq
#print axioms Bolza.WPNativeCoverOrientation.localSign_eq
#print Bolza.WPNativeCoverOrientation.actual_sign_cases
#print axioms Bolza.WPNativeCoverOrientation.actual_sign_cases
#print Bolza.WPNativeCoverOrientation.actual_localSign_continuousAt
#print axioms Bolza.WPNativeCoverOrientation.actual_localSign_continuousAt
#print Bolza.WPNativeCoverOrientation.actual_sign_continuous
#print axioms Bolza.WPNativeCoverOrientation.actual_sign_continuous
#print Bolza.WPNativeCoverOrientation.actual_sign_constant
#print axioms Bolza.WPNativeCoverOrientation.actual_sign_constant
#print Bolza.WPNativeCoverOrientation.actual_positive_sigma
#print axioms Bolza.WPNativeCoverOrientation.actual_positive_sigma
#print Bolza.WPNativeCoverOrientation.actual_positive_whole
#print axioms Bolza.WPNativeCoverOrientation.actual_positive_whole
#print Bolza.WPNativeCoverOrientation.actual_positive_restriction
#print axioms Bolza.WPNativeCoverOrientation.actual_positive_restriction
#print Bolza.WPNativeCoverOrientation.actual_positive_hasFDerivAt
#print axioms Bolza.WPNativeCoverOrientation.actual_positive_hasFDerivAt
#print Bolza.WPNativeCoverOrientation.actual_positive_differentiableAt
#print axioms Bolza.WPNativeCoverOrientation.actual_positive_differentiableAt
#print Bolza.WPNativeCoverOrientation.actual_negative_sigma
#print axioms Bolza.WPNativeCoverOrientation.actual_negative_sigma
#print Bolza.WPNativeCoverOrientation.actual_negative_whole
#print axioms Bolza.WPNativeCoverOrientation.actual_negative_whole
#print Bolza.WPNativeCoverOrientation.actual_global_alternative
#print axioms Bolza.WPNativeCoverOrientation.actual_global_alternative
