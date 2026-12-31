/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.WPNativeReflectedCoverCoefficient
public import Bolza.H0PrimitiveLinearEquivalence
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
namespace Bolza.WPNativeQuadraticDescent
open Complex Set Topology Filter Bundle
open scoped Manifold ContDiff UpperHalfPlane ComplexConjugate
open GluedCurve CurveAtlas LocalConformalFrame H0ComplexRegularBundle
open H0QuadraticSectionsPrepared H0RegularSectionCoefficients H0ComplexTangentCoordinates
open H0PrimitiveGlobalRegularity H0PrimitiveInverse
open WPNativeCoverDifferential WPNativeCoverOrientation WPNativeCoverLocalInverse
open WPNativeComplexCover WPNativeQuadraticPullback WPNativeReflectedBanach
open WPNativeReflectedCoverCoefficient
attribute [local instance] WPNativeReflectedDeckAction.lowerTopology
local notation "Ir" => 𝓘(ℝ,ℂ)
local notation "P" => 𝓘(ℝ,ThinPartFermi.Plane)

theorem ratio_invariant (q t d e a : ℂ) (hd : d≠0) (he : e≠0)
    (hq : t*a^2=q) (hc : e*a=d) : q/d^2=t/e^2 := by
  apply (div_eq_div_iff (pow_ne_zero 2 hd) (pow_ne_zero 2 he)).mpr
  rw [←hq,←hc]
  ring

theorem ratio_transition (q d e m : ℂ) (hd : d≠0) (he : e≠0) (hc : e=m*d) :
    q/d^2=(q/e^2)*m^2 := by
  field_simp
  rw [hc]
  ring

theorem ratio_inverse (q d b : ℂ) (h : d*b=1) : q/d^2=q*b^2 := by
  have hd : d≠0 := by intro hz; simp [hz] at h
  apply (div_eq_iff (pow_ne_zero 2 hd)).mpr
  symm
  calc
    _=q*(d*b)^2 := by ring
    _=q := by rw [h];ring

theorem upper_chart_value (zc z : ℍ) : chartAt ℂ zc z=(z:ℂ) := rfl
theorem upper_chart_target (zc : ℍ) (w : ℂ)
    (hw : w∈(chartAt ℂ zc).target) : 0<w.im := by
  have he : (((chartAt ℂ zc).symm w : ℍ):ℂ)=w := by
    simpa only [upper_chart_value] using (chartAt ℂ zc).right_inv hw
  have hp := ((chartAt ℂ zc).symm w).im_pos
  change 0<(((chartAt ℂ zc).symm w : ℍ):ℂ).im at hp
  exact he ▸ hp

def liftedValue (pr0 : ℍ→Space) (Γ0 : Subgroup (ℍ≃ᵢℍ)) (G : reflectedSpace Γ0)
    (i : Bool) (k : Kind) (z : ℍ) (hp : pr0 z∈(chart i k).source) : ℂ :=
  upperQuadratic Γ0 G (z:ℂ)/(coordinateDifferential pr0 i k z hp 1)^2

section Actual
variable (pr0 : ℍ→Space)
  (sm0 : letI := LocalMaximalityCurveModelVolume.baseMetric
    letI := ThinPartRealModel.chartedSpace Space
    IsLocalDiffeomorph Ir P ω pr0)
  (Γ0 : Subgroup (ℍ≃ᵢℍ)) (e0 : ThinPartEmbeddedCollar.Ambient Γ0≃ₜSpace)
  (ep0 : ∀ z,e0 (ThinPartEmbeddedCollar.ambientProjection Γ0 z)=pr0 z)
  (C : MeasurableFrame.Cover) (rho : ∀ i k,FrameRegularity.Patch i k→ℝ)
  (hr : FrameChange.Compatible rho) (hpos : ∀ i k p,0<rho i k p)
  (g0 : RiemannianBundle (fun p : Space=>TangentSpace Ir p))
  (hbase : ∀ p v w,g0.g.inner p v w=FrameChange.assembledMetric C rho p v w)
  (hg0 : ∀ (z : ℍ) (v w : TangentSpace Ir z),g0.g.inner (pr0 z)
    (mfderiv Ir Ir pr0 z v) (mfderiv Ir Ir pr0 z w)=
    ThinPartFermi.upperMetric z (ThinPartFermiCovering.realTangent z v)
      (ThinPartFermiCovering.realTangent z w))
  (zbase : ℍ) (hpositive : globalSign pr0 zbase=1)

include ep0 in
def liftPoint (p : Space) : ℍ := Classical.choose (actual_surjective Γ0 pr0 e0 ep0 p)
include ep0 in
theorem liftPoint_spec (p : Space) : pr0 (liftPoint pr0 Γ0 e0 ep0 p)=p :=
  Classical.choose_spec (actual_surjective Γ0 pr0 e0 ep0 p)

include ep0 in
def pointCoefficient (G : reflectedSpace Γ0) (i : Bool) (k : Kind) (p : Space) : ℂ := by
  classical
  exact if hp : p∈(chart i k).source then
    liftedValue pr0 Γ0 G i k (liftPoint pr0 Γ0 e0 ep0 p)
      (by rw [liftPoint_spec pr0 Γ0 e0 ep0 p];exact hp)
  else 0

include sm0 ep0 hr hpos hbase hg0 hpositive in
theorem liftedValue_independent (G : reflectedSpace Γ0) (i : Bool) (k : Kind) (z u : ℍ)
    (hp : pr0 z∈(chart i k).source) (hu : pr0 u∈(chart i k).source)
    (he : pr0 z=pr0 u) : liftedValue pr0 Γ0 G i k z hp=liftedValue pr0 Γ0 G i k u hu := by
  obtain ⟨g,rfl⟩ := (actual_fiber_iff Γ0 pr0 e0 ep0 z u).mp he
  exact ratio_invariant _ _ _ _ _
    (actual_first_nonzero pr0 C rho hr hpos g0 hbase hg0 hp)
    (actual_first_nonzero pr0 C rho hr hpos g0 hbase hg0 hu)
    (upperQuadratic_covariance Γ0 G g z)
    (actual_derivative_chain pr0 sm0 Γ0 e0 ep0 C rho hr hpos g0 hbase hg0 zbase hpositive g i k z hp hu)

include sm0 ep0 hr hpos hbase hg0 hpositive in
theorem pointCoefficient_in_lift (G : reflectedSpace Γ0) (i : Bool) (k : Kind) (z : ℍ)
    (hp : pr0 z∈(chart i k).source) :
    pointCoefficient pr0 Γ0 e0 ep0 G i k (pr0 z)=liftedValue pr0 Γ0 G i k z hp := by
  classical
  unfold pointCoefficient
  rw [dif_pos hp]
  exact liftedValue_independent pr0 sm0 Γ0 e0 ep0 C rho hr hpos g0 hbase hg0 zbase hpositive
    G i k _ z _ hp (liftPoint_spec pr0 Γ0 e0 ep0 (pr0 z))

include sm0 ep0 hr hpos hbase hg0 hpositive in
theorem pointCoefficient_overlap (G : reflectedSpace Γ0) (i j : Bool) (k l : Kind)
    (p : Space) (hp : p∈(chart i k).source) (hq : p∈(chart j l).source) :
    pointCoefficient pr0 Γ0 e0 ep0 G i k p=
      pointCoefficient pr0 Γ0 e0 ep0 G j l p*(FrameChange.multiplier i j k l p)^2 := by
  obtain ⟨z,rfl⟩ := actual_surjective Γ0 pr0 e0 ep0 p
  rw [pointCoefficient_in_lift pr0 sm0 Γ0 e0 ep0 C rho hr hpos g0 hbase hg0 zbase hpositive G i k z hp,
    pointCoefficient_in_lift pr0 sm0 Γ0 e0 ep0 C rho hr hpos g0 hbase hg0 zbase hpositive G j l z hq]
  exact ratio_transition _ _ _ _
    (actual_first_nonzero pr0 C rho hr hpos g0 hbase hg0 hp)
    (actual_first_nonzero pr0 C rho hr hpos g0 hbase hg0 hq)
    (coordinate_change pr0 i j k l z hp hq 1)

def parameterValue (G : reflectedSpace Γ0) (i : Bool) (k : Kind) (w : ℂ) : ℂ :=
  pointCoefficient pr0 Γ0 e0 ep0 G i k ((chart i k).symm w)

def inversePull (G : reflectedSpace Γ0) (zc : ℍ) (i : Bool) (k : Kind) (y : ℂ) : ℂ :=
  upperQuadratic Γ0 G ((coordinateHomeomorph pr0 sm0 zc i k).symm y)*
    (deriv (coordinateHomeomorph pr0 sm0 zc i k).symm y)^2

theorem inverse_maps_upper (zc : ℍ) (i : Bool) (k : Kind) :
    MapsTo (coordinateHomeomorph pr0 sm0 zc i k).symm
      (coordinateHomeomorph pr0 sm0 zc i k).target {z : ℂ | 0<z.im} := by
  intro y hy
  have hs := (coordinatePartial_source (chartAt ℂ zc) (inverseHomeomorph pr0 sm0 zc)
    (chart i k) _).mp ((coordinateHomeomorph pr0 sm0 zc i k).map_target hy)
  exact upper_chart_target zc _ hs.1.1

include hr hpos hbase hg0 hpositive in
theorem inversePull_holomorphic (G : reflectedSpace Γ0) (zc : ℍ) (i : Bool) (k : Kind) :
    DifferentiableOn ℂ (inversePull pr0 sm0 Γ0 G zc i k)
      (coordinateHomeomorph pr0 sm0 zc i k).target :=
  holomorphic_pull (upperQuadratic Γ0 G) (coordinateHomeomorph pr0 sm0 zc i k).symm _ _
    (coordinateHomeomorph pr0 sm0 zc i k).open_target (upperQuadratic_holomorphic Γ0 G)
    (coordinate_biholomorphic pr0 sm0 C rho hr hpos g0 hbase hg0 zbase hpositive zc i k).2
    (inverse_maps_upper pr0 sm0 zc i k)

include sm0 ep0 hr hpos hbase hg0 hpositive in
theorem parameterValue_inversePull (G : reflectedSpace Γ0) (zc : ℍ) (i : Bool) (k : Kind)
    (y : ℂ) (hy : y∈(coordinateHomeomorph pr0 sm0 zc i k).target) :
    parameterValue pr0 Γ0 e0 ep0 G i k y=inversePull pr0 sm0 Γ0 G zc i k y := by
  let e := coordinateHomeomorph pr0 sm0 zc i k
  let w := e.symm y
  let z := (chartAt ℂ zc).symm w
  have hs : w∈e.source := e.map_target hy
  have hp := coordinate_source_field pr0 sm0 zc i k w hs
  have hu := (coordinatePartial_source (chartAt ℂ zc) (inverseHomeomorph pr0 sm0 zc) (chart i k) w).mp hs
  have hz : (z:ℂ)=w := by
    simpa only [upper_chart_value] using (chartAt ℂ zc).right_inv hu.1.1
  have hf : chart i k (pr0 z)=y := by
    have h := coordinate_forward_eq pr0 sm0 zc i k w hs
    change e w=chart i k (pr0 z) at h
    exact h.symm.trans (e.right_inv hy)
  have hp' : (chart i k).symm y=pr0 z := by rw [←hf];exact (chart i k).left_inv hp
  unfold parameterValue
  rw [hp',pointCoefficient_in_lift pr0 sm0 Γ0 e0 ep0 C rho hr hpos g0 hbase hg0 zbase hpositive G i k z hp]
  let d := coordinateDifferential pr0 i k z hp 1
  have hd : d≠0 := actual_first_nonzero pr0 C rho hr hpos g0 hbase hg0 hp
  have hi := coordinate_inverse_hasFDerivAt pr0 sm0 C rho hr hpos g0 hbase hg0 zbase hpositive zc i k y hy
  change HasFDerivAt e.symm ((scalarEquiv d hd).symm : ℂ→L[ℂ]ℂ) y at hi
  have hb : d*deriv e.symm y=1 := by
    rw [hi.hasDerivAt.deriv]
    change (scalarEquiv d hd) ((scalarEquiv d hd).symm 1)=1
    exact (scalarEquiv d hd).apply_symm_apply 1
  change upperQuadratic Γ0 G (z:ℂ)/d^2=upperQuadratic Γ0 G w*(deriv e.symm y)^2
  rw [hz]
  exact ratio_inverse _ _ _ hb

include sm0 ep0 hr hpos hbase hg0 hpositive in
theorem parameterValue_holomorphic (G : reflectedSpace Γ0) (i : Bool) (k : Kind) :
    DifferentiableOn ℂ (parameterValue pr0 Γ0 e0 ep0 G i k) (parameters k) := by
  intro y hy
  have hyt : y∈(chart i k).target := by simpa only [chart_target] using hy
  let p := (chart i k).symm y
  obtain ⟨zc,hzc⟩ := actual_surjective Γ0 pr0 e0 ep0 p
  have hp : pr0 zc∈(chart i k).source := by rw [hzc];exact (chart i k).map_target hyt
  have he : chart i k (pr0 zc)=y := by rw [hzc];exact (chart i k).right_inv hyt
  have hmem : y∈(coordinateHomeomorph pr0 sm0 zc i k).target := by
    rw [←he];exact coordinate_target_mem pr0 sm0 zc i k hp
  have hdiff := (inversePull_holomorphic pr0 sm0 Γ0 C rho hr hpos g0 hbase hg0 zbase hpositive G zc i k).differentiableAt
    ((coordinateHomeomorph pr0 sm0 zc i k).open_target.mem_nhds hmem)
  have hagree : parameterValue pr0 Γ0 e0 ep0 G i k=ᶠ[nhds y] inversePull pr0 sm0 Γ0 G zc i k := by
    filter_upwards [(coordinateHomeomorph pr0 sm0 zc i k).open_target.mem_nhds hmem] with u hu
    exact parameterValue_inversePull pr0 sm0 Γ0 e0 ep0 C rho hr hpos g0 hbase hg0 zbase hpositive G zc i k u hu
  exact (hdiff.congr_of_eventuallyEq hagree).differentiableWithinAt

def coefficients (G : reflectedSpace Γ0) : ∀ (i : Bool) (k : Kind),parameters k→ℂ :=
  fun i k w=>parameterValue pr0 Γ0 e0 ep0 G i k w.val

theorem extend_coefficients (G : reflectedSpace Γ0) (i : Bool) (k : Kind) (w : ℂ)
    (hw : w∈parameters k) :
    extend (coefficients pr0 Γ0 e0 ep0 G) i k w=parameterValue pr0 Γ0 e0 ep0 G i k w := by
  classical
  simp only [extend,coefficients,dif_pos hw]

include sm0 ep0 hr hpos hbase hg0 hpositive in
theorem coefficients_holomorphic (G : reflectedSpace Γ0) (i : Bool) (k : Kind) :
    DifferentiableOn ℂ (extend (coefficients pr0 Γ0 e0 ep0 G) i k) (parameters k) := by
  apply (parameterValue_holomorphic pr0 sm0 Γ0 e0 ep0 C rho hr hpos g0 hbase hg0 zbase hpositive G i k).congr
  intro w hw
  exact extend_coefficients pr0 Γ0 e0 ep0 G i k w hw

include sm0 ep0 hr hpos hbase hg0 hpositive in
theorem coefficients_covariance (G : reflectedSpace Γ0) (i j : Bool) (k l : Kind)
    (w : ℂ) (hw : w∈((chart i k).symm.trans (chart j l)).source) :
    extend (coefficients pr0 Γ0 e0 ep0 G) j l (FrameChange.transition i j k l w)*
      deriv (FrameChange.transition i j k l) w^2=
    extend (coefficients pr0 Γ0 e0 ep0 G) i k w := by
  change w∈(chart i k).target ∧ (chart i k).symm w∈(chart j l).source at hw
  let p := (chart i k).symm w
  have hp : p∈(chart i k).source := (chart i k).map_target hw.1
  have he : chart i k p=w := (chart i k).right_inv hw.1
  have ht : FrameChange.transition i j k l w=chart j l p := rfl
  have hwi : w∈parameters k := by
    change w∈(parameters k : Set ℂ)
    simpa only [chart_target] using hw.1
  have hwj : FrameChange.transition i j k l w∈parameters l := by
    rw [ht]
    change chart j l p∈(parameters l : Set ℂ)
    simpa only [chart_target] using (chart j l).map_source hw.2
  rw [extend_coefficients pr0 Γ0 e0 ep0 G j l _ hwj,extend_coefficients pr0 Γ0 e0 ep0 G i k w hwi]
  unfold parameterValue
  rw [ht,(chart j l).left_inv hw.2]
  change pointCoefficient pr0 Γ0 e0 ep0 G j l p*deriv (FrameChange.transition i j k l) w^2=
    pointCoefficient pr0 Γ0 e0 ep0 G i k p
  have h := pointCoefficient_overlap pr0 sm0 Γ0 e0 ep0 C rho hr hpos g0 hbase hg0 zbase hpositive G i j k l p hp hw.2
  change pointCoefficient pr0 Γ0 e0 ep0 G i k p=
    pointCoefficient pr0 Γ0 e0 ep0 G j l p*deriv (FrameChange.transition i j k l) (chart i k p)^2 at h
  rw [he] at h
  exact h.symm

theorem pointCoefficient_add (G H : reflectedSpace Γ0) (i : Bool) (k : Kind) (p : Space) :
    pointCoefficient pr0 Γ0 e0 ep0 (G+H) i k p=
      pointCoefficient pr0 Γ0 e0 ep0 G i k p+pointCoefficient pr0 Γ0 e0 ep0 H i k p := by
  classical
  unfold pointCoefficient
  split_ifs with hp
  · unfold liftedValue
    rw [upperQuadratic_add]
    exact add_div _ _ _
  · simp

theorem pointCoefficient_smul (c : ℂ) (G : reflectedSpace Γ0) (i : Bool) (k : Kind) (p : Space) :
    pointCoefficient pr0 Γ0 e0 ep0 (c • G) i k p=
      conj c*pointCoefficient pr0 Γ0 e0 ep0 G i k p := by
  classical
  unfold pointCoefficient
  split_ifs with hp
  · unfold liftedValue
    rw [upperQuadratic_smul]
    ring
  · simp

include sm0 ep0 hr hpos hbase hg0 hpositive in
def primitive (G : reflectedSpace Γ0) : QuadraticSection where
  coefficients := coefficients pr0 Γ0 e0 ep0 G
  holomorphic := coefficients_holomorphic pr0 sm0 Γ0 e0 ep0 C rho hr hpos g0 hbase hg0 zbase hpositive G
  covariance := coefficients_covariance pr0 sm0 Γ0 e0 ep0 C rho hr hpos g0 hbase hg0 zbase hpositive G

include sm0 ep0 hr hpos hbase hg0 hpositive in
theorem primitive_add (G H : reflectedSpace Γ0) :
    primitive pr0 sm0 Γ0 e0 ep0 C rho hr hpos g0 hbase hg0 zbase hpositive (G+H)=
      primitive pr0 sm0 Γ0 e0 ep0 C rho hr hpos g0 hbase hg0 zbase hpositive G+
      primitive pr0 sm0 Γ0 e0 ep0 C rho hr hpos g0 hbase hg0 zbase hpositive H := by
  apply H0PrimitiveCompleteness.first_copy_ext
  intro k w hw
  rw [H0PrimitiveLinear.eval_add]
  change extend (coefficients pr0 Γ0 e0 ep0 (G+H)) false k w=
    extend (coefficients pr0 Γ0 e0 ep0 G) false k w+extend (coefficients pr0 Γ0 e0 ep0 H) false k w
  rw [extend_coefficients pr0 Γ0 e0 ep0 (G+H) false k w hw,
    extend_coefficients pr0 Γ0 e0 ep0 G false k w hw,extend_coefficients pr0 Γ0 e0 ep0 H false k w hw]
  exact pointCoefficient_add pr0 Γ0 e0 ep0 G H false k ((chart false k).symm w)

include sm0 ep0 hr hpos hbase hg0 hpositive in
theorem primitive_smul (c : ℂ) (G : reflectedSpace Γ0) :
    primitive pr0 sm0 Γ0 e0 ep0 C rho hr hpos g0 hbase hg0 zbase hpositive (c • G)=
      conj c • primitive pr0 sm0 Γ0 e0 ep0 C rho hr hpos g0 hbase hg0 zbase hpositive G := by
  apply H0PrimitiveCompleteness.first_copy_ext
  intro k w hw
  rw [H0PrimitiveLinear.eval_smul]
  change extend (coefficients pr0 Γ0 e0 ep0 (c • G)) false k w=
    conj c*extend (coefficients pr0 Γ0 e0 ep0 G) false k w
  rw [extend_coefficients pr0 Γ0 e0 ep0 (c • G) false k w hw,
    extend_coefficients pr0 Γ0 e0 ep0 G false k w hw]
  exact pointCoefficient_smul pr0 Γ0 e0 ep0 c G false k ((chart false k).symm w)

include sm0 ep0 hr hpos hbase hg0 hpositive in
def descent (G : reflectedSpace Γ0) : RegularTensorSection :=
  toRegularSection (primitive pr0 sm0 Γ0 e0 ep0 C rho hr hpos g0 hbase hg0 zbase hpositive G)

theorem regular_coefficient (Q : QuadraticSection) (i : Bool) (k : Kind)
    (p : Space) (hp : p∈(chart i k).source) :
    coefficientAt (toRegularSection Q) i k p=eval Q i k (chart i k p) := by
  have h := eval_from_on_chart (toRegularSection Q) i k p hp
  rw [fromRegularSection_toRegularSection] at h
  exact h.symm

include sm0 ep0 hr hpos hbase hg0 hpositive in
theorem descent_coefficient (G : reflectedSpace Γ0) (i : Bool) (k : Kind)
    (p : Space) (hp : p∈(chart i k).source) :
    coefficientAt (descent pr0 sm0 Γ0 e0 ep0 C rho hr hpos g0 hbase hg0 zbase hpositive G) i k p=
      pointCoefficient pr0 Γ0 e0 ep0 G i k p := by
  rw [descent,regular_coefficient _ i k p hp]
  change extend (coefficients pr0 Γ0 e0 ep0 G) i k (chart i k p)=_
  have hw : chart i k p∈parameters k := by
    change chart i k p∈(parameters k : Set ℂ)
    simpa only [chart_target] using (chart i k).map_source hp
  rw [extend_coefficients pr0 Γ0 e0 ep0 G i k _ hw]
  unfold parameterValue
  rw [(chart i k).left_inv hp]

include sm0 ep0 hr hpos hbase hg0 hpositive in
theorem descent_pullback (G : reflectedSpace Γ0) (z : ℍ) :
    pullback pr0 (descent pr0 sm0 Γ0 e0 ep0 C rho hr hpos g0 hbase hg0 zbase hpositive G) z=
      upperQuadratic Γ0 G (z:ℂ) := by
  obtain ⟨i,k,hp⟩ := CurveAtlas.cover (pr0 z)
  rw [pullback_in_chart pr0 _ i k z hp]
  unfold localValue
  rw [descent_coefficient pr0 sm0 Γ0 e0 ep0 C rho hr hpos g0 hbase hg0 zbase hpositive G i k _ hp,
    pointCoefficient_in_lift pr0 sm0 Γ0 e0 ep0 C rho hr hpos g0 hbase hg0 zbase hpositive G i k z hp]
  exact div_mul_cancel₀ _ (pow_ne_zero 2 (actual_first_nonzero pr0 C rho hr hpos g0 hbase hg0 hp))

include ep0 hr hpos hbase hg0 in
theorem pullback_injective : Function.Injective (pullback pr0 : RegularTensorSection→ℍ→ℂ) := by
  intro s t he
  apply DFunLike.ext
  intro p
  obtain ⟨z,rfl⟩ := actual_surjective Γ0 pr0 e0 ep0 p
  obtain ⟨i,k,hp⟩ := CurveAtlas.cover (pr0 z)
  have hc : coefficientAt s i k (pr0 z)=coefficientAt t i k (pr0 z) := by
    have h := congrFun he z
    rw [pullback_in_chart pr0 s i k z hp,pullback_in_chart pr0 t i k z hp] at h
    exact mul_right_cancel₀ (pow_ne_zero 2 (actual_first_nonzero pr0 C rho hr hpos g0 hbase hg0 hp)) h
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  have hs := H0ComplexContinuous.arbitrary_continuous_reconstruct i k (pr0 z) hp (s (pr0 z)) v w
  have ht := H0ComplexContinuous.arbitrary_continuous_reconstruct i k (pr0 z) hp (t (pr0 z)) v w
  have hs' : s (pr0 z) v w=coefficientAt s i k (pr0 z)*
      H0ComplexChartTensors.coordinates i k (pr0 z) hp v*
      H0ComplexChartTensors.coordinates i k (pr0 z) hp w := by
    simpa only [coefficientAt,tangentTriv_inverse i k (pr0 z) hp 1] using hs
  have ht' : t (pr0 z) v w=coefficientAt t i k (pr0 z)*
      H0ComplexChartTensors.coordinates i k (pr0 z) hp v*
      H0ComplexChartTensors.coordinates i k (pr0 z) hp w := by
    simpa only [coefficientAt,tangentTriv_inverse i k (pr0 z) hp 1] using ht
  rw [hs',ht',hc]

include sm0 ep0 hr hpos hbase hg0 hpositive in
theorem descent_unique (G : reflectedSpace Γ0) (s : RegularTensorSection)
    (hs : ∀ z,pullback pr0 s z=upperQuadratic Γ0 G (z:ℂ)) :
    s=descent pr0 sm0 Γ0 e0 ep0 C rho hr hpos g0 hbase hg0 zbase hpositive G := by
  apply pullback_injective pr0 Γ0 e0 ep0 C rho hr hpos g0 hbase hg0
  funext z
  rw [descent_pullback pr0 sm0 Γ0 e0 ep0 C rho hr hpos g0 hbase hg0 zbase hpositive]
  exact hs z
end Actual

section NativeBound
variable (C : MeasurableFrame.Cover) (rho : ∀ i k,FrameRegularity.Patch i k → ℝ)
    (hr : FrameChange.Compatible rho) (hpos : ∀ i k p,0<rho i k p)
    (hm : ∀ i k,Measurable (rho i k))
    (g0 : RiemannianBundle (fun p : Space => TangentSpace Ir p))
    (hbase : ∀ p v w,g0.g.inner p v w=FrameChange.assembledMetric C rho p v w)
    (Γ0 : Subgroup (ℍ ≃ᵢ ℍ)) (h0 : ThinPartAmbientCharts.LocalDisjoint Γ0)
    (ha0 : ThinPartAmbientCharts.AnalyticAction Γ0) (pr0 : ℍ → Space)
    (e0 : ThinPartEmbeddedCollar.Ambient Γ0 ≃ₜ Space)
    (ep0 : ∀ z,e0 (ThinPartEmbeddedCollar.ambientProjection Γ0 z)=pr0 z)
    (sm0 : letI := LocalMaximalityCurveModelVolume.baseMetric
      letI := ThinPartRealModel.chartedSpace Space
      IsLocalDiffeomorph Ir P ω pr0)
    (hg0 : ∀ (z : ℍ) (v w : TangentSpace Ir z),g0.g.inner (pr0 z)
      (mfderiv Ir Ir pr0 z v) (mfderiv Ir Ir pr0 z w)=
      ThinPartFermi.upperMetric z (ThinPartFermiCovering.realTangent z v)
        (ThinPartFermiCovering.realTangent z w))
    (sys : ℝ) (hsys0 : 0<sys)
    (hsys : ENNReal.ofReal sys≤ThinPartClosedLoops.c1Systole Γ0 h0 ha0)
local notation "μ0" => LocalMaximalityCurveDensityTransport.sourceVolume g0 Γ0 h0 e0
local notation "HN" => WPNativeBeltramiComplex.nativeNormedGroup C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys
variable (zbase : ℍ) (hpositive : globalSign pr0 zbase=1)
local notation "HV" => WPNativeBeltramiComplex.nativeNormedSpace C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys
local notation "K" => WPNativeBeltramiComplex.fields rho
local notation "WP" F => LocalMaximalityWPNorm.wpNorm μ0 (WPNativeLInfinityProjection.output C rho F)



local notation "J" => WPNativeReflectedBanach.inclusion C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys zbase hpositive

include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys hpositive in
theorem native_quadratic_recovery (F : K) (z : ℍ) : letI := HN;letI := HV;
    upperQuadratic Γ0 (J F) (z:ℂ)=pullback pr0 (WPNativeHarmonicPullback.fieldTensor rho hr F) z := by
  letI := HN
  letI := HV
  have h := WPNativeReflectedCoverCoefficient.nativeCoefficient_recovery C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys zbase hpositive F z
  change coefficient Γ0 (J F) z=WPNativeHarmonicPullback.fieldCoefficient rho hr pr0 F z at h
  rw [coefficient_quadratic] at h
  change conj (upperQuadratic Γ0 (J F) (z:ℂ))*((z.im^2:ℝ):ℂ)=
    conj (WPDiskHarmonicPullback.upstairsQuadratic (WPNativeHarmonicPullback.fieldTensor rho hr F) pr0 (z:ℂ))*((z.im^2:ℝ):ℂ) at h
  have hy : ((z.im^2:ℝ):ℂ)≠0 := by exact_mod_cast pow_ne_zero 2 (ne_of_gt z.im_pos)
  have hh := congrArg conj (mul_right_cancel₀ hy h)
  simp only [starRingEnd_self_apply] at hh
  rw [WPNativeHarmonicPullback.tensor_pullback_eq pr0 sm0 C rho hr hpos g0 hbase hg0 zbase hpositive] at hh
  exact hh

include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys hpositive in
theorem native_descent_fieldTensor (F : K) : letI := HN;letI := HV;
    descent pr0 sm0 Γ0 e0 ep0 C rho hr hpos g0 hbase hg0 zbase hpositive (J F)=
      WPNativeHarmonicPullback.fieldTensor rho hr F := by
  letI := HN
  letI := HV
  symm
  apply descent_unique pr0 sm0 Γ0 e0 ep0 C rho hr hpos g0 hbase hg0 zbase hpositive (J F)
  intro z
  exact (native_quadratic_recovery C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys zbase hpositive F z).symm
end NativeBound
end Bolza.WPNativeQuadraticDescent

run_cmd do
  for n in [
      ``Bolza.WPNativeQuadraticDescent.ratio_invariant,
      ``Bolza.WPNativeQuadraticDescent.ratio_transition,
      ``Bolza.WPNativeQuadraticDescent.ratio_inverse,
      ``Bolza.WPNativeQuadraticDescent.upper_chart_value,
      ``Bolza.WPNativeQuadraticDescent.upper_chart_target,
      ``Bolza.WPNativeQuadraticDescent.liftedValue,
      ``Bolza.WPNativeQuadraticDescent.liftPoint,
      ``Bolza.WPNativeQuadraticDescent.liftPoint_spec,
      ``Bolza.WPNativeQuadraticDescent.pointCoefficient,
      ``Bolza.WPNativeQuadraticDescent.liftedValue_independent,
      ``Bolza.WPNativeQuadraticDescent.pointCoefficient_in_lift,
      ``Bolza.WPNativeQuadraticDescent.pointCoefficient_overlap,
      ``Bolza.WPNativeQuadraticDescent.parameterValue,
      ``Bolza.WPNativeQuadraticDescent.inversePull,
      ``Bolza.WPNativeQuadraticDescent.inverse_maps_upper,
      ``Bolza.WPNativeQuadraticDescent.inversePull_holomorphic,
      ``Bolza.WPNativeQuadraticDescent.parameterValue_inversePull,
      ``Bolza.WPNativeQuadraticDescent.parameterValue_holomorphic,
      ``Bolza.WPNativeQuadraticDescent.coefficients,
      ``Bolza.WPNativeQuadraticDescent.extend_coefficients,
      ``Bolza.WPNativeQuadraticDescent.coefficients_holomorphic,
      ``Bolza.WPNativeQuadraticDescent.coefficients_covariance,
      ``Bolza.WPNativeQuadraticDescent.pointCoefficient_add,
      ``Bolza.WPNativeQuadraticDescent.pointCoefficient_smul,
      ``Bolza.WPNativeQuadraticDescent.primitive,
      ``Bolza.WPNativeQuadraticDescent.primitive_add,
      ``Bolza.WPNativeQuadraticDescent.primitive_smul,
      ``Bolza.WPNativeQuadraticDescent.descent,
      ``Bolza.WPNativeQuadraticDescent.regular_coefficient,
      ``Bolza.WPNativeQuadraticDescent.descent_coefficient,
      ``Bolza.WPNativeQuadraticDescent.descent_pullback,
      ``Bolza.WPNativeQuadraticDescent.pullback_injective,
      ``Bolza.WPNativeQuadraticDescent.descent_unique,
      ``Bolza.WPNativeQuadraticDescent.native_quadratic_recovery,
      ``Bolza.WPNativeQuadraticDescent.native_descent_fieldTensor] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

#print Bolza.WPNativeQuadraticDescent.ratio_invariant
#print axioms Bolza.WPNativeQuadraticDescent.ratio_invariant
#print Bolza.WPNativeQuadraticDescent.ratio_transition
#print axioms Bolza.WPNativeQuadraticDescent.ratio_transition
#print Bolza.WPNativeQuadraticDescent.ratio_inverse
#print axioms Bolza.WPNativeQuadraticDescent.ratio_inverse
#print Bolza.WPNativeQuadraticDescent.upper_chart_value
#print axioms Bolza.WPNativeQuadraticDescent.upper_chart_value
#print Bolza.WPNativeQuadraticDescent.upper_chart_target
#print axioms Bolza.WPNativeQuadraticDescent.upper_chart_target
#print Bolza.WPNativeQuadraticDescent.liftedValue
#print axioms Bolza.WPNativeQuadraticDescent.liftedValue
#print Bolza.WPNativeQuadraticDescent.liftPoint
#print axioms Bolza.WPNativeQuadraticDescent.liftPoint
#print Bolza.WPNativeQuadraticDescent.liftPoint_spec
#print axioms Bolza.WPNativeQuadraticDescent.liftPoint_spec
#print Bolza.WPNativeQuadraticDescent.pointCoefficient
#print axioms Bolza.WPNativeQuadraticDescent.pointCoefficient
#print Bolza.WPNativeQuadraticDescent.liftedValue_independent
#print axioms Bolza.WPNativeQuadraticDescent.liftedValue_independent
#print Bolza.WPNativeQuadraticDescent.pointCoefficient_in_lift
#print axioms Bolza.WPNativeQuadraticDescent.pointCoefficient_in_lift
#print Bolza.WPNativeQuadraticDescent.pointCoefficient_overlap
#print axioms Bolza.WPNativeQuadraticDescent.pointCoefficient_overlap
#print Bolza.WPNativeQuadraticDescent.parameterValue
#print axioms Bolza.WPNativeQuadraticDescent.parameterValue
#print Bolza.WPNativeQuadraticDescent.inversePull
#print axioms Bolza.WPNativeQuadraticDescent.inversePull
#print Bolza.WPNativeQuadraticDescent.inverse_maps_upper
#print axioms Bolza.WPNativeQuadraticDescent.inverse_maps_upper
#print Bolza.WPNativeQuadraticDescent.inversePull_holomorphic
#print axioms Bolza.WPNativeQuadraticDescent.inversePull_holomorphic
#print Bolza.WPNativeQuadraticDescent.parameterValue_inversePull
#print axioms Bolza.WPNativeQuadraticDescent.parameterValue_inversePull
#print Bolza.WPNativeQuadraticDescent.parameterValue_holomorphic
#print axioms Bolza.WPNativeQuadraticDescent.parameterValue_holomorphic
#print Bolza.WPNativeQuadraticDescent.coefficients
#print axioms Bolza.WPNativeQuadraticDescent.coefficients
#print Bolza.WPNativeQuadraticDescent.extend_coefficients
#print axioms Bolza.WPNativeQuadraticDescent.extend_coefficients
#print Bolza.WPNativeQuadraticDescent.coefficients_holomorphic
#print axioms Bolza.WPNativeQuadraticDescent.coefficients_holomorphic
#print Bolza.WPNativeQuadraticDescent.coefficients_covariance
#print axioms Bolza.WPNativeQuadraticDescent.coefficients_covariance
#print Bolza.WPNativeQuadraticDescent.pointCoefficient_add
#print axioms Bolza.WPNativeQuadraticDescent.pointCoefficient_add
#print Bolza.WPNativeQuadraticDescent.pointCoefficient_smul
#print axioms Bolza.WPNativeQuadraticDescent.pointCoefficient_smul
#print Bolza.WPNativeQuadraticDescent.primitive
#print axioms Bolza.WPNativeQuadraticDescent.primitive
#print Bolza.WPNativeQuadraticDescent.primitive_add
#print axioms Bolza.WPNativeQuadraticDescent.primitive_add
#print Bolza.WPNativeQuadraticDescent.primitive_smul
#print axioms Bolza.WPNativeQuadraticDescent.primitive_smul
#print Bolza.WPNativeQuadraticDescent.descent
#print axioms Bolza.WPNativeQuadraticDescent.descent
#print Bolza.WPNativeQuadraticDescent.regular_coefficient
#print axioms Bolza.WPNativeQuadraticDescent.regular_coefficient
#print Bolza.WPNativeQuadraticDescent.descent_coefficient
#print axioms Bolza.WPNativeQuadraticDescent.descent_coefficient
#print Bolza.WPNativeQuadraticDescent.descent_pullback
#print axioms Bolza.WPNativeQuadraticDescent.descent_pullback
#print Bolza.WPNativeQuadraticDescent.pullback_injective
#print axioms Bolza.WPNativeQuadraticDescent.pullback_injective
#print Bolza.WPNativeQuadraticDescent.descent_unique
#print axioms Bolza.WPNativeQuadraticDescent.descent_unique
#print Bolza.WPNativeQuadraticDescent.native_quadratic_recovery
#print axioms Bolza.WPNativeQuadraticDescent.native_quadratic_recovery
#print Bolza.WPNativeQuadraticDescent.native_descent_fieldTensor
#print axioms Bolza.WPNativeQuadraticDescent.native_descent_fieldTensor
