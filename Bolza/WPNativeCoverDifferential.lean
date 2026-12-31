/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.WPNativeQuadraticPairing
public import Mathlib.Analysis.Complex.Conformal
public import Mathlib.Analysis.InnerProductSpace.ConformalLinearMap
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace Bolza.WPNativeCoverDifferential
open Complex Metric Set Topology Filter Bundle MeasureTheory
open scoped ContDiff Manifold ComplexConjugate UpperHalfPlane ENNReal
open GluedCurve CurveAtlas LocalConformalFrame
local notation "Ir" => 𝓘(ℝ,ℂ)
local notation "P" => 𝓘(ℝ,ThinPartFermi.Plane)

theorem conformal_of_inner (T : ℂ →L[ℝ] ℂ) (a : ℝ) (ha : 0<a)
    (h : ∀ u v,inner ℝ (T u) (T v)=a*inner ℝ u v) : IsConformalMap T :=
  (isConformalMap_iff T).mpr ⟨a,ha,h⟩

theorem whole_alternative (T : ℂ →L[ℝ] ℂ) (h : IsConformalMap T) :
    (∀ w,T w=T 1*w) ∨ (∀ w,T w=T 1*conj w) := by
  rcases h.is_complex_or_conj_linear with ⟨L,hL⟩ | ⟨L,hL⟩
  · left
    intro w
    rw [← hL]
    change L w=L 1*w
    simpa only [smul_eq_mul,mul_one,one_mul,mul_comm] using L.map_smul w (1:ℂ)
  · right
    intro w
    have hw := congrArg (fun f : ℂ →L[ℝ] ℂ => f (conj w)) hL
    have h1 := congrArg (fun f : ℂ →L[ℝ] ℂ => f 1) hL
    change L (conj w)=T (conj (conj w)) at hw
    rw [Complex.conj_conj] at hw
    change L 1=T (conj 1) at h1
    simp only [map_one] at h1
    calc
      T w=L (conj w) := hw.symm
      _ = L 1*conj w := by
        simpa only [smul_eq_mul,mul_one,one_mul,mul_comm] using L.map_smul (conj w) (1:ℂ)
      _ = T 1*conj w := by rw [h1]

theorem first_nonzero (T : ℂ →L[ℝ] ℂ) (a : ℝ) (ha : 0<a)
    (h : ∀ u v,inner ℝ (T u) (T v)=a*inner ℝ u v) : T 1≠0 := by
  intro hz
  have hh := h 1 1
  rw [hz,inner_zero_left] at hh
  have : (0:ℝ)=a := by simpa using hh
  exact ha.ne' this.symm

theorem basis_alternative (T : ℂ →L[ℝ] ℂ) (h : IsConformalMap T) :
    T I=I*T 1 ∨ T I= -I*T 1 := by
  rcases whole_alternative T h with h | h
  · exact Or.inl (by simpa only [mul_comm] using h I)
  · exact Or.inr (by simpa only [Complex.conj_I,mul_comm] using h I)

theorem real_inner_coordinates (u v : ℂ) : inner ℝ u v=u.re*v.re+u.im*v.im := by
  simp [real_inner_eq_re_inner ℂ,mul_comm]

theorem scaled_norm_sq (T : ℂ →L[ℝ] ℂ) (a : ℝ)
    (h : ∀ u v,inner ℝ (T u) (T v)=a*inner ℝ u v) (w : ℂ) : ‖T w‖^2=a*‖w‖^2 := by
  simpa only [real_inner_self_eq_norm_sq] using h w w

theorem scaled_norm (T : ℂ →L[ℝ] ℂ) (a : ℝ) (ha : 0<a)
    (h : ∀ u v,inner ℝ (T u) (T v)=a*inner ℝ u v) (w : ℂ) : ‖T w‖=Real.sqrt a*‖w‖ := by
  have hh := congrArg Real.sqrt (scaled_norm_sq T a h w)
  simpa only [Real.sqrt_mul ha.le,Real.sqrt_sq (norm_nonneg _)] using hh

theorem divide_metric (r y A B : ℝ) (hr : r≠0) (h : r*A=B/y^2) :
    A=(1/(r*y^2))*B := by
  calc
    A=(B/y^2)/r := (eq_div_iff hr).mpr (by simpa only [mul_comm] using h)
    _ = B/(r*y^2) := by rw [div_div,mul_comm (y^2) r]
    _ = (1/(r*y^2))*B := by rw [one_div,div_eq_mul_inv,mul_comm]

theorem scale_pos (r y : ℝ) (hr : 0<r) (hy : 0<y) : 0<1/(r*y^2) :=
  one_div_pos.mpr (mul_pos hr (pow_pos hy 2))

section Actual
variable (pr0 : ℍ → Space)
/-- The actual two chart differentials, with the actual upper-half-plane tangent inverse. -/
def coordinateDifferential (i : Bool) (k : Kind) (z : ℍ)
    (hp : pr0 z∈(chart i k).source) : ℂ →L[ℝ] ℂ :=
  (coordinates i k (pr0 z) hp).toContinuousLinearMap.comp
    ((mfderiv Ir Ir pr0 z).comp
      (ThinPartFermiCovering.complexTangent z).symm.toContinuousLinearMap)

theorem coordinateDifferential_apply (i : Bool) (k : Kind) (z : ℍ)
    (hp : pr0 z∈(chart i k).source) (u : ℂ) :
    coordinateDifferential pr0 i k z hp u=
      coordinates i k (pr0 z) hp (mfderiv Ir Ir pr0 z
        ((ThinPartFermiCovering.complexTangent z).symm u)) := rfl

theorem coordinateDifferential_mfderiv (i : Bool) (k : Kind) (z : ℍ)
    (hp : pr0 z∈(chart i k).source) (u : ℂ) :
    coordinateDifferential pr0 i k z hp u=
      mfderiv Ir Ir (chart i k) (pr0 z) (mfderiv Ir Ir pr0 z
        ((ThinPartFermiCovering.complexTangent z).symm u)) := rfl

theorem realTangent_inverse (z : ℍ) (u : ℂ) :
    ThinPartFermiCovering.realTangent z ((ThinPartFermiCovering.complexTangent z).symm u)=
      Complex.equivRealProdCLM u := by
  change Complex.equivRealProdCLM ((ThinPartFermiCovering.complexTangent z)
    ((ThinPartFermiCovering.complexTangent z).symm u))=Complex.equivRealProdCLM u
  rw [ContinuousLinearEquiv.apply_symm_apply]

/-- Squared conformal scale, not the norm scale. -/
def metricScale (rho : ∀ i k,FrameRegularity.Patch i k → ℝ)
    (i : Bool) (k : Kind) (z : ℍ) (hp : pr0 z∈(chart i k).source) : ℝ :=
  1/(rho i k ⟨pr0 z,hp⟩*z.im^2)

variable (C : MeasurableFrame.Cover) (rho : ∀ i k,FrameRegularity.Patch i k → ℝ)
    (hr : FrameChange.Compatible rho) (hpos : ∀ i k p,0<rho i k p)
    (g0 : RiemannianBundle (fun p : Space => TangentSpace Ir p))
    (hbase : ∀ p v w,g0.g.inner p v w=FrameChange.assembledMetric C rho p v w)
    (hg0 : ∀ (z : ℍ) (v w : TangentSpace Ir z),g0.g.inner (pr0 z)
      (mfderiv Ir Ir pr0 z v) (mfderiv Ir Ir pr0 z w)=
      ThinPartFermi.upperMetric z (ThinPartFermiCovering.realTangent z v)
        (ThinPartFermiCovering.realTangent z w))
    {i : Bool} {k : Kind} {z : ℍ} (hp : pr0 z∈(chart i k).source)
local notation "T" => coordinateDifferential pr0 i k z hp
local notation "a0" => metricScale pr0 rho i k z hp

include hr hbase hg0 in
theorem metric_identity (u v : ℂ) :
    rho i k ⟨pr0 z,hp⟩*inner ℝ (T u) (T v)=inner ℝ u v/z.im^2 := by
  have h := hg0 z ((ThinPartFermiCovering.complexTangent z).symm u)
    ((ThinPartFermiCovering.complexTangent z).symm v)
  rw [hbase,FrameChange.assembledMetric_in_chart C rho hr i k (pr0 z) hp,
    LocalConformalFrame.metric_apply,realTangent_inverse,realTangent_inverse] at h
  change rho i k ⟨pr0 z,hp⟩*inner ℝ (T u) (T v)=
    (u.re*v.re+u.im*v.im)/z.im^2 at h
  rw [← real_inner_coordinates] at h
  exact h

include hpos in
theorem metricScale_pos : 0<a0 :=
  scale_pos _ _ (hpos i k ⟨pr0 z,hp⟩) z.im_pos

include hr hpos hbase hg0 in
theorem inner_identity (u v : ℂ) : inner ℝ (T u) (T v)=a0*inner ℝ u v :=
  divide_metric _ _ _ _ (ne_of_gt (hpos i k ⟨pr0 z,hp⟩))
    (metric_identity pr0 C rho hr g0 hbase hg0 hp u v)

include hr hpos hbase hg0 in
theorem norm_sq_identity (u : ℂ) : ‖T u‖^2=a0*‖u‖^2 :=
  scaled_norm_sq T a0 (inner_identity pr0 C rho hr hpos g0 hbase hg0 hp) u

include hr hpos hbase hg0 in
theorem norm_identity (u : ℂ) : ‖T u‖=Real.sqrt a0*‖u‖ :=
  scaled_norm T a0 (metricScale_pos pr0 rho hpos hp)
    (inner_identity pr0 C rho hr hpos g0 hbase hg0 hp) u

include hr hpos hbase hg0 in
theorem actual_conformal : IsConformalMap T :=
  conformal_of_inner T a0 (metricScale_pos pr0 rho hpos hp)
    (inner_identity pr0 C rho hr hpos g0 hbase hg0 hp)

include hr hpos hbase hg0 in
theorem actual_first_nonzero : T 1≠0 :=
  first_nonzero T a0 (metricScale_pos pr0 rho hpos hp)
    (inner_identity pr0 C rho hr hpos g0 hbase hg0 hp)

include hr hpos hbase hg0 in
theorem actual_basis_gram : inner ℝ (T 1) (T 1)=a0 ∧
    inner ℝ (T I) (T I)=a0 ∧ inner ℝ (T 1) (T I)=0 := by
  have h := inner_identity pr0 C rho hr hpos g0 hbase hg0 hp
  constructor
  · simpa using h 1 1
  constructor
  · simpa using h I I
  · simpa using h 1 I

include hr hpos hbase hg0 in
theorem actual_basis_alternative : T I=I*T 1 ∨ T I= -I*T 1 :=
  basis_alternative T (actual_conformal pr0 C rho hr hpos g0 hbase hg0 hp)

include hr hpos hbase hg0 in
theorem actual_whole_alternative : (∀ w,T w=T 1*w) ∨ (∀ w,T w=T 1*conj w) :=
  whole_alternative T (actual_conformal pr0 C rho hr hpos g0 hbase hg0 hp)

include hr hpos hbase hg0 in
theorem actual_bundled_alternative :
    (∃ L : ℂ →L[ℂ] ℂ,L.restrictScalars ℝ=T) ∨
    (∃ L : ℂ →L[ℂ] ℂ,L.restrictScalars ℝ=T ∘L ↑Complex.conjCLE) :=
  (actual_conformal pr0 C rho hr hpos g0 hbase hg0 hp).is_complex_or_conj_linear
end Actual
end Bolza.WPNativeCoverDifferential

run_cmd do
  for n in [
      ``Bolza.WPNativeCoverDifferential.conformal_of_inner,
      ``Bolza.WPNativeCoverDifferential.whole_alternative,
      ``Bolza.WPNativeCoverDifferential.first_nonzero,
      ``Bolza.WPNativeCoverDifferential.basis_alternative,
      ``Bolza.WPNativeCoverDifferential.real_inner_coordinates,
      ``Bolza.WPNativeCoverDifferential.scaled_norm_sq,
      ``Bolza.WPNativeCoverDifferential.scaled_norm,
      ``Bolza.WPNativeCoverDifferential.divide_metric,
      ``Bolza.WPNativeCoverDifferential.scale_pos,
      ``Bolza.WPNativeCoverDifferential.coordinateDifferential,
      ``Bolza.WPNativeCoverDifferential.coordinateDifferential_apply,
      ``Bolza.WPNativeCoverDifferential.coordinateDifferential_mfderiv,
      ``Bolza.WPNativeCoverDifferential.realTangent_inverse,
      ``Bolza.WPNativeCoverDifferential.metricScale,
      ``Bolza.WPNativeCoverDifferential.metric_identity,
      ``Bolza.WPNativeCoverDifferential.metricScale_pos,
      ``Bolza.WPNativeCoverDifferential.inner_identity,
      ``Bolza.WPNativeCoverDifferential.norm_sq_identity,
      ``Bolza.WPNativeCoverDifferential.norm_identity,
      ``Bolza.WPNativeCoverDifferential.actual_conformal,
      ``Bolza.WPNativeCoverDifferential.actual_first_nonzero,
      ``Bolza.WPNativeCoverDifferential.actual_basis_gram,
      ``Bolza.WPNativeCoverDifferential.actual_basis_alternative,
      ``Bolza.WPNativeCoverDifferential.actual_whole_alternative,
      ``Bolza.WPNativeCoverDifferential.actual_bundled_alternative] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

#print Bolza.WPNativeCoverDifferential.conformal_of_inner
#print axioms Bolza.WPNativeCoverDifferential.conformal_of_inner
#print Bolza.WPNativeCoverDifferential.whole_alternative
#print axioms Bolza.WPNativeCoverDifferential.whole_alternative
#print Bolza.WPNativeCoverDifferential.first_nonzero
#print axioms Bolza.WPNativeCoverDifferential.first_nonzero
#print Bolza.WPNativeCoverDifferential.basis_alternative
#print axioms Bolza.WPNativeCoverDifferential.basis_alternative
#print Bolza.WPNativeCoverDifferential.real_inner_coordinates
#print axioms Bolza.WPNativeCoverDifferential.real_inner_coordinates
#print Bolza.WPNativeCoverDifferential.scaled_norm_sq
#print axioms Bolza.WPNativeCoverDifferential.scaled_norm_sq
#print Bolza.WPNativeCoverDifferential.scaled_norm
#print axioms Bolza.WPNativeCoverDifferential.scaled_norm
#print Bolza.WPNativeCoverDifferential.divide_metric
#print axioms Bolza.WPNativeCoverDifferential.divide_metric
#print Bolza.WPNativeCoverDifferential.scale_pos
#print axioms Bolza.WPNativeCoverDifferential.scale_pos
#print Bolza.WPNativeCoverDifferential.coordinateDifferential
#print axioms Bolza.WPNativeCoverDifferential.coordinateDifferential
#print Bolza.WPNativeCoverDifferential.coordinateDifferential_apply
#print axioms Bolza.WPNativeCoverDifferential.coordinateDifferential_apply
#print Bolza.WPNativeCoverDifferential.coordinateDifferential_mfderiv
#print axioms Bolza.WPNativeCoverDifferential.coordinateDifferential_mfderiv
#print Bolza.WPNativeCoverDifferential.realTangent_inverse
#print axioms Bolza.WPNativeCoverDifferential.realTangent_inverse
#print Bolza.WPNativeCoverDifferential.metricScale
#print axioms Bolza.WPNativeCoverDifferential.metricScale
#print Bolza.WPNativeCoverDifferential.metric_identity
#print axioms Bolza.WPNativeCoverDifferential.metric_identity
#print Bolza.WPNativeCoverDifferential.metricScale_pos
#print axioms Bolza.WPNativeCoverDifferential.metricScale_pos
#print Bolza.WPNativeCoverDifferential.inner_identity
#print axioms Bolza.WPNativeCoverDifferential.inner_identity
#print Bolza.WPNativeCoverDifferential.norm_sq_identity
#print axioms Bolza.WPNativeCoverDifferential.norm_sq_identity
#print Bolza.WPNativeCoverDifferential.norm_identity
#print axioms Bolza.WPNativeCoverDifferential.norm_identity
#print Bolza.WPNativeCoverDifferential.actual_conformal
#print axioms Bolza.WPNativeCoverDifferential.actual_conformal
#print Bolza.WPNativeCoverDifferential.actual_first_nonzero
#print axioms Bolza.WPNativeCoverDifferential.actual_first_nonzero
#print Bolza.WPNativeCoverDifferential.actual_basis_gram
#print axioms Bolza.WPNativeCoverDifferential.actual_basis_gram
#print Bolza.WPNativeCoverDifferential.actual_basis_alternative
#print axioms Bolza.WPNativeCoverDifferential.actual_basis_alternative
#print Bolza.WPNativeCoverDifferential.actual_whole_alternative
#print axioms Bolza.WPNativeCoverDifferential.actual_whole_alternative
#print Bolza.WPNativeCoverDifferential.actual_bundled_alternative
#print axioms Bolza.WPNativeCoverDifferential.actual_bundled_alternative
