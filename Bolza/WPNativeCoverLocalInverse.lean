/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.WPNativeCoverOrientation
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace Bolza.WPNativeCoverLocalInverse
open Complex Set Topology Filter Bundle
open scoped Manifold ContDiff ComplexConjugate UpperHalfPlane
open GluedCurve CurveAtlas LocalConformalFrame
open WPNativeCoverDifferential WPNativeCoverCoordinates WPNativeCoverOrientation
local notation "Ir" => 𝓘(ℝ,ℂ)
local notation "P" => 𝓘(ℝ,ThinPartFermi.Plane)
def scalarEquiv (a : ℂ) (ha : a≠0) : ℂ≃L[ℂ]ℂ :=
  ContinuousLinearEquiv.smulLeft (R₁:=ℂ) (M₁:=ℂ) (Units.mk0 a ha)

theorem scalarEquiv_apply (a : ℂ) (ha : a≠0) (w : ℂ) : scalarEquiv a ha w=a*w := rfl

theorem scalarEquiv_linear (a : ℂ) (ha : a≠0) :
    (scalarEquiv a ha : ℂ→L[ℂ]ℂ)=ContinuousLinearMap.toSpanSingleton ℂ a := by
  ext w
  simp [scalarEquiv_apply,mul_comm]

section Coordinates
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  (f : X→Y) (e : OpenPartialHomeomorph X ℂ)
  (v : OpenPartialHomeomorph Y X) (d : OpenPartialHomeomorph Y ℂ)

def coordinatePartial : OpenPartialHomeomorph ℂ ℂ := (e.symm.trans v.symm).trans d

theorem coordinatePartial_source (w : ℂ) :
    w∈(coordinatePartial e v d).source ↔
      (w∈e.target ∧ e.symm w∈v.target) ∧ v.symm (e.symm w)∈d.source := Iff.rfl

theorem forward_eq (heq : EqOn f v.symm v.target) {w : ℂ}
    (hw : w∈(coordinatePartial e v d).source) :
    coordinatePartial e v d w=d (f (e.symm w)) := by
  change d (v.symm (e.symm w))=d (f (e.symm w))
  exact congrArg d (heq hw.1.2).symm

theorem inverse_eq (w : ℂ) :
    (coordinatePartial e v d).symm w=e (v (d.symm w)) := rfl

theorem coordinatePartial_mem (heq : EqOn f v.symm v.target) (x : X)
    (hx : x∈e.source) (hv : x∈v.target) (hd : f x∈d.source) :
    e x∈(coordinatePartial e v d).source := by
  change (e x∈e.target ∧ e.symm (e x)∈v.target) ∧ v.symm (e.symm (e x))∈d.source
  rw [e.left_inv hx,←heq hv]
  exact ⟨⟨e.map_source hx,hv⟩,hd⟩

theorem forward_hasFDerivAt (heq : EqOn f v.symm v.target) {w a : ℂ}
    (hw : w∈(coordinatePartial e v d).source)
    (hf : HasFDerivAt (fun u=>d (f (e.symm u))) (ContinuousLinearMap.toSpanSingleton ℂ a) w) :
    HasFDerivAt (coordinatePartial e v d) (ContinuousLinearMap.toSpanSingleton ℂ a) w := by
  apply hf.congr_of_eventuallyEq
  filter_upwards [(coordinatePartial e v d).open_source.mem_nhds hw] with u hu
  exact forward_eq f e v d heq hu

theorem inverse_hasFDerivAt (heq : EqOn f v.symm v.target) {y a : ℂ} (ha : a≠0)
    (hy : y∈(coordinatePartial e v d).target)
    (hf : HasFDerivAt (fun u=>d (f (e.symm u))) (ContinuousLinearMap.toSpanSingleton ℂ a)
      ((coordinatePartial e v d).symm y)) :
    HasFDerivAt (coordinatePartial e v d).symm
      ((scalarEquiv a ha).symm : ℂ→L[ℂ]ℂ) y := by
  apply (coordinatePartial e v d).hasFDerivAt_symm hy
  rw [scalarEquiv_linear]
  exact forward_hasFDerivAt f e v d heq ((coordinatePartial e v d).map_target hy) hf
end Coordinates

section Actual
variable (pr0 : ℍ→Space)
  (sm0 : letI := LocalMaximalityCurveModelVolume.baseMetric
    letI := ThinPartRealModel.chartedSpace Space
    IsLocalDiffeomorph Ir P ω pr0)

/-- Freeze the SAME inverse chosen by the supplied REAL-plane local diffeomorphism
before any model change. Its underlying point map and genuine open sets are kept. -/
def inverseHomeomorph (zc : ℍ) : OpenPartialHomeomorph Space ℍ :=
  letI := LocalMaximalityCurveModelVolume.baseMetric
  letI := ThinPartRealModel.chartedSpace Space
  (sm0 zc).localInverse.toOpenPartialHomeomorph

theorem inverseHomeomorph_eq (zc : ℍ) :
    letI := LocalMaximalityCurveModelVolume.baseMetric
    letI := ThinPartRealModel.chartedSpace Space
    (inverseHomeomorph pr0 sm0 zc : Space→ℍ)=(sm0 zc).localInverse := rfl

theorem inverse_source_mem (zc : ℍ) : pr0 zc∈(inverseHomeomorph pr0 sm0 zc).source := by
  letI := LocalMaximalityCurveModelVolume.baseMetric
  letI := ThinPartRealModel.chartedSpace Space
  exact (sm0 zc).localInverse_mem_source

theorem inverse_target_mem (zc : ℍ) : zc∈(inverseHomeomorph pr0 sm0 zc).target := by
  letI := LocalMaximalityCurveModelVolume.baseMetric
  letI := ThinPartRealModel.chartedSpace Space
  exact (sm0 zc).localInverse_mem_target

theorem inverse_right (zc : ℍ) (p : Space)
    (hp : p∈(inverseHomeomorph pr0 sm0 zc).source) :
    pr0 (inverseHomeomorph pr0 sm0 zc p)=p := by
  letI := LocalMaximalityCurveModelVolume.baseMetric
  letI := ThinPartRealModel.chartedSpace Space
  exact (sm0 zc).localInverse_right_inv hp

theorem inverse_left (zc z : ℍ) (hz : z∈(inverseHomeomorph pr0 sm0 zc).target) :
    inverseHomeomorph pr0 sm0 zc (pr0 z)=z := by
  letI := LocalMaximalityCurveModelVolume.baseMetric
  letI := ThinPartRealModel.chartedSpace Space
  exact (sm0 zc).localInverse_left_inv hz

theorem actual_forward_eq (zc : ℍ) :
    EqOn pr0 (inverseHomeomorph pr0 sm0 zc).symm (inverseHomeomorph pr0 sm0 zc).target := by
  intro z hz
  have h := inverse_right pr0 sm0 zc ((inverseHomeomorph pr0 sm0 zc).symm z)
    ((inverseHomeomorph pr0 sm0 zc).map_target hz)
  rw [(inverseHomeomorph pr0 sm0 zc).right_inv hz] at h
  exact h

/-- The same inverse is REAL analytic in the original complex-coordinate atlas;
only the proved identity model change is composed. No new inverse is selected. -/
theorem inverse_real_analytic (zc : ℍ) (p : Space)
    (hp : p∈(inverseHomeomorph pr0 sm0 zc).source) :
    ContMDiffAt Ir Ir ω (inverseHomeomorph pr0 sm0 zc) p := by
  letI := LocalMaximalityCurveModelVolume.baseMetric
  letI := ThinPartRealModel.chartedSpace Space
  letI : IsManifold P ω Space := ThinPartRealModel.analytic_manifold
  have h : ContMDiffAt P Ir ω (inverseHomeomorph pr0 sm0 zc) p :=
    (sm0 zc).contMDiffOn_localInverse.contMDiffAt
      ((inverseHomeomorph pr0 sm0 zc).open_source.mem_nhds hp)
  exact h.comp p (ThinPartRealModel.identity_to_real (M:=Space) p)

/-- Actual forward coordinate partial homeomorphism, with the chosen REAL
inverse as its inverse, restricted by BOTH genuine charts. -/
def coordinateHomeomorph (zc : ℍ) (i : Bool) (k : Kind) : OpenPartialHomeomorph ℂ ℂ :=
  coordinatePartial (chartAt ℂ zc) (inverseHomeomorph pr0 sm0 zc) (chart i k)

theorem coordinate_forward_eq (zc : ℍ) (i : Bool) (k : Kind) (w : ℂ)
    (hw : w∈(coordinateHomeomorph pr0 sm0 zc i k).source) :
    coordinateHomeomorph pr0 sm0 zc i k w=coordinateMap pr0 i k zc w :=
  forward_eq pr0 (chartAt ℂ zc) (inverseHomeomorph pr0 sm0 zc) (chart i k)
    (actual_forward_eq pr0 sm0 zc) hw

theorem coordinate_inverse_eq (zc : ℍ) (i : Bool) (k : Kind) (w : ℂ) :
    (coordinateHomeomorph pr0 sm0 zc i k).symm w=
      (chartAt ℂ zc) (inverseHomeomorph pr0 sm0 zc ((chart i k).symm w)) := rfl

theorem coordinate_source_mem (zc : ℍ) (i : Bool) (k : Kind)
    (hp : pr0 zc∈(chart i k).source) :
    (zc:ℂ)∈(coordinateHomeomorph pr0 sm0 zc i k).source :=
  coordinatePartial_mem pr0 (chartAt ℂ zc) (inverseHomeomorph pr0 sm0 zc) (chart i k)
    (actual_forward_eq pr0 sm0 zc) zc (mem_chart_source ℂ zc)
    (inverse_target_mem pr0 sm0 zc) hp

theorem coordinate_target_mem (zc : ℍ) (i : Bool) (k : Kind)
    (hp : pr0 zc∈(chart i k).source) :
    (chart i k) (pr0 zc)∈(coordinateHomeomorph pr0 sm0 zc i k).target := by
  have hs := coordinate_source_mem pr0 sm0 zc i k hp
  have he := coordinate_forward_eq pr0 sm0 zc i k (zc:ℂ) hs
  have hm := (coordinateHomeomorph pr0 sm0 zc i k).map_source hs
  rw [he] at hm
  have hx : (chartAt ℂ zc).symm (zc:ℂ)=zc :=
    (chartAt ℂ zc).left_inv (mem_chart_source ℂ zc)
  simpa only [coordinateMap,expression,hx] using hm

theorem coordinate_source_field (zc : ℍ) (i : Bool) (k : Kind) (w : ℂ)
    (hw : w∈(coordinateHomeomorph pr0 sm0 zc i k).source) :
    pr0 ((chartAt ℂ zc).symm w)∈(chart i k).source := by
  have h := (coordinatePartial_source (chartAt ℂ zc) (inverseHomeomorph pr0 sm0 zc)
    (chart i k) w).mp hw
  have he := actual_forward_eq pr0 sm0 zc h.1.2
  exact he.symm ▸ h.2

variable (C : MeasurableFrame.Cover) (rho : ∀ i k,FrameRegularity.Patch i k→ℝ)
  (hr : FrameChange.Compatible rho) (hpos : ∀ i k p,0<rho i k p)
  (g0 : RiemannianBundle (fun p : Space=>TangentSpace Ir p))
  (hbase : ∀ p v w,g0.g.inner p v w=FrameChange.assembledMetric C rho p v w)
  (hg0 : ∀ (z : ℍ) (v w : TangentSpace Ir z),g0.g.inner (pr0 z)
    (mfderiv Ir Ir pr0 z v) (mfderiv Ir Ir pr0 z w)=
    ThinPartFermi.upperMetric z (ThinPartFermiCovering.realTangent z v)
      (ThinPartFermiCovering.realTangent z w))
  (zbase : ℍ) (hpositive : globalSign pr0 zbase=1)

include hr hpos hbase hg0 hpositive in
theorem coordinate_forward_hasFDerivAt (zc : ℍ) (i : Bool) (k : Kind) (w : ℂ)
    (hw : w∈(coordinateHomeomorph pr0 sm0 zc i k).source) :
    HasFDerivAt (coordinateHomeomorph pr0 sm0 zc i k)
      (complexDerivative (coordinateDifferential pr0 i k ((chartAt ℂ zc).symm w)
        (coordinate_source_field pr0 sm0 zc i k w hw))) w := by
  have hs := (coordinatePartial_source (chartAt ℂ zc) (inverseHomeomorph pr0 sm0 zc)
    (chart i k) w).mp hw
  have hd := actual_positive_hasFDerivAt pr0 sm0 C rho hr hpos g0 hbase hg0
    zbase hpositive i k zc ((chartAt ℂ zc).symm w) (coordinate_source_field pr0 sm0 zc i k w hw)
  have hz : (((chartAt ℂ zc).symm w : ℍ):ℂ)=w := (chartAt ℂ zc).right_inv hs.1.1
  rw [hz] at hd
  exact forward_hasFDerivAt pr0 (chartAt ℂ zc) (inverseHomeomorph pr0 sm0 zc) (chart i k)
    (actual_forward_eq pr0 sm0 zc) hw hd

include hr hpos hbase hg0 hpositive in
theorem coordinate_inverse_hasFDerivAt (zc : ℍ) (i : Bool) (k : Kind) (y : ℂ)
    (hy : y∈(coordinateHomeomorph pr0 sm0 zc i k).target) :
    let w := (coordinateHomeomorph pr0 sm0 zc i k).symm y
    let z := (chartAt ℂ zc).symm w
    let hp := coordinate_source_field pr0 sm0 zc i k w
      ((coordinateHomeomorph pr0 sm0 zc i k).map_target hy)
    HasFDerivAt (coordinateHomeomorph pr0 sm0 zc i k).symm
      ((scalarEquiv (coordinateDifferential pr0 i k z hp 1)
        (actual_first_nonzero pr0 C rho hr hpos g0 hbase hg0 hp)).symm : ℂ→L[ℂ]ℂ) y := by
  apply (coordinateHomeomorph pr0 sm0 zc i k).hasFDerivAt_symm hy
  rw [scalarEquiv_linear]
  exact coordinate_forward_hasFDerivAt pr0 sm0 C rho hr hpos g0 hbase hg0 zbase hpositive
    zc i k _ ((coordinateHomeomorph pr0 sm0 zc i k).map_target hy)

include hr hpos hbase hg0 hpositive in
theorem coordinate_biholomorphic (zc : ℍ) (i : Bool) (k : Kind) :
    DifferentiableOn ℂ (coordinateHomeomorph pr0 sm0 zc i k)
      (coordinateHomeomorph pr0 sm0 zc i k).source ∧
    DifferentiableOn ℂ (coordinateHomeomorph pr0 sm0 zc i k).symm
      (coordinateHomeomorph pr0 sm0 zc i k).target := by
  constructor
  · intro w hw
    exact (coordinate_forward_hasFDerivAt pr0 sm0 C rho hr hpos g0 hbase hg0 zbase hpositive
      zc i k w hw).differentiableAt.differentiableWithinAt
  · intro y hy
    exact (coordinate_inverse_hasFDerivAt pr0 sm0 C rho hr hpos g0 hbase hg0 zbase hpositive
      zc i k y hy).differentiableAt.differentiableWithinAt
end Actual
end Bolza.WPNativeCoverLocalInverse

run_cmd do
  for n in [
      ``Bolza.WPNativeCoverLocalInverse.scalarEquiv,
      ``Bolza.WPNativeCoverLocalInverse.scalarEquiv_apply,
      ``Bolza.WPNativeCoverLocalInverse.scalarEquiv_linear,
      ``Bolza.WPNativeCoverLocalInverse.coordinatePartial,
      ``Bolza.WPNativeCoverLocalInverse.coordinatePartial_source,
      ``Bolza.WPNativeCoverLocalInverse.forward_eq,
      ``Bolza.WPNativeCoverLocalInverse.inverse_eq,
      ``Bolza.WPNativeCoverLocalInverse.coordinatePartial_mem,
      ``Bolza.WPNativeCoverLocalInverse.forward_hasFDerivAt,
      ``Bolza.WPNativeCoverLocalInverse.inverse_hasFDerivAt,
      ``Bolza.WPNativeCoverLocalInverse.inverseHomeomorph,
      ``Bolza.WPNativeCoverLocalInverse.inverseHomeomorph_eq,
      ``Bolza.WPNativeCoverLocalInverse.inverse_source_mem,
      ``Bolza.WPNativeCoverLocalInverse.inverse_target_mem,
      ``Bolza.WPNativeCoverLocalInverse.inverse_right,
      ``Bolza.WPNativeCoverLocalInverse.inverse_left,
      ``Bolza.WPNativeCoverLocalInverse.actual_forward_eq,
      ``Bolza.WPNativeCoverLocalInverse.inverse_real_analytic,
      ``Bolza.WPNativeCoverLocalInverse.coordinateHomeomorph,
      ``Bolza.WPNativeCoverLocalInverse.coordinate_forward_eq,
      ``Bolza.WPNativeCoverLocalInverse.coordinate_inverse_eq,
      ``Bolza.WPNativeCoverLocalInverse.coordinate_source_mem,
      ``Bolza.WPNativeCoverLocalInverse.coordinate_target_mem,
      ``Bolza.WPNativeCoverLocalInverse.coordinate_source_field,
      ``Bolza.WPNativeCoverLocalInverse.coordinate_forward_hasFDerivAt,
      ``Bolza.WPNativeCoverLocalInverse.coordinate_inverse_hasFDerivAt,
      ``Bolza.WPNativeCoverLocalInverse.coordinate_biholomorphic] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

#print Bolza.WPNativeCoverLocalInverse.scalarEquiv
#print axioms Bolza.WPNativeCoverLocalInverse.scalarEquiv
#print Bolza.WPNativeCoverLocalInverse.scalarEquiv_apply
#print axioms Bolza.WPNativeCoverLocalInverse.scalarEquiv_apply
#print Bolza.WPNativeCoverLocalInverse.scalarEquiv_linear
#print axioms Bolza.WPNativeCoverLocalInverse.scalarEquiv_linear
#print Bolza.WPNativeCoverLocalInverse.coordinatePartial
#print axioms Bolza.WPNativeCoverLocalInverse.coordinatePartial
#print Bolza.WPNativeCoverLocalInverse.coordinatePartial_source
#print axioms Bolza.WPNativeCoverLocalInverse.coordinatePartial_source
#print Bolza.WPNativeCoverLocalInverse.forward_eq
#print axioms Bolza.WPNativeCoverLocalInverse.forward_eq
#print Bolza.WPNativeCoverLocalInverse.inverse_eq
#print axioms Bolza.WPNativeCoverLocalInverse.inverse_eq
#print Bolza.WPNativeCoverLocalInverse.coordinatePartial_mem
#print axioms Bolza.WPNativeCoverLocalInverse.coordinatePartial_mem
#print Bolza.WPNativeCoverLocalInverse.forward_hasFDerivAt
#print axioms Bolza.WPNativeCoverLocalInverse.forward_hasFDerivAt
#print Bolza.WPNativeCoverLocalInverse.inverse_hasFDerivAt
#print axioms Bolza.WPNativeCoverLocalInverse.inverse_hasFDerivAt
#print Bolza.WPNativeCoverLocalInverse.inverseHomeomorph
#print axioms Bolza.WPNativeCoverLocalInverse.inverseHomeomorph
#print Bolza.WPNativeCoverLocalInverse.inverseHomeomorph_eq
#print axioms Bolza.WPNativeCoverLocalInverse.inverseHomeomorph_eq
#print Bolza.WPNativeCoverLocalInverse.inverse_source_mem
#print axioms Bolza.WPNativeCoverLocalInverse.inverse_source_mem
#print Bolza.WPNativeCoverLocalInverse.inverse_target_mem
#print axioms Bolza.WPNativeCoverLocalInverse.inverse_target_mem
#print Bolza.WPNativeCoverLocalInverse.inverse_right
#print axioms Bolza.WPNativeCoverLocalInverse.inverse_right
#print Bolza.WPNativeCoverLocalInverse.inverse_left
#print axioms Bolza.WPNativeCoverLocalInverse.inverse_left
#print Bolza.WPNativeCoverLocalInverse.actual_forward_eq
#print axioms Bolza.WPNativeCoverLocalInverse.actual_forward_eq
#print Bolza.WPNativeCoverLocalInverse.inverse_real_analytic
#print axioms Bolza.WPNativeCoverLocalInverse.inverse_real_analytic
#print Bolza.WPNativeCoverLocalInverse.coordinateHomeomorph
#print axioms Bolza.WPNativeCoverLocalInverse.coordinateHomeomorph
#print Bolza.WPNativeCoverLocalInverse.coordinate_forward_eq
#print axioms Bolza.WPNativeCoverLocalInverse.coordinate_forward_eq
#print Bolza.WPNativeCoverLocalInverse.coordinate_inverse_eq
#print axioms Bolza.WPNativeCoverLocalInverse.coordinate_inverse_eq
#print Bolza.WPNativeCoverLocalInverse.coordinate_source_mem
#print axioms Bolza.WPNativeCoverLocalInverse.coordinate_source_mem
#print Bolza.WPNativeCoverLocalInverse.coordinate_target_mem
#print axioms Bolza.WPNativeCoverLocalInverse.coordinate_target_mem
#print Bolza.WPNativeCoverLocalInverse.coordinate_source_field
#print axioms Bolza.WPNativeCoverLocalInverse.coordinate_source_field
#print Bolza.WPNativeCoverLocalInverse.coordinate_forward_hasFDerivAt
#print axioms Bolza.WPNativeCoverLocalInverse.coordinate_forward_hasFDerivAt
#print Bolza.WPNativeCoverLocalInverse.coordinate_inverse_hasFDerivAt
#print axioms Bolza.WPNativeCoverLocalInverse.coordinate_inverse_hasFDerivAt
#print Bolza.WPNativeCoverLocalInverse.coordinate_biholomorphic
#print axioms Bolza.WPNativeCoverLocalInverse.coordinate_biholomorphic
