/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.WPNativeCoverDifferential
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace Bolza.WPNativeCoverCoordinates
open Complex Set Topology Filter
open scoped Manifold ContDiff ComplexConjugate UpperHalfPlane
open GluedCurve CurveAtlas LocalConformalFrame
local notation "Ir" => 𝓘(ℝ,ℂ)
local notation "P" => 𝓘(ℝ,ThinPartFermi.Plane)
section Generic
variable {X M : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold Ir ω X]
  [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold Ir ω M]
  (f : X → M) (hf : ContMDiff Ir Ir ω f)
  (e : OpenPartialHomeomorph X ℂ) (he : e ∈ atlas ℂ X)
  (d : OpenPartialHomeomorph M ℂ) (hd : d ∈ atlas ℂ M)
  (x : X) (hx : x∈e.source) (hy : f x∈d.source)

def expression : ℂ → ℂ := fun w => d (f (e.symm w))

def actualDerivative : ℂ →L[ℝ] ℂ :=
  ((mdifferentiable_of_mem_atlas (I:=Ir) hd).mfderiv hy).toContinuousLinearMap.comp
    ((mfderiv Ir Ir f x).comp
      ((mdifferentiable_of_mem_atlas (I:=Ir) he).mfderiv hx).symm.toContinuousLinearMap)

include hf he hd hx hy in
theorem expression_analytic : ContDiffAt ℝ ω (expression f e d) (e x) := by
  have hs := contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (I:=Ir) (n:=ω) he) (e.map_source hx)
  have ht := contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (I:=Ir) (n:=ω) hd) hy
  have hf0 := hf x
  have hyx : (f ∘ e.symm) (e x)=f x := by simp only [Function.comp_apply,e.left_inv hx]
  have hh : ContMDiffAt Ir Ir ω (expression f e d) (e x) :=
    ht.comp_of_eq (hf0.comp_of_eq hs (e.left_inv hx)) hyx
  exact hh.contDiffAt

include hf in
theorem expression_hasFDerivAt : HasFDerivAt (expression f e d)
    (actualDerivative f e he d hd x hx hy) (e x) := by
  have hs := (mdifferentiable_of_mem_atlas (I:=Ir) he).mdifferentiableAt_symm (e.map_source hx)
  have ht := (mdifferentiable_of_mem_atlas (I:=Ir) hd).mdifferentiableAt hy
  have hfx := (hf.mdifferentiable (by simp)) x
  have hyx : (f ∘ e.symm) (e x)=f x := by simp only [Function.comp_apply,e.left_inv hx]
  have hcomp := ht.comp_of_eq (e x) (hfx.comp_of_eq (e x) hs (e.left_inv hx)) hyx
  have hfa : DifferentiableAt ℝ (expression f e d) (e x) := hcomp.differentiableAt
  have h1 := mfderiv_comp_apply_of_eq (e x) ht
    (hfx.comp_of_eq (e x) hs (e.left_inv hx)) hyx
  have h2 := mfderiv_comp_apply_of_eq (e x) hfx hs (e.left_inv hx)
  rw [mfderiv_eq_fderiv] at h1
  change ∀ u : ℂ,fderiv ℝ (d ∘ f ∘ e.symm) (e x) u =
    mfderiv Ir Ir d (f x) (mfderiv Ir Ir (f ∘ e.symm) (e x) u) at h1
  have hEq : fderiv ℝ (expression f e d) (e x)=actualDerivative f e he d hd x hx hy := by
    ext u
    change fderiv ℝ (d ∘ f ∘ e.symm) (e x) u = _
    rw [h1,h2]
    rfl
  rw [← hEq]
  exact hfa.hasFDerivAt

def domain : Set ℂ := e.target ∩ e.symm ⁻¹' (f ⁻¹' d.source)

include hf in
theorem domain_open : IsOpen (domain f e d) :=
  e.isOpen_inter_preimage_symm (d.open_source.preimage hf.continuous)

include hx hy in
theorem domain_mem : e x∈domain f e d := by
  exact ⟨e.map_source hx,by simpa only [Set.mem_preimage,e.left_inv hx] using hy⟩

include hf he hd in
theorem expression_analyticOn : ContDiffOn ℝ ω (expression f e d) (domain f e d) := by
  intro w hw
  have hh := expression_analytic f hf e he d hd (e.symm w) (e.map_target hw.1) hw.2
  rw [e.right_inv hw.1] at hh
  exact hh.contDiffWithinAt

include hf he hd hx hy in
theorem derivative_continuous : ContinuousAt (fderiv ℝ (expression f e d)) (e x) :=
  (expression_analytic f hf e he d hd x hx hy).continuousAt_fderiv (by simp)

end Generic

/-- Change the actual supplied REAL local diffeomorphism back to the original
complex-coordinate REAL atlas. The underlying point map remains pr0. -/
theorem cover_analytic (pr0 : ℍ → Space)
    (sm0 : letI := LocalMaximalityCurveModelVolume.baseMetric
      letI := ThinPartRealModel.chartedSpace Space
      IsLocalDiffeomorph Ir P ω pr0) : ContMDiff Ir Ir ω pr0 := by
  letI := LocalMaximalityCurveModelVolume.baseMetric
  letI := ThinPartRealModel.chartedSpace Space
  letI : IsManifold P ω Space := ThinPartRealModel.analytic_manifold
  exact (ThinPartRealModel.identity_to_complex (M:=Space)).comp sm0.contMDiff

/-- Actual local coordinate expression; the total function is asserted regular
only on its genuine open domain. z0 fixes the source chart. -/
def coordinateMap (pr0 : ℍ → Space) (i : Bool) (k : Kind) (z0 : ℍ) : ℂ → ℂ :=
  expression pr0 (chartAt ℂ z0) (chart i k)

def coordinateDomain (pr0 : ℍ → Space) (i : Bool) (k : Kind) (z0 : ℍ) : Set ℂ :=
  domain pr0 (chartAt ℂ z0) (chart i k)

variable (pr0 : ℍ → Space)
    (sm0 : letI := LocalMaximalityCurveModelVolume.baseMetric
      letI := ThinPartRealModel.chartedSpace Space
      IsLocalDiffeomorph Ir P ω pr0)
    (i : Bool) (k : Kind) (z0 z : ℍ) (hp : pr0 z∈(chart i k).source)

include sm0 in
theorem coordinateDomain_open : IsOpen (coordinateDomain pr0 i k z0) :=
  domain_open pr0 (cover_analytic pr0 sm0) (chartAt ℂ z0) (chart i k)

include hp in
theorem coordinateDomain_mem : (z:ℂ)∈coordinateDomain pr0 i k z0 := by
  have hx : z∈(chartAt ℂ z0).source := mem_chart_source ℂ z
  exact domain_mem pr0 (chartAt ℂ z0) (chart i k) z hx hp

include sm0 in
theorem coordinateMap_analyticOn :
    ContDiffOn ℝ ω (coordinateMap pr0 i k z0) (coordinateDomain pr0 i k z0) :=
  expression_analyticOn pr0 (cover_analytic pr0 sm0) (chartAt ℂ z0)
    (chart_mem_atlas ℂ z0) (chart i k) (chart_mem i k)

include sm0 hp in
theorem coordinateMap_analytic : ContDiffAt ℝ ω (coordinateMap pr0 i k z0) (z:ℂ) := by
  have hx : z∈(chartAt ℂ z0).source := mem_chart_source ℂ z
  exact expression_analytic pr0 (cover_analytic pr0 sm0) (chartAt ℂ z0)
    (chart_mem_atlas ℂ z0) (chart i k) (chart_mem i k) z hx hp

include sm0 hp in
theorem coordinateMap_hasFDerivAt : HasFDerivAt (coordinateMap pr0 i k z0)
    (WPNativeCoverDifferential.coordinateDifferential pr0 i k z hp) (z:ℂ) := by
  have hx : z∈(chartAt ℂ z0).source := mem_chart_source ℂ z
  exact expression_hasFDerivAt pr0 (cover_analytic pr0 sm0) (chartAt ℂ z0)
    (chart_mem_atlas ℂ z0) (chart i k) (chart_mem i k) z hx hp

include sm0 hp in
theorem coordinateMap_fderiv : fderiv ℝ (coordinateMap pr0 i k z0) (z:ℂ)=
    WPNativeCoverDifferential.coordinateDifferential pr0 i k z hp :=
  (coordinateMap_hasFDerivAt pr0 sm0 i k z0 z hp).fderiv

include sm0 hp in
theorem coordinateMap_derivative_continuous :
    ContinuousAt (fderiv ℝ (coordinateMap pr0 i k z0)) (z:ℂ) :=
  (coordinateMap_analytic pr0 sm0 i k z0 z hp).continuousAt_fderiv (by simp)

end Bolza.WPNativeCoverCoordinates

run_cmd do
  for n in [
      ``Bolza.WPNativeCoverCoordinates.expression,
      ``Bolza.WPNativeCoverCoordinates.actualDerivative,
      ``Bolza.WPNativeCoverCoordinates.expression_analytic,
      ``Bolza.WPNativeCoverCoordinates.expression_hasFDerivAt,
      ``Bolza.WPNativeCoverCoordinates.domain,
      ``Bolza.WPNativeCoverCoordinates.domain_open,
      ``Bolza.WPNativeCoverCoordinates.domain_mem,
      ``Bolza.WPNativeCoverCoordinates.expression_analyticOn,
      ``Bolza.WPNativeCoverCoordinates.derivative_continuous,
      ``Bolza.WPNativeCoverCoordinates.cover_analytic,
      ``Bolza.WPNativeCoverCoordinates.coordinateMap,
      ``Bolza.WPNativeCoverCoordinates.coordinateDomain,
      ``Bolza.WPNativeCoverCoordinates.coordinateDomain_open,
      ``Bolza.WPNativeCoverCoordinates.coordinateDomain_mem,
      ``Bolza.WPNativeCoverCoordinates.coordinateMap_analyticOn,
      ``Bolza.WPNativeCoverCoordinates.coordinateMap_analytic,
      ``Bolza.WPNativeCoverCoordinates.coordinateMap_hasFDerivAt,
      ``Bolza.WPNativeCoverCoordinates.coordinateMap_fderiv,
      ``Bolza.WPNativeCoverCoordinates.coordinateMap_derivative_continuous] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

#print Bolza.WPNativeCoverCoordinates.expression
#print axioms Bolza.WPNativeCoverCoordinates.expression
#print Bolza.WPNativeCoverCoordinates.actualDerivative
#print axioms Bolza.WPNativeCoverCoordinates.actualDerivative
#print Bolza.WPNativeCoverCoordinates.expression_analytic
#print axioms Bolza.WPNativeCoverCoordinates.expression_analytic
#print Bolza.WPNativeCoverCoordinates.expression_hasFDerivAt
#print axioms Bolza.WPNativeCoverCoordinates.expression_hasFDerivAt
#print Bolza.WPNativeCoverCoordinates.domain
#print axioms Bolza.WPNativeCoverCoordinates.domain
#print Bolza.WPNativeCoverCoordinates.domain_open
#print axioms Bolza.WPNativeCoverCoordinates.domain_open
#print Bolza.WPNativeCoverCoordinates.domain_mem
#print axioms Bolza.WPNativeCoverCoordinates.domain_mem
#print Bolza.WPNativeCoverCoordinates.expression_analyticOn
#print axioms Bolza.WPNativeCoverCoordinates.expression_analyticOn
#print Bolza.WPNativeCoverCoordinates.derivative_continuous
#print axioms Bolza.WPNativeCoverCoordinates.derivative_continuous
#print Bolza.WPNativeCoverCoordinates.cover_analytic
#print axioms Bolza.WPNativeCoverCoordinates.cover_analytic
#print Bolza.WPNativeCoverCoordinates.coordinateMap
#print axioms Bolza.WPNativeCoverCoordinates.coordinateMap
#print Bolza.WPNativeCoverCoordinates.coordinateDomain
#print axioms Bolza.WPNativeCoverCoordinates.coordinateDomain
#print Bolza.WPNativeCoverCoordinates.coordinateDomain_open
#print axioms Bolza.WPNativeCoverCoordinates.coordinateDomain_open
#print Bolza.WPNativeCoverCoordinates.coordinateDomain_mem
#print axioms Bolza.WPNativeCoverCoordinates.coordinateDomain_mem
#print Bolza.WPNativeCoverCoordinates.coordinateMap_analyticOn
#print axioms Bolza.WPNativeCoverCoordinates.coordinateMap_analyticOn
#print Bolza.WPNativeCoverCoordinates.coordinateMap_analytic
#print axioms Bolza.WPNativeCoverCoordinates.coordinateMap_analytic
#print Bolza.WPNativeCoverCoordinates.coordinateMap_hasFDerivAt
#print axioms Bolza.WPNativeCoverCoordinates.coordinateMap_hasFDerivAt
#print Bolza.WPNativeCoverCoordinates.coordinateMap_fderiv
#print axioms Bolza.WPNativeCoverCoordinates.coordinateMap_fderiv
#print Bolza.WPNativeCoverCoordinates.coordinateMap_derivative_continuous
#print axioms Bolza.WPNativeCoverCoordinates.coordinateMap_derivative_continuous
