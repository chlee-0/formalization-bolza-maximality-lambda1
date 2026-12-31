/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.InverseMetric
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency false
namespace Bolza.LocalMaximalityCurveCoefficient
open Complex Topology MeasureTheory Bundle Set
open scoped ContDiff Manifold ComplexConjugate ENNReal
open GluedCurve CurveAtlas LocalConformalFrame FrameChange
local notation "Ic" => 𝓘(ℝ,ℂ)
variable [g0 : RiemannianBundle (fun p : Space => TangentSpace Ic p)]
  (C : MeasurableFrame.Cover) (rho : ∀ i k,FrameRegularity.Patch i k → ℝ)
  (hr : Compatible rho)
  (hbase : ∀ p (v w : TangentSpace Ic p),g0.g.inner p v w=assembledMetric C rho p v w)
include hr hbase in
/-- The actual metric determines the local conformal density at its coordinate unit vector. -/
theorem rho_unit (i : Bool) (k : Kind) (p : FrameRegularity.Patch i k) :
    rho i k p=g0.g.inner p.val
      (frame i k p.val p.property 1 0) (frame i k p.val p.property 1 0) := by
  rw [hbase,assembledMetric_in_chart C rho hr i k p.val p.property,metric_apply,
    coordinates_frame]
  simp [Complex.coe_orthonormalBasisOneI]
include hr hbase in
/-- Positivity is derived from the actual installed baseline metric. -/
theorem rho_pos (i : Bool) (k : Kind) (p : FrameRegularity.Patch i k) : 0<rho i k p := by
  rw [rho_unit C rho hr hbase i k p]
  apply g0.g.pos p.val (frame i k p.val p.property 1 0)
  intro h
  have H := congrArg (coordinates i k p.val p.property) h
  simpa [coordinates_frame,Complex.coe_orthonormalBasisOneI] using H

section Regularity
variable [IsContinuousRiemannianBundle ℂ (fun p : Space => TangentSpace Ic p)]
include hr hbase in
/-- Continuous metric evaluation derives rho regularity; it is not an extra input. -/
theorem rho_continuous (i : Bool) (k : Kind) : Continuous (rho i k) := by
  have H := FrameRegularity.frameSection_continuous i k (fun _ => (1:ℝ)) continuous_const
    (fun _ => zero_lt_one) 0
  have HH := H.inner_bundle H
  exact HH.congr (fun p => (rho_unit C rho hr hbase i k p).symm)
end Regularity

/-- Local normalized coefficient of an arbitrary actual tangent vector. -/
def localCoefficient (i : Bool) (k : Kind) (p : Space) (hp : p ∈ (chart i k).source)
    (v : TangentSpace Ic p) : ℂ :=
  ((Real.sqrt (rho i k ⟨p,hp⟩)/2 : ℝ) : ℂ)*conj (coordinates i k p hp v)

/-- The same derived finite Borel chart selection used by actual mu and metric. -/
def coefficient (V : ∀ p : Space,TangentSpace Ic p) : Space → ℂ :=
  C.glue (fun j p => localCoefficient rho (C.side j) (C.kind j) p.val
    (C.cellLift j p).property (V p.val))

omit g0 in
theorem coefficient_of_mem (V : ∀ p : Space,TangentSpace Ic p) {j : Fin C.n} {p : Space}
    (hp : p ∈ C.cell j) : coefficient C rho V p=localCoefficient rho
      (C.side j) (C.kind j) p (C.cellLift j ⟨p,hp⟩).property (V p) := C.glue_of_mem _ hp

omit g0 in
theorem real_scale_density (t : ℝ) (mu z : ℂ) :
    NonlinearEnergy.density mu ((t:ℂ)*z)=t^2*NonlinearEnergy.density mu z := by
  have he : conj ((t:ℂ)*z)-mu*((t:ℂ)*z)=(t:ℂ)*(conj z-mu*z) := by
    simp only [map_mul,Complex.conj_ofReal]
    ring
  simp only [NonlinearEnergy.density,he,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  ring

include hr hbase in
/-- Exact factor-four normalization for every actual tangent vector. -/
theorem local_norm (i : Bool) (k : Kind) (p : Space) (hp : p ∈ (chart i k).source)
    (v : TangentSpace Ic p) :
    4*‖localCoefficient rho i k p hp v‖^2=g0.g.inner p v v := by
  rw [hbase,assembledMetric_in_chart C rho hr i k p hp,metric_apply,real_inner_self_eq_norm_sq]
  simp only [localCoefficient,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,norm_conj,div_pow]
  rw [Real.sq_sqrt (rho_pos C rho hr hbase i k ⟨p,hp⟩).le]
  ring

include hr hbase in
theorem coefficient_norm (V : ∀ p : Space,TangentSpace Ic p) (p : Space) :
    4*‖coefficient C rho V p‖^2=g0.g.inner p (V p) (V p) := by
  obtain ⟨j,hj⟩ := C.mem_cell p
  rw [coefficient_of_mem C rho V hj]
  exact local_norm C rho hr hbase _ _ _ _ _

variable (mu : ∀ i k,FrameRegularity.Patch i k → ℂ) (hc : BeltramiEnergy.Compatible mu)
include hr hbase hc in
/-- Actual inverse-metric energy has the existing nonlinear coefficient density. -/
theorem coefficient_nonlinear (V : ∀ p : Space,TangentSpace Ic p) (p : Space) :
    NonlinearEnergy.density (BeltramiEnergy.selected C mu p) (coefficient C rho V p)=
      g0.g.inner p (InverseMetric.actual mu C p (V p)) (V p) := by
  obtain ⟨j,hj⟩ := C.mem_cell p
  rw [coefficient_of_mem C rho V hj,BeltramiEnergy.selected_of_mem C mu hj,hbase,
    InverseMetric.actual_chart_density mu hc C rho hr (C.side j) (C.kind j) p (C.cellLift j ⟨p,hj⟩).property]
  unfold localCoefficient
  rw [real_scale_density,div_pow]
  have hp : p ∈ (chart (C.side j) (C.kind j)).source :=
    C.sub_source j (subset_closure (C.cell_subset j hj))
  simp only [MeasurableFrame.Cover.cellLift]
  rw [Real.sq_sqrt (rho_pos C rho hr hbase _ _ ⟨p,hp⟩).le]
  ring
end Bolza.LocalMaximalityCurveCoefficient

run_cmd do
  for n in [``Bolza.LocalMaximalityCurveCoefficient.rho_unit, ``Bolza.LocalMaximalityCurveCoefficient.rho_pos, ``Bolza.LocalMaximalityCurveCoefficient.rho_continuous, ``Bolza.LocalMaximalityCurveCoefficient.localCoefficient, ``Bolza.LocalMaximalityCurveCoefficient.coefficient, ``Bolza.LocalMaximalityCurveCoefficient.coefficient_of_mem, ``Bolza.LocalMaximalityCurveCoefficient.real_scale_density, ``Bolza.LocalMaximalityCurveCoefficient.local_norm, ``Bolza.LocalMaximalityCurveCoefficient.coefficient_norm, ``Bolza.LocalMaximalityCurveCoefficient.coefficient_nonlinear] do
    let i ← Lean.getConstInfo n
    if i.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    if let some e := i.value? then
      if e.hasSorry then Lean.throwError m!"{n}: recovery in body"
