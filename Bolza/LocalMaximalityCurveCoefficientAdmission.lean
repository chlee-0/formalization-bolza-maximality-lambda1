/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.LocalMaximalityCurveCoefficient
public import Bolza.LocalMaximalityChartTangent
public import Mathlib.MeasureTheory.Function.L2Space
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency false
namespace Bolza.LocalMaximalityCurveCoefficientAdmission
open Topology Set MeasureTheory Bundle
open scoped ContDiff Manifold ENNReal ComplexConjugate
open GluedCurve CurveAtlas LocalConformalFrame LocalMaximalityCurveCoefficient
local notation "Ic" => 𝓘(ℝ,ℂ)
variable [g0 : RiemannianBundle (fun p : Space => TangentSpace Ic p)]
  [IsContinuousRiemannianBundle ℂ (fun p : Space => TangentSpace Ic p)]
  (C : MeasurableFrame.Cover) (rho : ∀ i k,FrameRegularity.Patch i k → ℝ)
  (hr : FrameChange.Compatible rho)
  (hbase : ∀ p (v w : TangentSpace Ic p),g0.g.inner p v w=FrameChange.assembledMetric C rho p v w)
include hr hbase in
/-- Normalization is continuous on the actual total bundle over a chart source. -/
theorem local_continuous (i : Bool) (k : Kind) :
    Continuous (fun z : {z : TangentBundle Ic Space // z.proj ∈ (chart i k).source} =>
      localCoefficient rho i k z.val.proj z.property z.val.2) := by
  have hp : Continuous (fun z : {z : TangentBundle Ic Space // z.proj ∈ (chart i k).source} =>
      (⟨z.val.proj,z.property⟩ : FrameRegularity.Patch i k)) :=
    ((FiberBundle.continuous_proj ℂ (TangentSpace Ic : Space → Type _)).comp
      continuous_subtypeVal).subtype_mk _
  have hc := LocalMaximalityChartTangent.coordinates_continuous (chart i k)
    (IsManifold.subset_maximalAtlas (I := Ic) (n := ω) (chart_mem i k))
  have hs := Complex.continuous_ofReal.comp (((rho_continuous C rho hr hbase i k).comp hp).sqrt.div_const 2)
  exact hs.mul (Complex.continuous_conj.comp hc)

include hr hbase in
/-- The existing finite Borel cells admit the selected coefficient of any actual Borel section. -/
theorem coefficient_measurable (V : ∀ p : Space,TangentSpace Ic p)
    (hV : @Measurable Space (TangentBundle Ic Space) inferInstance (borel _)
      (fun p => (⟨p,V p⟩ : TangentBundle Ic Space))) :
    Measurable (coefficient C rho V) := by
  letI : MeasurableSpace (TangentBundle Ic Space) := borel _
  letI : BorelSpace (TangentBundle Ic Space) := ⟨rfl⟩
  apply C.glue_measurable
  intro j
  have hF : Measurable (fun p : C.cell j =>
      (⟨(⟨p.val,V p.val⟩ : TangentBundle Ic Space),(C.cellLift j p).property⟩ :
        {z : TangentBundle Ic Space // z.proj ∈ (chart (C.side j) (C.kind j)).source})) :=
    (hV.comp measurable_subtypeVal).subtype_mk
  exact (local_continuous C rho hr hbase (C.side j) (C.kind j)).measurable.comp hF

include hr hbase in
/-- Actual metric square energy and derived Borel action give coefficient L2 admission. -/
theorem coefficient_memLp (vol : Measure Space) (V : ∀ p : Space,TangentSpace Ic p)
    (hV : @Measurable Space (TangentBundle Ic Space) inferInstance (borel _)
      (fun p => (⟨p,V p⟩ : TangentBundle Ic Space)))
    (henergy : Integrable (fun p => g0.g.inner p (V p) (V p)) vol) :
    MemLp (coefficient C rho V) 2 vol := by
  apply (memLp_two_iff_integrable_sq_norm
    (coefficient_measurable C rho hr hbase V hV).aestronglyMeasurable).mpr
  have h := henergy.div_const 4
  apply h.congr
  exact Filter.Eventually.of_forall (fun p => by
    have he := coefficient_norm C rho hr hbase V p
    nlinarith)

omit g0 in
theorem coefficient_add (V W : ∀ p : Space,TangentSpace Ic p) (p : Space) :
    coefficient C rho (fun p => V p+W p) p=coefficient C rho V p+coefficient C rho W p := by
  obtain ⟨j,hj⟩ := C.mem_cell p
  rw [coefficient_of_mem C rho _ hj,coefficient_of_mem C rho _ hj,coefficient_of_mem C rho _ hj]
  simp [localCoefficient,map_add,mul_add]

omit g0 in
theorem coefficient_smul (c : ℝ) (V : ∀ p : Space,TangentSpace Ic p) (p : Space) :
    coefficient C rho (fun p => c • V p) p=c • coefficient C rho V p := by
  obtain ⟨j,hj⟩ := C.mem_cell p
  rw [coefficient_of_mem C rho _ hj,coefficient_of_mem C rho _ hj]
  simp [localCoefficient,map_smul,smul_eq_mul,map_mul,mul_comm,mul_left_comm,mul_assoc]
end Bolza.LocalMaximalityCurveCoefficientAdmission

run_cmd do
  for n in [``Bolza.LocalMaximalityCurveCoefficientAdmission.local_continuous,
      ``Bolza.LocalMaximalityCurveCoefficientAdmission.coefficient_measurable,
      ``Bolza.LocalMaximalityCurveCoefficientAdmission.coefficient_memLp,
      ``Bolza.LocalMaximalityCurveCoefficientAdmission.coefficient_add,
      ``Bolza.LocalMaximalityCurveCoefficientAdmission.coefficient_smul] do
    let i ← Lean.getConstInfo n
    if i.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    if let some e := i.value? then
      if e.hasSorry then Lean.throwError m!"{n}: recovery in body"
