/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.WPNativeCoverTransport
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
namespace Bolza.WPNativeAmbientL2
open Complex Metric Set Topology Filter Bundle MeasureTheory
open scoped ContDiff Manifold ComplexConjugate UpperHalfPlane ENNReal
open GluedCurve CurveAtlas LocalConformalFrame FrameChange WPNativeBeltramiField
local notation "Ir" => 𝓘(ℝ,ℂ)

/-- Actual cover cells restricted to an independent original chart. -/
def localCell (C : MeasurableFrame.Cover) (i : Bool) (k : Kind) (j : Fin C.n) :
    Set (FrameRegularity.Patch i k) := Subtype.val ⁻¹' C.cell j

theorem localCell_measurable (C : MeasurableFrame.Cover) (i : Bool) (k : Kind) (j : Fin C.n) :
    MeasurableSet (localCell C i k j) := (C.cell_measurable j).preimage measurable_subtypeVal

theorem localCell_cover (C : MeasurableFrame.Cover) (i : Bool) (k : Kind) :
    (⋃ j,localCell C i k j)=Set.univ := by
  apply Set.eq_univ_of_forall
  intro p
  obtain ⟨j,hj⟩ := C.mem_cell p.val
  exact Set.mem_iUnion.mpr ⟨j,hj⟩

theorem localCell_agree (C : MeasurableFrame.Cover) (i : Bool) (k : Kind)
    (f : ∀ j,localCell C i k j → ℂ) (j l : Fin C.n) (p : FrameRegularity.Patch i k)
    (hp : p∈localCell C i k j) (hq : p∈localCell C i k l) : f j ⟨p,hp⟩=f l ⟨p,hq⟩ := by
  by_cases h : j=l
  · subst l;rfl
  · exact False.elim (Set.disjoint_left.mp (C.cell_disjoint h) hp hq)

def localOverlap (C : MeasurableFrame.Cover) (i : Bool) (k : Kind) (j : Fin C.n)
    (p : localCell C i k j) : OverlapTransport.Overlap (C.side j) i (C.kind j) k :=
  ⟨p.val.val,(C.cellLift j ⟨p.val.val,p.property⟩).property,p.val.property⟩

theorem localOverlap_continuous (C : MeasurableFrame.Cover) (i : Bool) (k : Kind) (j : Fin C.n) :
    Continuous (localOverlap C i k j) :=
  (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _

def localValue (C : MeasurableFrame.Cover) (f : Space → ℂ) (i : Bool) (k : Kind)
    (j : Fin C.n) (p : localCell C i k j) : ℂ :=
  f p.val.val*(conj (phase (C.side j) i (C.kind j) k p.val.val))^2

/-- Independent scalar data extended to ALL original charts by the actual phase. -/
def family (C : MeasurableFrame.Cover) (f : Space → ℂ) : WPHarmonicNorm.LocalFamily :=
  fun i k => Set.liftCover (localCell C i k) (localValue C f i k)
    (localCell_agree C i k _) (localCell_cover C i k)

theorem family_of_mem (C : MeasurableFrame.Cover) (f : Space → ℂ) (i : Bool) (k : Kind)
    {j : Fin C.n} (p : FrameRegularity.Patch i k) (hp : p.val∈C.cell j) :
    family C f i k p=f p.val*(conj (phase (C.side j) i (C.kind j) k p.val))^2 :=
  Set.liftCover_of_mem (S := localCell C i k) (f := localValue C f i k)
    (hf := localCell_agree C i k _) (hS := localCell_cover C i k)
    (show p∈localCell C i k j from hp)

theorem family_measurable (C : MeasurableFrame.Cover) (f : Space → ℂ) (hf : Measurable f)
    (i : Bool) (k : Kind) : Measurable (family C f i k) := by
  apply measurable_liftCover _ (localCell_measurable C i k) _ _
    (localCell_agree C i k _) (localCell_cover C i k)
  intro j
  have hval : Continuous (fun p : localCell C i k j => p.val.val) :=
    continuous_subtypeVal.comp continuous_subtypeVal
  have hphase : Measurable (fun p : localCell C i k j =>
      conj (phase (C.side j) i (C.kind j) k p.val.val)) :=
    (Complex.continuous_conj.comp ((OverlapTransport.phase_continuous _ _ _ _).comp
      (localOverlap_continuous C i k j))).measurable
  exact (hf.comp hval.measurable).mul (hphase.pow_const 2)

theorem family_compatible (C : MeasurableFrame.Cover) (f : Space → ℂ) :
    BeltramiEnergy.Compatible (family C f) := by
  intro i j k l p hp hq
  obtain ⟨a,ha⟩ := C.mem_cell p
  rw [family_of_mem C f j l ⟨p,hq⟩ ha,family_of_mem C f i k ⟨p,hp⟩ ha,
    WPNativeCoverTransport.phase_chain (C.side a) i j (C.kind a) k l p
      (C.cellLift a ⟨p,ha⟩).property hp hq]
  simp only [map_mul,mul_pow]
  ring

theorem selected_family (C : MeasurableFrame.Cover) (f : Space → ℂ) :
    BeltramiEnergy.selected C (family C f)=f := by
  funext p
  obtain ⟨j,hj⟩ := C.mem_cell p
  rw [BeltramiEnergy.selected_of_mem C _ hj,
    family_of_mem C f (C.side j) (C.kind j) (C.cellLift j ⟨p,hj⟩) hj]
  change f p*(conj (phase (C.side j) (C.side j) (C.kind j) (C.kind j) p))^2=f p
  unfold phase
  rw [WPNativeCoverTransport.multiplier_refl (C.side j) (C.kind j) p
    (C.cellLift j ⟨p,hj⟩).property]
  simp

theorem family_selected (C : MeasurableFrame.Cover) (mu : WPHarmonicNorm.LocalFamily)
    (hc : BeltramiEnergy.Compatible mu) : family C (BeltramiEnergy.selected C mu)=mu := by
  funext i k p
  obtain ⟨j,hj⟩ := C.mem_cell p.val
  rw [family_of_mem C _ i k p hj,BeltramiEnergy.selected_of_mem C mu hj]
  exact (hc (C.side j) i (C.kind j) k p.val (C.cellLift j ⟨p.val,hj⟩).property p.property).symm

/-- Construct the actual tangent field; no desired field-existence premise. -/
def fromFunction (C : MeasurableFrame.Cover) (f : Space → ℂ) : Field := forward (family C f) C

theorem fromFunction_antiI (C : MeasurableFrame.Cover) (f : Space → ℂ) : AntiI (fromFunction C f) :=
  forward_antiI (family C f) (family_compatible C f) C

theorem coefficients_fromFunction (C : MeasurableFrame.Cover) (f : Space → ℂ) :
    coefficients (fromFunction C f)=family C f :=
  coefficients_forward (family C f) (family_compatible C f) C

theorem selected_fromFunction (C : MeasurableFrame.Cover) (f : Space → ℂ) :
    BeltramiEnergy.selected C (coefficients (fromFunction C f))=f := by
  rw [coefficients_fromFunction,selected_family]

theorem fromFunction_selected (C : MeasurableFrame.Cover) (F : Field) (hF : AntiI F) :
    fromFunction C (BeltramiEnergy.selected C (coefficients F))=F := by
  unfold fromFunction
  rw [family_selected C (coefficients F) (compatible F hF)]
  exact forward_coefficients F hF C

theorem coefficients_measurable (C : MeasurableFrame.Cover) (f : Space → ℂ) (hf : Measurable f)
    (i : Bool) (k : Kind) : Measurable (coefficients (fromFunction C f) i k) := by
  rw [coefficients_fromFunction]
  exact family_measurable C f hf i k

theorem ae_fibers_iff (C : MeasurableFrame.Cover) (vol : Measure Space) (F G : Field)
    (hF : AntiI F) (hG : AntiI G) : (∀ᵐ p ∂vol,F p=G p) ↔
      BeltramiEnergy.selected C (coefficients F)=ᵐ[vol] BeltramiEnergy.selected C (coefficients G) := by
  constructor
  · intro h
    filter_upwards [h] with p hp
    obtain ⟨j,hj⟩ := C.mem_cell p
    rw [BeltramiEnergy.selected_of_mem C _ hj,BeltramiEnergy.selected_of_mem C _ hj]
    let c := coordinates (C.side j) (C.kind j) p (C.cellLift j ⟨p,hj⟩).property
    change c (F p (c.symm 1))=c (G p (c.symm 1))
    rw [hp]
  · intro h
    filter_upwards [h] with p hp
    obtain ⟨j,hj⟩ := C.mem_cell p
    rw [BeltramiEnergy.selected_of_mem C _ hj,BeltramiEnergy.selected_of_mem C _ hj] at hp
    dsimp only [MeasurableFrame.Cover.cellLift] at hp
    apply ContinuousLinearMap.ext
    intro v
    apply (coordinates (C.side j) (C.kind j) p (C.cellLift j ⟨p,hj⟩).property).injective
    rw [reconstruction F hF,reconstruction G hG,hp]

/-- Independent ambient fields: actual local measurability and metric square integral. -/
structure Ambient (g0 : RiemannianBundle (fun p : Space => TangentSpace Ir p)) (vol : Measure Space) where
  field : Field
  antiI : AntiI field
  measurable : ∀ i k,Measurable (coefficients field i k)
  square_integrable : Integrable (pointNormSq field g0) vol

def fiberSetoid (g0 : RiemannianBundle (fun p : Space => TangentSpace Ir p)) (vol : Measure Space) :
    Setoid (Ambient g0 vol) where
  r F G := ∀ᵐ p ∂vol,F.field p=G.field p
  iseqv := ⟨fun _ => Eventually.of_forall (fun _ => rfl),fun h => by
    filter_upwards [h] with p hp
    exact hp.symm,fun h k => by
    filter_upwards [h,k] with p hp hq
    exact hp.trans hq⟩

section Metric
variable (C : MeasurableFrame.Cover) (rho : ∀ i k,FrameRegularity.Patch i k → ℝ)
    (hr : FrameChange.Compatible rho)
    (g0 : RiemannianBundle (fun p : Space => TangentSpace Ir p))
    (hbase : ∀ p v w,g0.g.inner p v w=FrameChange.assembledMetric C rho p v w)
    (vol : Measure Space)
include hr hbase in
theorem pointNormSq_fromFunction (f : Space → ℂ) (p : Space) :
    pointNormSq (fromFunction C f) g0 p=‖f p‖^2 := by
  rw [pointNormSq_eq _ (fromFunction_antiI C f) C rho hr g0 hbase,selected_fromFunction]

include hr hbase in
theorem ambient_memLp (F : Ambient g0 vol) : MemLp (BeltramiEnergy.selected C (coefficients F.field)) 2 vol := by
  apply (memLp_two_iff_integrable_sq_norm
    (BeltramiEnergy.selected_measurable C _ F.measurable).aestronglyMeasurable).mpr
  simpa only [← pointNormSq_eq F.field F.antiI C rho hr g0 hbase] using F.square_integrable

def fromLp (f : Lp ℂ 2 vol) : Ambient g0 vol where
  field := fromFunction C f
  antiI := fromFunction_antiI C f
  measurable := coefficients_measurable C f (Lp.stronglyMeasurable f).measurable
  square_integrable := by
    have h := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
    change Integrable (fun p => pointNormSq (fromFunction C (f : Space → ℂ)) g0 p) vol
    simpa only [pointNormSq_fromFunction C rho hr g0 hbase] using h

def toScalar : Quotient (fiberSetoid g0 vol) → Lp ℂ 2 vol :=
  Quotient.lift (fun F => (ambient_memLp C rho hr g0 hbase vol F).toLp (BeltramiEnergy.selected C (coefficients F.field))) (by
    intro F G h
    exact (ambient_memLp C rho hr g0 hbase vol F).toLp_congr
      (ambient_memLp C rho hr g0 hbase vol G) ((ae_fibers_iff C vol F.field G.field F.antiI G.antiI).mp h))

def fromScalar (f : Lp ℂ 2 vol) : Quotient (fiberSetoid g0 vol) :=
  Quotient.mk _ (fromLp C rho hr g0 hbase vol f)

include hr hbase in
theorem to_from (f : Lp ℂ 2 vol) : toScalar C rho hr g0 hbase vol (fromScalar C rho hr g0 hbase vol f)=f := by
  apply Lp.ext
  exact ((ambient_memLp C rho hr g0 hbase vol (fromLp C rho hr g0 hbase vol f)).coeFn_toLp).trans
    (Eventually.of_forall (fun p => congrFun (selected_fromFunction C f) p))

include hr hbase in
theorem from_to (F : Quotient (fiberSetoid g0 vol)) :
    fromScalar C rho hr g0 hbase vol (toScalar C rho hr g0 hbase vol F)=F := by
  induction F using Quotient.inductionOn with
  | h F =>
    apply Quotient.sound
    apply (ae_fibers_iff C vol _ _ (fromFunction_antiI C _) F.antiI).mpr
    change BeltramiEnergy.selected C (coefficients (fromFunction C _)) =ᵐ[vol] _
    rw [selected_fromFunction]
    exact (ambient_memLp C rho hr g0 hbase vol F).coeFn_toLp

/-- A type equivalence only; natural complex/normed quotient structures remain separate. -/
def representativeEquiv : Quotient (fiberSetoid g0 vol) ≃ Lp ℂ 2 vol where
  toFun := toScalar C rho hr g0 hbase vol
  invFun := fromScalar C rho hr g0 hbase vol
  left_inv := from_to C rho hr g0 hbase vol
  right_inv := to_from C rho hr g0 hbase vol
end Metric
end Bolza.WPNativeAmbientL2

run_cmd do
  for n in [
      ``Bolza.WPNativeAmbientL2.localCell,
      ``Bolza.WPNativeAmbientL2.localCell_measurable,
      ``Bolza.WPNativeAmbientL2.localCell_cover,
      ``Bolza.WPNativeAmbientL2.localCell_agree,
      ``Bolza.WPNativeAmbientL2.localOverlap,
      ``Bolza.WPNativeAmbientL2.localOverlap_continuous,
      ``Bolza.WPNativeAmbientL2.localValue,
      ``Bolza.WPNativeAmbientL2.family,
      ``Bolza.WPNativeAmbientL2.family_of_mem,
      ``Bolza.WPNativeAmbientL2.family_measurable,
      ``Bolza.WPNativeAmbientL2.family_compatible,
      ``Bolza.WPNativeAmbientL2.selected_family,
      ``Bolza.WPNativeAmbientL2.family_selected,
      ``Bolza.WPNativeAmbientL2.fromFunction,
      ``Bolza.WPNativeAmbientL2.fromFunction_antiI,
      ``Bolza.WPNativeAmbientL2.coefficients_fromFunction,
      ``Bolza.WPNativeAmbientL2.selected_fromFunction,
      ``Bolza.WPNativeAmbientL2.fromFunction_selected,
      ``Bolza.WPNativeAmbientL2.coefficients_measurable,
      ``Bolza.WPNativeAmbientL2.ae_fibers_iff,
      ``Bolza.WPNativeAmbientL2.Ambient,
      ``Bolza.WPNativeAmbientL2.fiberSetoid,
      ``Bolza.WPNativeAmbientL2.pointNormSq_fromFunction,
      ``Bolza.WPNativeAmbientL2.ambient_memLp,
      ``Bolza.WPNativeAmbientL2.fromLp,
      ``Bolza.WPNativeAmbientL2.toScalar,
      ``Bolza.WPNativeAmbientL2.fromScalar,
      ``Bolza.WPNativeAmbientL2.to_from,
      ``Bolza.WPNativeAmbientL2.from_to,
      ``Bolza.WPNativeAmbientL2.representativeEquiv] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in value"

#print Bolza.WPNativeAmbientL2.localCell
#print axioms Bolza.WPNativeAmbientL2.localCell
#print Bolza.WPNativeAmbientL2.localCell_measurable
#print axioms Bolza.WPNativeAmbientL2.localCell_measurable
#print Bolza.WPNativeAmbientL2.localCell_cover
#print axioms Bolza.WPNativeAmbientL2.localCell_cover
#print Bolza.WPNativeAmbientL2.localCell_agree
#print axioms Bolza.WPNativeAmbientL2.localCell_agree
#print Bolza.WPNativeAmbientL2.localOverlap
#print axioms Bolza.WPNativeAmbientL2.localOverlap
#print Bolza.WPNativeAmbientL2.localOverlap_continuous
#print axioms Bolza.WPNativeAmbientL2.localOverlap_continuous
#print Bolza.WPNativeAmbientL2.localValue
#print axioms Bolza.WPNativeAmbientL2.localValue
#print Bolza.WPNativeAmbientL2.family
#print axioms Bolza.WPNativeAmbientL2.family
#print Bolza.WPNativeAmbientL2.family_of_mem
#print axioms Bolza.WPNativeAmbientL2.family_of_mem
#print Bolza.WPNativeAmbientL2.family_measurable
#print axioms Bolza.WPNativeAmbientL2.family_measurable
#print Bolza.WPNativeAmbientL2.family_compatible
#print axioms Bolza.WPNativeAmbientL2.family_compatible
#print Bolza.WPNativeAmbientL2.selected_family
#print axioms Bolza.WPNativeAmbientL2.selected_family
#print Bolza.WPNativeAmbientL2.family_selected
#print axioms Bolza.WPNativeAmbientL2.family_selected
#print Bolza.WPNativeAmbientL2.fromFunction
#print axioms Bolza.WPNativeAmbientL2.fromFunction
#print Bolza.WPNativeAmbientL2.fromFunction_antiI
#print axioms Bolza.WPNativeAmbientL2.fromFunction_antiI
#print Bolza.WPNativeAmbientL2.coefficients_fromFunction
#print axioms Bolza.WPNativeAmbientL2.coefficients_fromFunction
#print Bolza.WPNativeAmbientL2.selected_fromFunction
#print axioms Bolza.WPNativeAmbientL2.selected_fromFunction
#print Bolza.WPNativeAmbientL2.fromFunction_selected
#print axioms Bolza.WPNativeAmbientL2.fromFunction_selected
#print Bolza.WPNativeAmbientL2.coefficients_measurable
#print axioms Bolza.WPNativeAmbientL2.coefficients_measurable
#print Bolza.WPNativeAmbientL2.ae_fibers_iff
#print axioms Bolza.WPNativeAmbientL2.ae_fibers_iff
#print Bolza.WPNativeAmbientL2.Ambient
#print axioms Bolza.WPNativeAmbientL2.Ambient
#print Bolza.WPNativeAmbientL2.fiberSetoid
#print axioms Bolza.WPNativeAmbientL2.fiberSetoid
#print Bolza.WPNativeAmbientL2.pointNormSq_fromFunction
#print axioms Bolza.WPNativeAmbientL2.pointNormSq_fromFunction
#print Bolza.WPNativeAmbientL2.ambient_memLp
#print axioms Bolza.WPNativeAmbientL2.ambient_memLp
#print Bolza.WPNativeAmbientL2.fromLp
#print axioms Bolza.WPNativeAmbientL2.fromLp
#print Bolza.WPNativeAmbientL2.toScalar
#print axioms Bolza.WPNativeAmbientL2.toScalar
#print Bolza.WPNativeAmbientL2.fromScalar
#print axioms Bolza.WPNativeAmbientL2.fromScalar
#print Bolza.WPNativeAmbientL2.to_from
#print axioms Bolza.WPNativeAmbientL2.to_from
#print Bolza.WPNativeAmbientL2.from_to
#print axioms Bolza.WPNativeAmbientL2.from_to
#print Bolza.WPNativeAmbientL2.representativeEquiv
#print axioms Bolza.WPNativeAmbientL2.representativeEquiv
