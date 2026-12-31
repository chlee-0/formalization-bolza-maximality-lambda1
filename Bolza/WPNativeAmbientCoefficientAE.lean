/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.WPNativeCoverMeasureTransport
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
namespace Bolza.WPNativeAmbientCoefficientAE
open Complex Set Topology Filter Bundle MeasureTheory
open scoped Manifold ContDiff UpperHalfPlane ComplexConjugate ENNReal
open GluedCurve CurveAtlas ThinPartEmbeddedCollar ThinPartAmbientCharts
open WPNativeAmbientCoverCoefficient
local notation "Ir" => 𝓘(ℝ,ℂ)
local notation "P" => 𝓘(ℝ,ThinPartFermi.Plane)

/-- Actual upstairs inverse images of the finite Borel frame cells. -/
def upperCell (pr0 : ℍ→Space) (C : MeasurableFrame.Cover) (j : Fin C.n) : Set ℍ :=
  pr0 ⁻¹' C.cell j

/-- The genuine chart point. No global selector regularity is used. -/
def cellPoint (pr0 : ℍ→Space) (C : MeasurableFrame.Cover) (j : Fin C.n)
    (z : upperCell pr0 C j) : FrameRegularity.Patch (C.side j) (C.kind j) :=
  C.cellLift j ⟨pr0 z.val,z.property⟩

def cellDifferential (pr0 : ℍ→Space) (C : MeasurableFrame.Cover) (j : Fin C.n)
    (z : upperCell pr0 C j) : ℂ :=
  WPNativeCoverDifferential.coordinateDifferential pr0 (C.side j) (C.kind j)
    z.val (cellPoint pr0 C j z).property 1

theorem scalar_locality (pr0 : ℍ→Space) (C : MeasurableFrame.Cover)
    (f g : Space→ℂ) (z : ℍ) (he : f (pr0 z)=g (pr0 z)) :
    scalarPullback pr0 C f z=scalarPullback pr0 C g z := by
  unfold scalarPullback fieldPullback
  rw [WPNativeAmbientL2.coefficients_fromFunction,WPNativeAmbientL2.coefficients_fromFunction]
  unfold pullCoefficient localValue
  obtain ⟨j,hj⟩ := C.mem_cell (pr0 z)
  rw [WPNativeAmbientL2.family_of_mem C f _ _ _ hj,
    WPNativeAmbientL2.family_of_mem C g _ _ _ hj,he]

theorem scalar_factor (pr0 : ℍ→Space) (C : MeasurableFrame.Cover)
    (f : Space→ℂ) (z : ℍ) :
    scalarPullback pr0 C f z=f (pr0 z)*scalarPullback pr0 C (fun _=>1) z := by
  unfold scalarPullback fieldPullback
  rw [WPNativeAmbientL2.coefficients_fromFunction,WPNativeAmbientL2.coefficients_fromFunction]
  unfold pullCoefficient localValue
  obtain ⟨j,hj⟩ := C.mem_cell (pr0 z)
  rw [WPNativeAmbientL2.family_of_mem C f _ _ _ hj,
    WPNativeAmbientL2.family_of_mem C (fun _=>1) _ _ _ hj]
  ring

theorem scalar_add (pr0 : ℍ→Space) (C : MeasurableFrame.Cover)
    (f g : Space→ℂ) (z : ℍ) :
    scalarPullback pr0 C (f+g) z=scalarPullback pr0 C f z+scalarPullback pr0 C g z := by
  rw [scalar_factor pr0 C (f+g),scalar_factor pr0 C f,scalar_factor pr0 C g]
  exact add_mul _ _ _

theorem scalar_smul (pr0 : ℍ→Space) (C : MeasurableFrame.Cover)
    (a : ℂ) (f : Space→ℂ) (z : ℍ) :
    scalarPullback pr0 C (a • f) z=a*scalarPullback pr0 C f z := by
  rw [scalar_factor pr0 C (a • f),scalar_factor pr0 C f]
  exact mul_assoc _ _ _

theorem upperCell_cover (pr0 : ℍ→Space) (C : MeasurableFrame.Cover) :
    (⋃ j,upperCell pr0 C j)=univ := by
  apply eq_univ_of_forall
  intro z
  obtain ⟨j,hj⟩ := C.mem_cell (pr0 z)
  exact mem_iUnion.mpr ⟨j,hj⟩

variable (Γ0 : Subgroup (ℍ≃ᵢℍ)) (h0 : LocalDisjoint Γ0)
    (pr0 : ℍ→Space) (e0 : Ambient Γ0≃ₜSpace)
    (ep0 : ∀ z,e0 (ambientProjection Γ0 z)=pr0 z)
    (C : MeasurableFrame.Cover)

include ep0 in
theorem upperCell_measurable (j : Fin C.n) : MeasurableSet (upperCell pr0 C j) :=
  (C.cell_measurable j).preimage (WPNativeCoverMeasureTransport.pr_measurable Γ0 pr0 e0 ep0)

include ep0 in
theorem cellPoint_continuous (j : Fin C.n) : Continuous (cellPoint pr0 C j) := by
  have hp : Continuous (fun z : upperCell pr0 C j =>
      (⟨pr0 z.val,z.property⟩ : C.cell j)) :=
    ((WPNativeCoverMeasureTransport.pr_continuous Γ0 pr0 e0 ep0).comp
      continuous_subtypeVal).subtype_mk _
  exact (C.cellLift_continuous j).comp hp

variable (sm0 : letI := LocalMaximalityCurveModelVolume.baseMetric
    letI := ThinPartRealModel.chartedSpace Space
    IsLocalDiffeomorph Ir P ω pr0)

include sm0 in
theorem cellDifferential_continuous (j : Fin C.n) :
    Continuous (cellDifferential pr0 C j) := by
  let zstar : ℍ := ⟨I,by simp⟩
  have he : cellDifferential pr0 C j=(fun z : upperCell pr0 C j =>
      (fderiv ℝ (WPNativeCoverCoordinates.coordinateMap pr0 (C.side j) (C.kind j) zstar)
        (z.val:ℂ)) 1) := by
    funext z
    rw [WPNativeCoverCoordinates.coordinateMap_fderiv pr0 sm0
      (C.side j) (C.kind j) zstar z.val (cellPoint pr0 C j z).property]
    rfl
  rw [he,continuous_iff_continuousAt]
  intro z
  have hv : Continuous (fun z : upperCell pr0 C j => (z.val:ℂ)) :=
    UpperHalfPlane.continuous_coe.comp continuous_subtypeVal
  have hd : ContinuousAt (fun z : upperCell pr0 C j =>
      fderiv ℝ (WPNativeCoverCoordinates.coordinateMap pr0 (C.side j) (C.kind j) zstar)
        (z.val:ℂ)) z :=
    ContinuousAt.comp (g:=fun u : ℂ=>fderiv ℝ
        (WPNativeCoverCoordinates.coordinateMap pr0 (C.side j) (C.kind j) zstar) u)
      (f:=fun z : upperCell pr0 C j=>(z.val:ℂ)) (x:=z)
      (WPNativeCoverCoordinates.coordinateMap_derivative_continuous pr0 sm0
        (C.side j) (C.kind j) zstar z.val (cellPoint pr0 C j z).property) hv.continuousAt
  exact hd.clm_apply continuousAt_const

include ep0 sm0 in
theorem localValue_measurable (mu : WPHarmonicNorm.LocalFamily)
    (hm : ∀ i k,Measurable (mu i k)) (j : Fin C.n) :
    Measurable (fun z : upperCell pr0 C j=>
      localValue pr0 mu (C.side j) (C.kind j) z.val (cellPoint pr0 C j z).property) := by
  have hd := cellDifferential_continuous pr0 C sm0 j
  exact ((hm (C.side j) (C.kind j)).comp
    (cellPoint_continuous Γ0 pr0 e0 ep0 C j).measurable).mul
    (((Complex.continuous_conj.comp hd).measurable).div hd.measurable)

variable (rho : ∀ i k,FrameRegularity.Patch i k→ℝ) (hr : FrameChange.Compatible rho)
    (hpos : ∀ i k p,0<rho i k p)
    (g0 : RiemannianBundle (fun p : Space=>TangentSpace Ir p))
    (hbase : ∀ p v w,g0.g.inner p v w=FrameChange.assembledMetric C rho p v w)
    (hg0 : ∀ (z : ℍ) (v w : TangentSpace Ir z),g0.g.inner (pr0 z)
      (mfderiv Ir Ir pr0 z v) (mfderiv Ir Ir pr0 z w)=
      ThinPartFermi.upperMetric z (ThinPartFermiCovering.realTangent z v)
        (ThinPartFermiCovering.realTangent z w))

include ep0 sm0 hr hpos hbase hg0 in
theorem pull_measurable (mu : WPHarmonicNorm.LocalFamily)
    (hc : BeltramiEnergy.Compatible mu) (hm : ∀ i k,Measurable (mu i k)) :
    Measurable (pullCoefficient pr0 mu) := by
  have hl : ∀ j,Measurable (fun z : upperCell pr0 C j=>pullCoefficient pr0 mu z.val) := by
    intro j
    have he : (fun z : upperCell pr0 C j=>pullCoefficient pr0 mu z.val)=
        (fun z : upperCell pr0 C j=>localValue pr0 mu (C.side j) (C.kind j)
          z.val (cellPoint pr0 C j z).property) := by
      funext z
      exact pull_in_chart pr0 C rho hr hpos g0 hbase hg0 mu hc
        (C.side j) (C.kind j) z.val (cellPoint pr0 C j z).property
    rw [he]
    exact localValue_measurable Γ0 pr0 e0 ep0 C sm0 mu hm j
  have agree : ∀ j k z (hj : z∈upperCell pr0 C j) (hk : z∈upperCell pr0 C k),
      (fun z : upperCell pr0 C j=>pullCoefficient pr0 mu z.val) ⟨z,hj⟩=
      (fun z : upperCell pr0 C k=>pullCoefficient pr0 mu z.val) ⟨z,hk⟩ := by
    intros;rfl
  have he : pullCoefficient pr0 mu=Set.liftCover (upperCell pr0 C)
      (fun j z=>pullCoefficient pr0 mu z.val) agree (upperCell_cover pr0 C) := by
    funext z
    obtain ⟨j,hj⟩ := C.mem_cell (pr0 z)
    exact (Set.liftCover_of_mem (S:=upperCell pr0 C) (f:=fun j z=>pullCoefficient pr0 mu z.val)
      (hf:=agree) (hS:=upperCell_cover pr0 C) hj).symm
  rw [he]
  exact measurable_liftCover _ (upperCell_measurable Γ0 pr0 e0 ep0 C) _ hl agree
    (upperCell_cover pr0 C)

include ep0 sm0 hr hpos hbase hg0 in
theorem scalar_measurable (f : Space→ℂ) (hf : Measurable f) :
    Measurable (scalarPullback pr0 C f) := by
  unfold scalarPullback fieldPullback
  rw [WPNativeAmbientL2.coefficients_fromFunction]
  exact pull_measurable Γ0 pr0 e0 ep0 C sm0 rho hr hpos g0 hbase hg0
    (WPNativeAmbientL2.family C f) (WPNativeAmbientL2.family_compatible C f)
    (WPNativeAmbientL2.family_measurable C f hf)

local notation "μ0" => LocalMaximalityCurveDensityTransport.sourceVolume g0 Γ0 h0 e0

include ep0 sm0 hg0 in
theorem scalar_ae_congr (f g : Space→ℂ) (he : f=ᵐ[μ0]g) :
    scalarPullback pr0 C f=ᵐ[(volume : Measure ℍ)]scalarPullback pr0 C g := by
  filter_upwards [WPNativeCoverMeasureTransport.ae_eq_pullback Γ0 h0 pr0 e0 ep0
    g0 sm0 hg0 f g he] with z hz
  exact scalar_locality pr0 C f g z hz

include ep0 sm0 hr hpos hbase hg0 in
theorem scalar_aestronglyMeasurable (f : Space→ℂ) (hf : AEStronglyMeasurable f μ0) :
    AEStronglyMeasurable (scalarPullback pr0 C f) (volume : Measure ℍ) := by
  have hm : AEStronglyMeasurable (scalarPullback pr0 C (hf.mk f))
      (volume : Measure ℍ) := (scalar_measurable Γ0 pr0 e0 ep0 C sm0 rho hr hpos g0 hbase hg0
    (hf.mk f) hf.measurable_mk).aestronglyMeasurable
  exact hm.congr (scalar_ae_congr Γ0 h0 pr0 e0 ep0 C sm0 g0 hg0 (hf.mk f) f hf.ae_eq_mk.symm)

include ep0 sm0 hr hpos hbase hg0 in
theorem scalar_ae_bound (f : Lp ℂ ∞ μ0) :
    ∀ᵐ z∂(volume : Measure ℍ),‖scalarPullback pr0 C f z‖≤‖f‖ := by
  filter_upwards [WPNativeCoverMeasureTransport.ae_norm_bound Γ0 h0 pr0 e0 ep0 g0 sm0 hg0
    f ‖f‖ (WPNativeLInfinityProjection.input_bound μ0 f)] with z hz
  rw [scalar_norm_at pr0 C rho hr hpos g0 hbase hg0 f z]
  exact hz

include ep0 sm0 hr hpos hbase hg0 in
theorem scalar_memLp (f : Lp ℂ ∞ μ0) :
    MemLp (scalarPullback pr0 C f) ∞ (volume : Measure ℍ) :=
  memLp_top_of_bound (scalar_aestronglyMeasurable Γ0 h0 pr0 e0 ep0 C sm0 rho hr hpos
    g0 hbase hg0 f (Lp.aestronglyMeasurable f)) ‖f‖
    (scalar_ae_bound Γ0 h0 pr0 e0 ep0 C sm0 rho hr hpos g0 hbase hg0 f)

/-- Actual upstairs L-infinity quotient class for EVERY source class. -/
def toUpper (f : Lp ℂ ∞ μ0) : Lp ℂ ∞ (volume : Measure ℍ) :=
  (scalar_memLp Γ0 h0 pr0 e0 ep0 C sm0 rho hr hpos g0 hbase hg0 f).toLp
    (scalarPullback pr0 C f)

theorem toUpper_ae (f : Lp ℂ ∞ μ0) :
    (toUpper Γ0 h0 pr0 e0 ep0 C sm0 rho hr hpos g0 hbase hg0 f : ℍ→ℂ)=ᵐ[volume]
      scalarPullback pr0 C f := MemLp.coeFn_toLp _

include ep0 sm0 hr hpos hbase hg0 in
theorem toUpper_representation (f : Lp ℂ ∞ μ0) (r : Space→ℂ) (he : r=ᵐ[μ0]f) :
    (toUpper Γ0 h0 pr0 e0 ep0 C sm0 rho hr hpos g0 hbase hg0 f : ℍ→ℂ)=ᵐ[volume]
      scalarPullback pr0 C r :=
  (toUpper_ae Γ0 h0 pr0 e0 ep0 C sm0 rho hr hpos g0 hbase hg0 f).trans
    (scalar_ae_congr Γ0 h0 pr0 e0 ep0 C sm0 g0 hg0 r f he).symm

theorem toUpper_bound (f : Lp ℂ ∞ μ0) :
    ‖toUpper Γ0 h0 pr0 e0 ep0 C sm0 rho hr hpos g0 hbase hg0 f‖≤‖f‖ := by
  rw [toUpper,Lp.norm_toLp]
  apply ENNReal.toReal_le_of_le_ofReal (norm_nonneg _)
  rw [eLpNorm_exponent_top (scalar_aestronglyMeasurable Γ0 h0 pr0 e0 ep0 C sm0 rho hr hpos
    g0 hbase hg0 f (Lp.aestronglyMeasurable f))]
  exact eLpNormEssSup_le_of_ae_bound
    (scalar_ae_bound Γ0 h0 pr0 e0 ep0 C sm0 rho hr hpos g0 hbase hg0 f)

/-- Linearity is proved through actual AE representative laws, not pointwise Lp representatives. -/
def toUpperLinear : Lp ℂ ∞ μ0 →ₗ[ℂ] Lp ℂ ∞ (volume : Measure ℍ) where
  toFun := toUpper Γ0 h0 pr0 e0 ep0 C sm0 rho hr hpos g0 hbase hg0
  map_add' f g := by
    apply Lp.ext
    filter_upwards [toUpper_ae Γ0 h0 pr0 e0 ep0 C sm0 rho hr hpos g0 hbase hg0 (f+g),
      Lp.coeFn_add (toUpper Γ0 h0 pr0 e0 ep0 C sm0 rho hr hpos g0 hbase hg0 f)
        (toUpper Γ0 h0 pr0 e0 ep0 C sm0 rho hr hpos g0 hbase hg0 g),
      toUpper_ae Γ0 h0 pr0 e0 ep0 C sm0 rho hr hpos g0 hbase hg0 f,
      toUpper_ae Γ0 h0 pr0 e0 ep0 C sm0 rho hr hpos g0 hbase hg0 g,
      scalar_ae_congr Γ0 h0 pr0 e0 ep0 C sm0 g0 hg0
        ((f+g : Lp ℂ ∞ μ0) : Space→ℂ) ((f : Space→ℂ)+(g : Space→ℂ)) (Lp.coeFn_add f g)]
      with z ha hc hd he hf
    change (toUpper Γ0 h0 pr0 e0 ep0 C sm0 rho hr hpos g0 hbase hg0 (f+g)) z=
      ((toUpper Γ0 h0 pr0 e0 ep0 C sm0 rho hr hpos g0 hbase hg0 f)+
        (toUpper Γ0 h0 pr0 e0 ep0 C sm0 rho hr hpos g0 hbase hg0 g)) z
    rw [ha,hf,scalar_add,hc]
    simp only [Pi.add_apply,hd,he]
  map_smul' a f := by
    apply Lp.ext
    filter_upwards [toUpper_ae Γ0 h0 pr0 e0 ep0 C sm0 rho hr hpos g0 hbase hg0 (a • f),
      Lp.coeFn_smul a (toUpper Γ0 h0 pr0 e0 ep0 C sm0 rho hr hpos g0 hbase hg0 f),
      toUpper_ae Γ0 h0 pr0 e0 ep0 C sm0 rho hr hpos g0 hbase hg0 f,
      scalar_ae_congr Γ0 h0 pr0 e0 ep0 C sm0 g0 hg0
        ((a • f : Lp ℂ ∞ μ0) : Space→ℂ) (a • (f : Space→ℂ)) (Lp.coeFn_smul a f)]
      with z ha hb hc hd
    change (toUpper Γ0 h0 pr0 e0 ep0 C sm0 rho hr hpos g0 hbase hg0 (a • f)) z=
      (a • toUpper Γ0 h0 pr0 e0 ep0 C sm0 rho hr hpos g0 hbase hg0 f) z
    rw [ha,hd,scalar_smul,hb]
    simp only [Pi.smul_apply,smul_eq_mul,hc]

def toUpperCLM : Lp ℂ ∞ μ0 →L[ℂ] Lp ℂ ∞ (volume : Measure ℍ) :=
  (toUpperLinear Γ0 h0 pr0 e0 ep0 C sm0 rho hr hpos g0 hbase hg0).mkContinuous 1
    (fun f=>by
      change ‖toUpper Γ0 h0 pr0 e0 ep0 C sm0 rho hr hpos g0 hbase hg0 f‖≤1*‖f‖
      simpa only [one_mul] using
        toUpper_bound Γ0 h0 pr0 e0 ep0 C sm0 rho hr hpos g0 hbase hg0 f)

theorem toUpperCLM_norm :
    ‖toUpperCLM Γ0 h0 pr0 e0 ep0 C sm0 rho hr hpos g0 hbase hg0‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  change ‖toUpper Γ0 h0 pr0 e0 ep0 C sm0 rho hr hpos g0 hbase hg0 f‖≤1*‖f‖
  simpa only [one_mul] using toUpper_bound Γ0 h0 pr0 e0 ep0 C sm0 rho hr hpos g0 hbase hg0 f

theorem toUpperCLM_ball (f : Lp ℂ ∞ μ0) (hf : ‖f‖<1) :
    ‖toUpperCLM Γ0 h0 pr0 e0 ep0 C sm0 rho hr hpos g0 hbase hg0 f‖<1 :=
  (toUpper_bound Γ0 h0 pr0 e0 ep0 C sm0 rho hr hpos g0 hbase hg0 f).trans_lt hf

end Bolza.WPNativeAmbientCoefficientAE

run_cmd do
  for n in [
      ``Bolza.WPNativeAmbientCoefficientAE.upperCell,
      ``Bolza.WPNativeAmbientCoefficientAE.cellPoint,
      ``Bolza.WPNativeAmbientCoefficientAE.cellDifferential,
      ``Bolza.WPNativeAmbientCoefficientAE.scalar_locality,
      ``Bolza.WPNativeAmbientCoefficientAE.scalar_factor,
      ``Bolza.WPNativeAmbientCoefficientAE.scalar_add,
      ``Bolza.WPNativeAmbientCoefficientAE.scalar_smul,
      ``Bolza.WPNativeAmbientCoefficientAE.upperCell_cover,
      ``Bolza.WPNativeAmbientCoefficientAE.upperCell_measurable,
      ``Bolza.WPNativeAmbientCoefficientAE.cellPoint_continuous,
      ``Bolza.WPNativeAmbientCoefficientAE.cellDifferential_continuous,
      ``Bolza.WPNativeAmbientCoefficientAE.localValue_measurable,
      ``Bolza.WPNativeAmbientCoefficientAE.pull_measurable,
      ``Bolza.WPNativeAmbientCoefficientAE.scalar_measurable,
      ``Bolza.WPNativeAmbientCoefficientAE.scalar_ae_congr,
      ``Bolza.WPNativeAmbientCoefficientAE.scalar_aestronglyMeasurable,
      ``Bolza.WPNativeAmbientCoefficientAE.scalar_ae_bound,
      ``Bolza.WPNativeAmbientCoefficientAE.scalar_memLp,
      ``Bolza.WPNativeAmbientCoefficientAE.toUpper,
      ``Bolza.WPNativeAmbientCoefficientAE.toUpper_ae,
      ``Bolza.WPNativeAmbientCoefficientAE.toUpper_representation,
      ``Bolza.WPNativeAmbientCoefficientAE.toUpper_bound,
      ``Bolza.WPNativeAmbientCoefficientAE.toUpperLinear,
      ``Bolza.WPNativeAmbientCoefficientAE.toUpperCLM,
      ``Bolza.WPNativeAmbientCoefficientAE.toUpperCLM_norm,
      ``Bolza.WPNativeAmbientCoefficientAE.toUpperCLM_ball] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

#print axioms Bolza.WPNativeAmbientCoefficientAE.upperCell
#print axioms Bolza.WPNativeAmbientCoefficientAE.cellPoint
#print axioms Bolza.WPNativeAmbientCoefficientAE.cellDifferential
#print axioms Bolza.WPNativeAmbientCoefficientAE.scalar_locality
#print axioms Bolza.WPNativeAmbientCoefficientAE.scalar_factor
#print axioms Bolza.WPNativeAmbientCoefficientAE.scalar_add
#print axioms Bolza.WPNativeAmbientCoefficientAE.scalar_smul
#print axioms Bolza.WPNativeAmbientCoefficientAE.upperCell_cover
#print axioms Bolza.WPNativeAmbientCoefficientAE.upperCell_measurable
#print axioms Bolza.WPNativeAmbientCoefficientAE.cellPoint_continuous
#print axioms Bolza.WPNativeAmbientCoefficientAE.cellDifferential_continuous
#print axioms Bolza.WPNativeAmbientCoefficientAE.localValue_measurable
#print axioms Bolza.WPNativeAmbientCoefficientAE.pull_measurable
#print axioms Bolza.WPNativeAmbientCoefficientAE.scalar_measurable
#print axioms Bolza.WPNativeAmbientCoefficientAE.scalar_ae_congr
#print axioms Bolza.WPNativeAmbientCoefficientAE.scalar_aestronglyMeasurable
#print axioms Bolza.WPNativeAmbientCoefficientAE.scalar_ae_bound
#print axioms Bolza.WPNativeAmbientCoefficientAE.scalar_memLp
#print axioms Bolza.WPNativeAmbientCoefficientAE.toUpper
#print axioms Bolza.WPNativeAmbientCoefficientAE.toUpper_ae
#print axioms Bolza.WPNativeAmbientCoefficientAE.toUpper_representation
#print axioms Bolza.WPNativeAmbientCoefficientAE.toUpper_bound
#print axioms Bolza.WPNativeAmbientCoefficientAE.toUpperLinear
#print axioms Bolza.WPNativeAmbientCoefficientAE.toUpperCLM
#print axioms Bolza.WPNativeAmbientCoefficientAE.toUpperCLM_norm
#print axioms Bolza.WPNativeAmbientCoefficientAE.toUpperCLM_ball
