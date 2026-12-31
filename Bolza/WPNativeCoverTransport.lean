/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.WPNativeHarmonicProjection
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
namespace Bolza.WPNativeCoverTransport
open Complex Metric Set Topology Filter Bundle MeasureTheory
open scoped ContDiff Manifold ComplexConjugate UpperHalfPlane ENNReal
open GluedCurve CurveAtlas LocalConformalFrame FrameChange
attribute [local instance] WPNativeBeltramiComplex.fieldAddCommGroup
attribute [local instance] WPNativeBeltramiComplex.complexModule
local notation "Ir" => 𝓘(ℝ,ℂ)
local notation "P" => 𝓘(ℝ,ThinPartFermi.Plane)
section GenericMeasure
variable {X : Type*} [MeasurableSpace X] (vol : Measure X)
    (q : X → ℂ) (hq : Measurable q) (hu : ∀ x, ‖q x‖=1)
include hq hu in
theorem unit_memLp (f : Lp ℂ 2 vol) : MemLp (fun x => q x*f x) 2 vol :=
  (Lp.memLp f).congr_norm (hq.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
    (Eventually.of_forall (fun x => by rw [norm_mul,hu x,one_mul]))
def unit_mulLp (f : Lp ℂ 2 vol) : Lp ℂ 2 vol := (unit_memLp vol q hq hu f).toLp (fun x => q x*f x)
theorem unit_ae (f : Lp ℂ 2 vol) : (unit_mulLp vol q hq hu f : X → ℂ)=ᵐ[vol] fun x => q x*f x :=
  (unit_memLp vol q hq hu f).coeFn_toLp
theorem unit_add (f g : Lp ℂ 2 vol) : unit_mulLp vol q hq hu (f+g)=unit_mulLp vol q hq hu f+unit_mulLp vol q hq hu g := by
  apply Lp.ext
  filter_upwards [unit_ae vol q hq hu (f+g),unit_ae vol q hq hu f,unit_ae vol q hq hu g,Lp.coeFn_add f g,
    Lp.coeFn_add (unit_mulLp vol q hq hu f) (unit_mulLp vol q hq hu g)] with x h0 hf hg hs ht
  rw [h0,ht,hs]
  simp only [Pi.add_apply]
  rw [hf,hg,mul_add]
theorem unit_smul (a : ℂ) (f : Lp ℂ 2 vol) : unit_mulLp vol q hq hu (a • f)=a • unit_mulLp vol q hq hu f := by
  apply Lp.ext
  filter_upwards [unit_ae vol q hq hu (a • f),unit_ae vol q hq hu f,Lp.coeFn_smul a f,
    Lp.coeFn_smul a (unit_mulLp vol q hq hu f)] with x h0 hf hs ht
  rw [h0,ht,hs]
  simp only [Pi.smul_apply,smul_eq_mul]
  rw [hf]
  ring
theorem unit_norm (f : Lp ℂ 2 vol) : ‖unit_mulLp vol q hq hu f‖=‖f‖ := by
  apply le_antisymm
  · apply Lp.norm_le_norm_of_ae_le
    filter_upwards [unit_ae vol q hq hu f] with x hx
    rw [hx,norm_mul,hu x,one_mul]
  · apply Lp.norm_le_norm_of_ae_le
    filter_upwards [unit_ae vol q hq hu f] with x hx
    rw [hx,norm_mul,hu x,one_mul]
theorem unit_inverse (f : Lp ℂ 2 vol) :
    unit_mulLp vol (fun x => conj (q x)) (Complex.continuous_conj.measurable.comp hq) (fun x => by simp [hu x]) (unit_mulLp vol q hq hu f)=f := by
  apply Lp.ext
  filter_upwards [unit_ae vol (fun x => conj (q x)) (Complex.continuous_conj.measurable.comp hq) (fun x => by simp [hu x]) (unit_mulLp vol q hq hu f),unit_ae vol q hq hu f] with x h0 h1
  rw [h0,h1,← mul_assoc,Complex.conj_mul']
  simp [hu x]
def unitary : Lp ℂ 2 vol ≃ₗᵢ[ℂ] Lp ℂ 2 vol where
  toFun := unit_mulLp vol q hq hu
  invFun := unit_mulLp vol (fun x => conj (q x)) (Complex.continuous_conj.measurable.comp hq) (fun x => by simp [hu x])
  map_add' := unit_add vol q hq hu
  map_smul' := unit_smul vol q hq hu
  norm_map' := unit_norm vol q hq hu
  left_inv := unit_inverse vol q hq hu
  right_inv := by
    intro f
    have h := unit_inverse vol (fun x => conj (q x)) (Complex.continuous_conj.measurable.comp hq) (fun x => by simp [hu x]) f
    simpa only [starRingEnd_apply,star_star] using h
end GenericMeasure
section GenericProjection
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (R : Submodule ℂ E) (S : Submodule ℂ F)
    [R.HasOrthogonalProjection] [S.HasOrthogonalProjection]
    (U : E ≃ₗᵢ[ℂ] F) (h : ∀ y, y∈S ↔ U.symm y∈R)
include h in
theorem orthogonal_natural (x : E) : S.starProjection (U x)=U (R.starProjection x) := by
  apply Submodule.eq_starProjection_of_mem_orthogonal
  · exact (h _).mpr (by simpa using (R.orthogonalProjectionOnto x).property)
  · apply (S.mem_orthogonal' _).mpr
    intro y hy
    have hz := (R.mem_orthogonal' _).mp (R.sub_starProjection_mem_orthogonal x) (U.symm y) ((h y).mp hy)
    rw [← U.map_sub,← U.apply_symm_apply y,U.inner_map_map]
    exact hz
end GenericProjection
/-- Actual coordinate multipliers compose on a genuine triple overlap. -/
theorem multiplier_chain (i j t : Bool) (k l m : Kind) (p : Space)
    (hp : p∈(chart i k).source) (hq : p∈(chart j l).source) (hr : p∈(chart t m).source) :
    multiplier i t k m p=multiplier j t l m p*multiplier i j k l p := by
  let v := (coordinates i k p hp).symm 1
  have h1 := coordinates_change i j k l p hp hq v
  have h2 := coordinates_change j t l m p hq hr v
  have h3 := coordinates_change i t k m p hp hr v
  have hv : coordinates i k p hp v=1 := (coordinates i k p hp).apply_symm_apply 1
  rw [hv,mul_one] at h1 h3
  rw [h1,h3] at h2
  exact h2

theorem multiplier_refl (i : Bool) (k : Kind) (p : Space) (hp : p∈(chart i k).source) :
    multiplier i i k k p=1 := by
  have h := coordinates_change i i k k p hp hp ((coordinates i k p hp).symm 1)
  simpa using h.symm

theorem phase_chain (i j t : Bool) (k l m : Kind) (p : Space)
    (hp : p∈(chart i k).source) (hq : p∈(chart j l).source) (hr : p∈(chart t m).source) :
    phase i t k m p=phase j t l m p*phase i j k l p := by
  simp only [phase,multiplier_chain i j t k l m p hp hq hr,norm_mul,Complex.ofReal_mul,
    mul_div_mul_comm]

def jointCell (C D : MeasurableFrame.Cover) (j : Fin C.n × Fin D.n) : Set Space :=
  C.cell j.1 ∩ D.cell j.2

theorem jointCell_measurable (C D : MeasurableFrame.Cover) (j : Fin C.n × Fin D.n) :
    MeasurableSet (jointCell C D j) := (C.cell_measurable j.1).inter (D.cell_measurable j.2)

theorem jointCell_cover (C D : MeasurableFrame.Cover) : (⋃ j,jointCell C D j)=Set.univ := by
  apply Set.eq_univ_of_forall
  intro p
  obtain ⟨j,hj⟩ := C.mem_cell p
  obtain ⟨l,hl⟩ := D.mem_cell p
  exact Set.mem_iUnion.mpr ⟨(j,l),hj,hl⟩

theorem jointCell_agree (C D : MeasurableFrame.Cover) (f : ∀ j,jointCell C D j → ℂ)
    (j l : Fin C.n × Fin D.n) (p : Space) (hp : p∈jointCell C D j) (hq : p∈jointCell C D l) :
    f j ⟨p,hp⟩=f l ⟨p,hq⟩ := by
  have h1 : j.1=l.1 := by
    by_contra h
    exact Set.disjoint_left.mp (C.cell_disjoint h) hp.1 hq.1
  have h2 : j.2=l.2 := by
    by_contra h
    exact Set.disjoint_left.mp (D.cell_disjoint h) hp.2 hq.2
  have h : j=l := Prod.ext h1 h2
  subst l
  rfl

/-- Actual overlap lift of a joint Borel cell. -/
def jointLift (C D : MeasurableFrame.Cover) (j : Fin C.n × Fin D.n)
    (p : jointCell C D j) : OverlapTransport.Overlap (C.side j.1) (D.side j.2) (C.kind j.1) (D.kind j.2) :=
  ⟨p.val,(C.cellLift j.1 ⟨p.val,p.property.1⟩).property,
    (D.cellLift j.2 ⟨p.val,p.property.2⟩).property⟩

theorem jointLift_continuous (C D : MeasurableFrame.Cover) (j : Fin C.n × Fin D.n) :
    Continuous (jointLift C D j) := continuous_subtypeVal.subtype_mk _

def cellPhase (C D : MeasurableFrame.Cover) (j : Fin C.n × Fin D.n) (p : jointCell C D j) : ℂ :=
  (conj (phase (C.side j.1) (D.side j.2) (C.kind j.1) (D.kind j.2) p.val))^2

/-- Unit coefficient phase from the first selected frame to the second. -/
def coefficientPhase (C D : MeasurableFrame.Cover) : Space → ℂ :=
  Set.liftCover (jointCell C D) (cellPhase C D) (jointCell_agree C D _) (jointCell_cover C D)

theorem coefficientPhase_of_mem (C D : MeasurableFrame.Cover) {j : Fin C.n} {l : Fin D.n}
    {p : Space} (hp : p∈C.cell j) (hq : p∈D.cell l) :
    coefficientPhase C D p=(conj (phase (C.side j) (D.side l) (C.kind j) (D.kind l) p))^2 :=
  Set.liftCover_of_mem (S := jointCell C D) (f := cellPhase C D)
    (hf := jointCell_agree C D _) (hS := jointCell_cover C D)
    (show p∈jointCell C D (j,l) from ⟨hp,hq⟩)

theorem coefficientPhase_measurable (C D : MeasurableFrame.Cover) : Measurable (coefficientPhase C D) := by
  apply measurable_liftCover _ (jointCell_measurable C D) _ _ (jointCell_agree C D _) (jointCell_cover C D)
  intro j
  exact (Complex.continuous_conj.comp
    ((OverlapTransport.phase_continuous _ _ _ _).comp (jointLift_continuous C D j))).measurable.pow_const 2

theorem coefficientPhase_norm (C D : MeasurableFrame.Cover) (p : Space) : ‖coefficientPhase C D p‖=1 := by
  obtain ⟨j,hj⟩ := C.mem_cell p
  obtain ⟨l,hl⟩ := D.mem_cell p
  rw [coefficientPhase_of_mem C D hj hl,norm_pow,norm_conj,
    phase_norm _ _ _ _ p (C.cellLift j ⟨p,hj⟩).property (D.cellLift l ⟨p,hl⟩).property]
  norm_num

theorem selected_transport (C D : MeasurableFrame.Cover)
    (mu : ∀ i k,FrameRegularity.Patch i k → ℂ) (hc : BeltramiEnergy.Compatible mu) (p : Space) :
    BeltramiEnergy.selected D mu p=coefficientPhase C D p*BeltramiEnergy.selected C mu p := by
  obtain ⟨j,hj⟩ := C.mem_cell p
  obtain ⟨l,hl⟩ := D.mem_cell p
  rw [coefficientPhase_of_mem C D hj hl,BeltramiEnergy.selected_of_mem C mu hj,
    BeltramiEnergy.selected_of_mem D mu hl]
  exact (hc _ _ _ _ p (C.cellLift j ⟨p,hj⟩).property (D.cellLift l ⟨p,hl⟩).property).trans (mul_comm _ _)

theorem coefficientPhase_refl (C : MeasurableFrame.Cover) (p : Space) : coefficientPhase C C p=1 := by
  obtain ⟨j,hj⟩ := C.mem_cell p
  rw [coefficientPhase_of_mem C C hj hj]
  unfold phase
  rw [multiplier_refl (C.side j) (C.kind j) p (C.cellLift j ⟨p,hj⟩).property]
  norm_num

theorem coefficientPhase_chain (C D E : MeasurableFrame.Cover) (p : Space) :
    coefficientPhase D E p*coefficientPhase C D p=coefficientPhase C E p := by
  obtain ⟨j,hj⟩ := C.mem_cell p
  obtain ⟨l,hl⟩ := D.mem_cell p
  obtain ⟨t,ht⟩ := E.mem_cell p
  rw [coefficientPhase_of_mem D E hl ht,coefficientPhase_of_mem C D hj hl,
    coefficientPhase_of_mem C E hj ht,
    phase_chain _ _ _ _ _ _ p (C.cellLift j ⟨p,hj⟩).property
      (D.cellLift l ⟨p,hl⟩).property (E.cellLift t ⟨p,ht⟩).property]
  simp [mul_pow]

theorem coefficientPhase_inverse (C D : MeasurableFrame.Cover) (p : Space) :
    coefficientPhase D C p*coefficientPhase C D p=1 := by
  rw [coefficientPhase_chain,coefficientPhase_refl]

/-- Actual Borel frame change on scalar L2 for the SAME measure. -/
def coverUnitary (C D : MeasurableFrame.Cover) (vol : Measure Space) : Lp ℂ 2 vol ≃ₗᵢ[ℂ] Lp ℂ 2 vol :=
  unitary vol (coefficientPhase C D) (coefficientPhase_measurable C D) (coefficientPhase_norm C D)

theorem coverUnitary_ae (C D : MeasurableFrame.Cover) (vol : Measure Space) (f : Lp ℂ 2 vol) :
    (coverUnitary C D vol f : Space → ℂ)=ᵐ[vol] fun p => coefficientPhase C D p*f p :=
  unit_ae vol (coefficientPhase C D) (coefficientPhase_measurable C D) (coefficientPhase_norm C D) f

theorem coverUnitary_refl (C : MeasurableFrame.Cover) (vol : Measure Space) (f : Lp ℂ 2 vol) :
    coverUnitary C C vol f=f := by
  apply Lp.ext
  filter_upwards [coverUnitary_ae C C vol f] with p hp
  simpa [coefficientPhase_refl] using hp

theorem coverUnitary_chain (C D E : MeasurableFrame.Cover) (vol : Measure Space) (f : Lp ℂ 2 vol) :
    coverUnitary D E vol (coverUnitary C D vol f)=coverUnitary C E vol f := by
  apply Lp.ext
  filter_upwards [coverUnitary_ae D E vol (coverUnitary C D vol f),coverUnitary_ae C D vol f,
    coverUnitary_ae C E vol f] with p h1 h2 h3
  rw [h1,h2,h3,← mul_assoc,coefficientPhase_chain]

theorem coverUnitary_inverse (C D : MeasurableFrame.Cover) (vol : Measure Space) (f : Lp ℂ 2 vol) :
    coverUnitary D C vol (coverUnitary C D vol f)=f := by
  rw [coverUnitary_chain,coverUnitary_refl]

theorem coverUnitary_symm (C D : MeasurableFrame.Cover) (vol : Measure Space) :
    (coverUnitary C D vol).symm=coverUnitary D C vol := by
  apply LinearIsometryEquiv.ext
  intro f
  apply (coverUnitary C D vol).injective
  rw [(coverUnitary C D vol).apply_symm_apply,coverUnitary_inverse]

/-- The second cover's metric identity is derived from actual overlap compatibility. -/
theorem metric_transfer (C D : MeasurableFrame.Cover)
    (rho : ∀ i k,FrameRegularity.Patch i k → ℝ) (hr : FrameChange.Compatible rho)
    (g0 : RiemannianBundle (fun p : Space => TangentSpace Ir p))
    (hbase : ∀ p v w,g0.g.inner p v w=FrameChange.assembledMetric C rho p v w) :
    ∀ p v w,g0.g.inner p v w=FrameChange.assembledMetric D rho p v w := by
  intro p v w
  rw [hbase,FrameChange.assembledMetric_independent C D rho hr p]
section Native
variable (C D : MeasurableFrame.Cover) (rho : ∀ i k,FrameRegularity.Patch i k → ℝ)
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
local notation "K" => WPNativeBeltramiComplex.fields rho
local notation "A" => Lp ℂ 2 μ0
local notation "B" => metric_transfer C D rho hr g0 hbase
local notation "NC" => WPNativeBeltramiComplex.nativeNormedGroup C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys
local notation "VC" => WPNativeBeltramiComplex.nativeNormedSpace C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys
local notation "ND" => WPNativeBeltramiComplex.nativeNormedGroup D rho hr hpos hm g0 B Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys
local notation "VD" => WPNativeBeltramiComplex.nativeNormedSpace D rho hr hpos hm g0 B Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys
local notation "EC" => WPNativeHarmonicProjection.embedding C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys
local notation "ED" => WPNativeHarmonicProjection.embedding D rho hr hpos hm g0 B Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys
local notation "LC" => WPNativeHarmonicProjection.toNativeL2 C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys
local notation "LD" => WPNativeHarmonicProjection.toNativeL2 D rho hr hpos hm g0 B Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys
local notation "PC" => WPNativeHarmonicProjection.projection C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys
local notation "PD" => WPNativeHarmonicProjection.projection D rho hr hpos hm g0 B Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys
local notation "U" => coverUnitary C D μ0
include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys in
theorem embedding_transport (F : K) : letI := NC;letI := VC;U (EC F)=ED F := by
  letI := NC
  letI := VC
  have hc : (EC F : Space → ℂ)=ᵐ[μ0] BeltramiEnergy.selected C (WPNativeBeltramiField.coefficients F.val) :=
    WPNativeHarmonicProjection.toNativeL2_ae C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys F
  have hd : (ED F : Space → ℂ)=ᵐ[μ0] BeltramiEnergy.selected D (WPNativeBeltramiField.coefficients F.val) :=
    WPNativeHarmonicProjection.toNativeL2_ae D rho hr hpos hm g0 B Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys F
  apply Lp.ext
  filter_upwards [coverUnitary_ae C D μ0 (EC F),hc,hd] with p h hp hq
  rw [h,hp,hq]
  exact (selected_transport C D _ (WPNativeBeltramiField.compatible F.val F.property.1) p).symm
include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys in
theorem native_norm_independent (F : K) :
    @norm K (NC).toNorm F=@norm K (ND).toNorm F := by
  exact (WPNativeBeltramiComplex.norm_native_wp C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys F).trans
    (WPNativeBeltramiComplex.norm_native_wp D rho hr hpos hm g0 B Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys F).symm
include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys in
theorem native_range_transport (y : A) : letI := NC;letI := VC;
    y∈(LD).range ↔ (U).symm y∈(LC).range := by
  letI := NC
  letI := VC
  have ht (F : K) : U (LC F)=LD F := by
    have h := embedding_transport C D rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys F
    rw [WPNativeHarmonicProjection.embedding_apply C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys F,
      WPNativeHarmonicProjection.embedding_apply D rho hr hpos hm g0 B Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys F] at h
    exact h
  constructor
  · rintro ⟨F,rfl⟩
    refine ⟨F,?_⟩
    have h := congrArg (coverUnitary C D μ0).symm (ht F)
    simpa only [LinearIsometryEquiv.symm_apply_apply] using h
  · rintro ⟨F,hF⟩
    refine ⟨F,?_⟩
    have h := congrArg (coverUnitary C D μ0) hF
    rw [ht F,LinearIsometryEquiv.apply_symm_apply] at h
    exact h
include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys in
theorem projection_transport (x : A) : letI := NC;letI := VC;PD (U x)=PC x := by
  letI := NC
  letI : UniformSpace K := (NC).toUniformSpace
  letI := VC
  letI : @CompleteSpace K (NC).toUniformSpace := WPNativeBeltramiComplex.native_complete C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys
  letI : CompleteSpace (LC).range := WPNativeHarmonicProjection.native_range_complete C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys
  letI : CompleteSpace (LD).range := WPNativeHarmonicProjection.native_range_complete D rho hr hpos hm g0 B Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys
  have hc : LC (PC x)=(LC).range.starProjection x :=
    WPNativeHarmonicProjection.image_project (EC) x
  have hd : LD (PD (U x))=(LD).range.starProjection (U x) := by
    letI := ND
    letI : UniformSpace K := (ND).toUniformSpace
    letI := VD
    letI : @CompleteSpace K (ND).toUniformSpace := WPNativeBeltramiComplex.native_complete D rho hr hpos hm g0 B Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys
    exact WPNativeHarmonicProjection.image_project (ED) (U x)
  have hinj : Function.Injective (LD) := by
    letI := ND
    letI := VD
    exact (ED).injective
  apply hinj
  rw [hd,orthogonal_natural (LC).range (LD).range U
    (native_range_transport C D rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys) x,← hc]
  exact embedding_transport C D rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys (PC x)
end Native
end Bolza.WPNativeCoverTransport

run_cmd do
  for n in [
      ``Bolza.WPNativeCoverTransport.unit_memLp,
      ``Bolza.WPNativeCoverTransport.unit_mulLp,
      ``Bolza.WPNativeCoverTransport.unit_ae,
      ``Bolza.WPNativeCoverTransport.unit_add,
      ``Bolza.WPNativeCoverTransport.unit_smul,
      ``Bolza.WPNativeCoverTransport.unit_norm,
      ``Bolza.WPNativeCoverTransport.unit_inverse,
      ``Bolza.WPNativeCoverTransport.unitary,
      ``Bolza.WPNativeCoverTransport.orthogonal_natural,
      ``Bolza.WPNativeCoverTransport.multiplier_chain,
      ``Bolza.WPNativeCoverTransport.multiplier_refl,
      ``Bolza.WPNativeCoverTransport.phase_chain,
      ``Bolza.WPNativeCoverTransport.jointCell,
      ``Bolza.WPNativeCoverTransport.jointCell_measurable,
      ``Bolza.WPNativeCoverTransport.jointCell_cover,
      ``Bolza.WPNativeCoverTransport.jointCell_agree,
      ``Bolza.WPNativeCoverTransport.jointLift,
      ``Bolza.WPNativeCoverTransport.jointLift_continuous,
      ``Bolza.WPNativeCoverTransport.cellPhase,
      ``Bolza.WPNativeCoverTransport.coefficientPhase,
      ``Bolza.WPNativeCoverTransport.coefficientPhase_of_mem,
      ``Bolza.WPNativeCoverTransport.coefficientPhase_measurable,
      ``Bolza.WPNativeCoverTransport.coefficientPhase_norm,
      ``Bolza.WPNativeCoverTransport.selected_transport,
      ``Bolza.WPNativeCoverTransport.coefficientPhase_refl,
      ``Bolza.WPNativeCoverTransport.coefficientPhase_chain,
      ``Bolza.WPNativeCoverTransport.coefficientPhase_inverse,
      ``Bolza.WPNativeCoverTransport.coverUnitary,
      ``Bolza.WPNativeCoverTransport.coverUnitary_ae,
      ``Bolza.WPNativeCoverTransport.coverUnitary_refl,
      ``Bolza.WPNativeCoverTransport.coverUnitary_chain,
      ``Bolza.WPNativeCoverTransport.coverUnitary_inverse,
      ``Bolza.WPNativeCoverTransport.coverUnitary_symm,
      ``Bolza.WPNativeCoverTransport.metric_transfer,
      ``Bolza.WPNativeCoverTransport.embedding_transport,
      ``Bolza.WPNativeCoverTransport.native_norm_independent,
      ``Bolza.WPNativeCoverTransport.native_range_transport,
      ``Bolza.WPNativeCoverTransport.projection_transport] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in value"

#print Bolza.WPNativeCoverTransport.unit_memLp
#print axioms Bolza.WPNativeCoverTransport.unit_memLp
#print Bolza.WPNativeCoverTransport.unit_mulLp
#print axioms Bolza.WPNativeCoverTransport.unit_mulLp
#print Bolza.WPNativeCoverTransport.unit_ae
#print axioms Bolza.WPNativeCoverTransport.unit_ae
#print Bolza.WPNativeCoverTransport.unit_add
#print axioms Bolza.WPNativeCoverTransport.unit_add
#print Bolza.WPNativeCoverTransport.unit_smul
#print axioms Bolza.WPNativeCoverTransport.unit_smul
#print Bolza.WPNativeCoverTransport.unit_norm
#print axioms Bolza.WPNativeCoverTransport.unit_norm
#print Bolza.WPNativeCoverTransport.unit_inverse
#print axioms Bolza.WPNativeCoverTransport.unit_inverse
#print Bolza.WPNativeCoverTransport.unitary
#print axioms Bolza.WPNativeCoverTransport.unitary
#print Bolza.WPNativeCoverTransport.orthogonal_natural
#print axioms Bolza.WPNativeCoverTransport.orthogonal_natural
#print Bolza.WPNativeCoverTransport.multiplier_chain
#print axioms Bolza.WPNativeCoverTransport.multiplier_chain
#print Bolza.WPNativeCoverTransport.multiplier_refl
#print axioms Bolza.WPNativeCoverTransport.multiplier_refl
#print Bolza.WPNativeCoverTransport.phase_chain
#print axioms Bolza.WPNativeCoverTransport.phase_chain
#print Bolza.WPNativeCoverTransport.jointCell
#print axioms Bolza.WPNativeCoverTransport.jointCell
#print Bolza.WPNativeCoverTransport.jointCell_measurable
#print axioms Bolza.WPNativeCoverTransport.jointCell_measurable
#print Bolza.WPNativeCoverTransport.jointCell_cover
#print axioms Bolza.WPNativeCoverTransport.jointCell_cover
#print Bolza.WPNativeCoverTransport.jointCell_agree
#print axioms Bolza.WPNativeCoverTransport.jointCell_agree
#print Bolza.WPNativeCoverTransport.jointLift
#print axioms Bolza.WPNativeCoverTransport.jointLift
#print Bolza.WPNativeCoverTransport.jointLift_continuous
#print axioms Bolza.WPNativeCoverTransport.jointLift_continuous
#print Bolza.WPNativeCoverTransport.cellPhase
#print axioms Bolza.WPNativeCoverTransport.cellPhase
#print Bolza.WPNativeCoverTransport.coefficientPhase
#print axioms Bolza.WPNativeCoverTransport.coefficientPhase
#print Bolza.WPNativeCoverTransport.coefficientPhase_of_mem
#print axioms Bolza.WPNativeCoverTransport.coefficientPhase_of_mem
#print Bolza.WPNativeCoverTransport.coefficientPhase_measurable
#print axioms Bolza.WPNativeCoverTransport.coefficientPhase_measurable
#print Bolza.WPNativeCoverTransport.coefficientPhase_norm
#print axioms Bolza.WPNativeCoverTransport.coefficientPhase_norm
#print Bolza.WPNativeCoverTransport.selected_transport
#print axioms Bolza.WPNativeCoverTransport.selected_transport
#print Bolza.WPNativeCoverTransport.coefficientPhase_refl
#print axioms Bolza.WPNativeCoverTransport.coefficientPhase_refl
#print Bolza.WPNativeCoverTransport.coefficientPhase_chain
#print axioms Bolza.WPNativeCoverTransport.coefficientPhase_chain
#print Bolza.WPNativeCoverTransport.coefficientPhase_inverse
#print axioms Bolza.WPNativeCoverTransport.coefficientPhase_inverse
#print Bolza.WPNativeCoverTransport.coverUnitary
#print axioms Bolza.WPNativeCoverTransport.coverUnitary
#print Bolza.WPNativeCoverTransport.coverUnitary_ae
#print axioms Bolza.WPNativeCoverTransport.coverUnitary_ae
#print Bolza.WPNativeCoverTransport.coverUnitary_refl
#print axioms Bolza.WPNativeCoverTransport.coverUnitary_refl
#print Bolza.WPNativeCoverTransport.coverUnitary_chain
#print axioms Bolza.WPNativeCoverTransport.coverUnitary_chain
#print Bolza.WPNativeCoverTransport.coverUnitary_inverse
#print axioms Bolza.WPNativeCoverTransport.coverUnitary_inverse
#print Bolza.WPNativeCoverTransport.coverUnitary_symm
#print axioms Bolza.WPNativeCoverTransport.coverUnitary_symm
#print Bolza.WPNativeCoverTransport.metric_transfer
#print axioms Bolza.WPNativeCoverTransport.metric_transfer
#print Bolza.WPNativeCoverTransport.embedding_transport
#print axioms Bolza.WPNativeCoverTransport.embedding_transport
#print Bolza.WPNativeCoverTransport.native_norm_independent
#print axioms Bolza.WPNativeCoverTransport.native_norm_independent
#print Bolza.WPNativeCoverTransport.native_range_transport
#print axioms Bolza.WPNativeCoverTransport.native_range_transport
#print Bolza.WPNativeCoverTransport.projection_transport
#print axioms Bolza.WPNativeCoverTransport.projection_transport
