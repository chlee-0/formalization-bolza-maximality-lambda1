/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartLocalRigidity

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartGlobalRigidity
open Topology MeasureTheory Set Filter Metric
open scoped UpperHalfPlane ENNReal ContDiff
open ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts ThinPartAmbientDivergence
open ThinPartAmbientScalarH1

/-- Nonempty open overlaps identify actual a.e. scalar constants. -/
theorem overlap_constant {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} [μ.IsOpenPosMeasure] (f : X → ℝ) {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hne : (U ∩ V).Nonempty) {c d : ℝ}
    (hc : ∀ᵐ x ∂μ.restrict U, f x = c) (hd : ∀ᵐ x ∂μ.restrict V, f x = d) : c = d := by
  have he : ∀ᵐ x ∂μ.restrict (U ∩ V), c = d := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left hc,
      ae_restrict_of_ae_restrict_of_subset inter_subset_right hd] with x hxc hxd
    exact hxc.symm.trans hxd
  obtain ⟨x,hx,heq⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    ((hU.inter hV).measure_ne_zero μ hne) he
  exact heq

/-- Local a.e. constants glue globally on a connected second countable full-support measure space. -/
theorem ae_constant_of_local {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [PreconnectedSpace X] [MeasurableSpace X] {μ : Measure X} [μ.IsOpenPosMeasure]
    (f : X → ℝ)
    (hf : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∃ c : ℝ, ∀ᵐ y ∂μ.restrict U, f y = c) :
    ∃ c : ℝ, ∀ᵐ x ∂μ, f x = c := by
  choose U hU hx c hc using hf
  have hl : IsLocallyConstant c := by
    rw [IsLocallyConstant.iff_exists_open]
    intro x
    refine ⟨U x,hU x,hx x,?_⟩
    intro y hy
    exact overlap_constant f (hU y) (hU x) ⟨y,hx y,hy⟩ (hc y) (hc x)
  obtain ⟨d,hd⟩ := hl.exists_eq_const
  have hcov : (univ : Set X) ⊆ ⋃ x : X, U x := by
    intro x _
    exact mem_iUnion.mpr ⟨x,hx x⟩
  obtain ⟨S,hS,hcover⟩ := isLindelof_univ.elim_countable_subcover U hU hcov
  have hwhole : (⋃ x ∈ S, U x) = univ := Subset.antisymm (subset_univ _) hcover
  refine ⟨d,?_⟩
  have hae : ∀ᵐ y ∂μ.restrict (⋃ x ∈ S, U x), f y = d := by
    rw [ae_restrict_biUnion_iff U hS]
    intro x _
    have he : c x = d := congrFun hd x
    simpa only [he] using hc x
  simpa only [hwhole,Measure.restrict_univ] using hae

/-- A measure-preserving map reflects scalar a.e. constants for genuine measurable L2 classes. -/
theorem ae_constant_of_measurePreserving {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {T : X → Y} (hT : MeasurePreserving T μ ν)
    (f : Y → ℝ) (hf : AEMeasurable f ν) (c : ℝ)
    (hc : ∀ᵐ x ∂μ, f (T x) = c) : ∀ᵐ y ∂ν, f y = c := by
  let g : Y → ℝ := hf.mk f
  have hgm : Measurable g := hf.measurable_mk
  have hg : ∀ᵐ x ∂μ, g (T x) = c := by
    filter_upwards [hT.quasiMeasurePreserving.ae hf.ae_eq_mk,hc] with x hx hxc
    exact hx.symm.trans hxc
  have hg' : ∀ᵐ y ∂ν, g y = c := by
    rw [← hT.map_eq]
    exact (ae_map_iff hT.measurable.aemeasurable
      (measurableSet_eq_fun hgm measurable_const)).mpr hg
  filter_upwards [hf.ae_eq_mk,hg'] with y hy hyc using hy.trans hyc

variable (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)

/-- An actual coordinate ball determines an open ambient neighborhood. -/
def chartBall (z : ℍ) (a : Plane) (r : ℝ) : Set (Ambient Γ) :=
  (localChart Γ h z).source ∩ (localChart Γ h z) ⁻¹' ball a r

theorem chartBall_open (z : ℍ) (a : Plane) (r : ℝ) : IsOpen (chartBall Γ h z a r) :=
  (localChart Γ h z).isOpen_inter_preimage isOpen_ball

include ha in
/-- Restrict the actual Gram-chart law to the actual smaller coordinate ball. -/
theorem chartBall_measurePreserving (z : ℍ) (a : Plane) (r : ℝ)
    (hs : ball a r ⊆ (localChart Γ h z).target) :
    MeasurePreserving (localChart Γ h z).symm
      (ThinPartAmbientVolume.coordinateVolume.restrict (ball a r))
      ((ThinPartAmbientVolume.metricVolume Γ h).restrict (chartBall Γ h z a r)) := by
  let e := localChart Γ h z
  let U := chartBall Γ h z a r
  have hU : MeasurableSet U := (chartBall_open Γ h z a r).measurableSet
  have hUs : U ⊆ e.source := inter_subset_left
  have he : e.target ∩ e.symm ⁻¹' U = ball a r := by
    ext p
    constructor
    · rintro ⟨hp,hpq⟩
      have hh := hpq.2
      change e (e.symm p) ∈ ball a r at hh
      rwa [e.right_inv hp] at hh
    · intro hp
      have hpt := hs hp
      refine ⟨hpt,e.map_target hpt,?_⟩
      change e (e.symm p) ∈ ball a r
      rwa [e.right_inv hpt]
  have hm := congrArg (fun μ : Measure (Ambient Γ) => μ.restrict U)
    (ThinPartAmbientVolume.metricVolume_chart Γ h ha z)
  rw [Measure.restrict_restrict hU,inter_eq_left.mpr hUs,
    ThinPartAmbientVolume.chartMeasure_restrict Γ h z U hU,he] at hm
  exact ⟨(ThinPartAmbientVolume.inverseChart_continuous Γ h z).measurable,hm.symm⟩

/-- Actual cosh-Gram density preserves coordinate null sets on any ball. -/
theorem coordinate_ae_of_ae (s : Set Plane) {p : Plane → Prop}
    (hp : ∀ᵐ x ∂(volume : Measure Plane).restrict s, p x) :
    ∀ᵐ x ∂ThinPartAmbientVolume.coordinateVolume.restrict s, p x := by
  have hac : ThinPartAmbientVolume.coordinateVolume ≪ (volume : Measure Plane) := by
    rw [ThinPartAmbientVolume.coordinateVolume_eq,ThinPartFermiVolume.area]
    exact withDensity_absolutelyContinuous _ _
  exact hp.filter_mono (hac.restrict s).ae_le

include ha in
/-- The proved coordinate a.e. constant is an actual ambient-volume local constant. -/
theorem chart_constant_ambient (z : ℍ) (a : Plane) (r : ℝ)
    (hs : ball a r ⊆ (localChart Γ h z).target)
    (f : ThinPartAmbientWeakGraph.Scalar Γ h) (c : ℝ)
    (hc : ∀ᵐ p ∂volume.restrict (ball a r), f (projection Γ p) = c) :
    ∀ᵐ q ∂(ThinPartAmbientVolume.metricVolume Γ h).restrict (chartBall Γ h z a r), f q = c := by
  apply ae_constant_of_measurePreserving (chartBall_measurePreserving Γ h ha z a r hs)
    f (Lp.memLp f).aestronglyMeasurable.aemeasurable.restrict c
  have he : ((localChart Γ h z).symm : Plane → Ambient Γ) = projection Γ :=
    funext (localChart_symm Γ h z)
  rw [he]
  exact coordinate_ae_of_ae (ball a r) hc

variable (C : ThinPartAmbientL2.Cover Γ h)

/-- Actual zero-gradient H1 values have open ambient neighborhoods with a.e. constant values. -/
theorem zero_gradient_ambient_near (u : ScalarH1 C ha)
    (hu : ∀ᵐ q ∂ThinPartAmbientVolume.metricVolume Γ h, gradient C ha u q = 0)
    (q : Ambient Γ) : ∃ U : Set (Ambient Γ), IsOpen U ∧ q ∈ U ∧
      ∃ c : ℝ, ∀ᵐ y ∂(ThinPartAmbientVolume.metricVolume Γ h).restrict U, value C ha u y = c := by
  let z := q.out
  let e := localChart Γ h z
  have hq : q ∈ e.source := by
    have hh := localChart_cover Γ h z
    simpa only [z,ambientProjection,Quotient.out_eq] using hh
  obtain ⟨r,hr,hs,c,hc⟩ := ThinPartLocalRigidity.zero_gradient_chart_near Γ h ha C u hu z
    (e q) (e.map_source hq)
  refine ⟨chartBall Γ h z (e q) r,chartBall_open Γ h z (e q) r,
    ⟨hq,mem_ball_self hr⟩,c,?_⟩
  apply chart_constant_ambient Γ h ha z (e q) r _ (value C ha u) c hc
  exact (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))).trans hs

include h ha in
/-- Original-topology quotient connectedness follows from the actual continuous surjective projection. -/
theorem ambient_connected : ConnectedSpace (Ambient Γ) := by
  have hp : Function.Surjective (projection Γ) := ThinPartAmbientSmoothScalar.projection_surjective Γ h ha
  exact hp.connectedSpace ((ambientProjection_continuous Γ).comp (lift_continuous 1))

/-- Actual zero-gradient H1 values are a.e. one global real constant, without finite-volume assumptions. -/
theorem zero_gradient_constant (u : ScalarH1 C ha)
    (hu : ∀ᵐ q ∂ThinPartAmbientVolume.metricVolume Γ h, gradient C ha u q = 0) :
    ∃ c : ℝ, ∀ᵐ q ∂ThinPartAmbientVolume.metricVolume Γ h, value C ha u q = c := by
  letI := ambient_connected Γ h ha
  letI := ThinPartAmbientVolume.second_countable Γ
  letI := ThinPartAmbientVolume.metricVolume_fullSupport Γ h ha
  exact ae_constant_of_local (value C ha u) (zero_gradient_ambient_near Γ h ha C u hu)

/-- The actual stronger operator kernel has globally constant representatives. -/
theorem laplace_zero_constant (u : ThinPartAmbientOperator.operatorDomain C ha)
    (hu : ThinPartAmbientOperator.laplace C ha u = 0) :
    ∃ c : ℝ, ∀ᵐ q ∂ThinPartAmbientVolume.metricVolume Γ h, u.val q = c := by
  have hc := zero_gradient_constant Γ h ha C (ThinPartAmbientOperator.h1Lift C ha u)
    ((ThinPartAmbientChartTests.laplace_zero_iff_gradient Γ h ha C u).mp hu)
  rwa [ThinPartAmbientOperator.h1Lift_value] at hc

section FiniteVolume
variable [IsFiniteMeasure (ThinPartAmbientVolume.metricVolume Γ h)]

/-- Finite-volume zero-gradient H1 elements are precisely the existing actual constant H1 classes. -/
theorem zero_gradient_iff_constant (u : ScalarH1 C ha) :
    (∀ᵐ q ∂ThinPartAmbientVolume.metricVolume Γ h, gradient C ha u q = 0) ↔
      ∃ c : ℝ, u = ThinPartAmbientCentering.constant C ha c := by
  constructor
  · intro hu
    obtain ⟨c,hc⟩ := zero_gradient_constant Γ h ha C u hu
    refine ⟨c,?_⟩
    apply Subtype.ext
    change value C ha u = ThinPartAmbientCentering.constantValue (h := h) c
    apply Lp.ext
    filter_upwards [hc,ThinPartAmbientCentering.constantValue_ae (h := h) c] with q hqc hcc
    exact hqc.trans hcc.symm
  · rintro ⟨c,rfl⟩
    exact ThinPartAmbientCentering.constant_gradient C ha c

/-- The full actual stronger-domain kernel equals finite-volume constants, in both directions. -/
theorem laplace_zero_iff_constant (u : ThinPartAmbientOperator.operatorDomain C ha) :
    ThinPartAmbientOperator.laplace C ha u = 0 ↔
      ∃ c : ℝ, u.val = ThinPartAmbientCentering.constantValue (h := h) c := by
  constructor
  · intro hu
    obtain ⟨c,hc⟩ := laplace_zero_constant Γ h ha C u hu
    refine ⟨c,Lp.ext ?_⟩
    filter_upwards [hc,ThinPartAmbientCentering.constantValue_ae (h := h) c] with q hqc hcc
    exact hqc.trans hcc.symm
  · rintro ⟨c,hc⟩
    have he : u = ⟨ThinPartAmbientCentering.constantValue (h := h) c,
        ThinPartAmbientOperator.constant_domain C ha c⟩ := Subtype.ext hc
    rw [he]
    exact ThinPartAmbientOperator.laplace_constant C ha c

/-- Zero actual Dirichlet energy characterizes the actual finite-volume constants. -/
theorem dirichlet_zero_iff_constant (u : ScalarH1 C ha) :
    ThinPartAmbientResolvent.dirichlet C ha u u = 0 ↔
      ∃ c : ℝ, u = ThinPartAmbientCentering.constant C ha c :=
  (ThinPartAmbientChartTests.dirichlet_zero_iff_gradient Γ h ha C u).trans
    (zero_gradient_iff_constant Γ h ha C u)

include ha in
/-- Finite-volume constant classes retain their actual scalar coefficient uniquely. -/
theorem constantValue_injective : Function.Injective
    (ThinPartAmbientCentering.constantValue (h := h)) := by
  intro c d hcd
  letI := ThinPartAmbientVolume.metricVolume_fullSupport Γ h ha
  apply overlap_constant (μ := ThinPartAmbientVolume.metricVolume Γ h)
    (ThinPartAmbientCentering.constantValue (h := h) c)
    isOpen_univ isOpen_univ (by simpa using (univ_nonempty : (univ : Set (Ambient Γ)).Nonempty))
  · exact ae_restrict_of_ae (ThinPartAmbientCentering.constantValue_ae (h := h) c)
  · rw [hcd]
    exact ae_restrict_of_ae (ThinPartAmbientCentering.constantValue_ae (h := h) d)

/-- The scalar coefficient of each actual operator-kernel value is unique. -/
theorem laplace_zero_iff_unique_constant (u : ThinPartAmbientOperator.operatorDomain C ha) :
    ThinPartAmbientOperator.laplace C ha u = 0 ↔
      ∃! c : ℝ, u.val = ThinPartAmbientCentering.constantValue (h := h) c := by
  rw [laplace_zero_iff_constant Γ h ha C u]
  constructor
  · rintro ⟨c,hc⟩
    refine ⟨c,hc,?_⟩
    intro d hd
    exact constantValue_injective Γ h ha (hd.symm.trans hc)
  · rintro ⟨c,hc,_⟩
    exact ⟨c,hc⟩

/-- The full actual zero-gradient kernel is trivial after imposing integral zero. -/
theorem zero_gradient_mean_zero (u : ScalarH1 C ha)
    (hu : ∀ᵐ q ∂ThinPartAmbientVolume.metricVolume Γ h, gradient C ha u q = 0)
    (hm : (∫ q, value C ha u q ∂ThinPartAmbientVolume.metricVolume Γ h) = 0) : u = 0 := by
  obtain ⟨c,hc⟩ := zero_gradient_constant Γ h ha C u hu
  have hi : (∫ q, value C ha u q ∂ThinPartAmbientVolume.metricVolume Γ h) =
      ThinPartAmbientCentering.area (h := h)*c := by
    calc
      _ = ∫ _q : Ambient Γ, c ∂ThinPartAmbientVolume.metricVolume Γ h := integral_congr_ae hc
      _ = _ := by simp only [integral_const,smul_eq_mul,ThinPartAmbientCentering.area,Measure.real]
  have hc0 : c = 0 := (mul_eq_zero.mp (hi.symm.trans hm)).resolve_left
    (ne_of_gt (ThinPartAmbientCentering.area_pos ha))
  apply Subtype.ext
  change value C ha u = 0
  apply Lp.ext
  filter_upwards [hc,Lp.coeFn_zero ℝ 2 (ThinPartAmbientVolume.metricVolume Γ h)] with q hqc hq0
  exact (hqc.trans hc0).trans hq0.symm

/-- Every nonzero mean-zero actual H1 scalar has strictly positive installed Dirichlet energy. -/
theorem dirichlet_pos_mean_zero (u : ScalarH1 C ha) (hu : u ≠ 0)
    (hm : (∫ q, value C ha u q ∂ThinPartAmbientVolume.metricVolume Γ h) = 0) :
    0 < ThinPartAmbientResolvent.dirichlet C ha u u := by
  apply lt_of_le_of_ne (ThinPartAmbientResolvent.dirichlet_nonneg C ha u)
  intro hz
  exact hu (zero_gradient_mean_zero Γ h ha C u
    ((ThinPartAmbientChartTests.dirichlet_zero_iff_gradient Γ h ha C u).mp hz.symm) hm)

/-- The actual stronger operator has no nonzero mean-zero kernel value. -/
theorem laplace_zero_mean_zero (u : ThinPartAmbientOperator.operatorDomain C ha)
    (hu : ThinPartAmbientOperator.laplace C ha u = 0)
    (hm : (∫ q, u.val q ∂ThinPartAmbientVolume.metricVolume Γ h) = 0) : u.val = 0 := by
  have hzm := zero_gradient_mean_zero Γ h ha C (ThinPartAmbientOperator.h1Lift C ha u)
    ((ThinPartAmbientChartTests.laplace_zero_iff_gradient Γ h ha C u).mp hu)
    (by rwa [ThinPartAmbientOperator.h1Lift_value])
  have hv := congrArg (value C ha) hzm
  rw [ThinPartAmbientOperator.h1Lift_value] at hv
  exact hv

/-- The actual kernel has a genuine nonzero constant-one value whenever its actual volume is finite. -/
theorem constant_one_kernel : ∃ u : ThinPartAmbientOperator.operatorDomain C ha,
    u.val ≠ 0 ∧ ThinPartAmbientOperator.laplace C ha u = 0 ∧
      ∀ᵐ q ∂ThinPartAmbientVolume.metricVolume Γ h, u.val q = 1 := by
  refine ⟨⟨ThinPartAmbientCentering.constantValue (h := h) 1,
    ThinPartAmbientOperator.constant_domain C ha 1⟩,?_,
    ThinPartAmbientOperator.laplace_constant C ha 1,
    ThinPartAmbientCentering.constantValue_ae (h := h) 1⟩
  intro hz
  change ThinPartAmbientCentering.constantValue (h := h) 1 = 0 at hz
  have hh := ThinPartAmbientCentering.constantValue_norm_sq (h := h) 1
  rw [hz,norm_zero,zero_pow (by decide : (2 : ℕ) ≠ 0),one_pow,mul_one] at hh
  exact (ne_of_gt (ThinPartAmbientCentering.area_pos ha)) hh.symm

/-- Literal scalar coefficients agree with actual L2 scalar multiplication of the unit constant. -/
theorem constantValue_eq_smul_one (c : ℝ) :
    ThinPartAmbientCentering.constantValue (h := h) c =
      c • ThinPartAmbientCentering.constantValue (h := h) 1 := by
  apply Lp.ext
  filter_upwards [ThinPartAmbientCentering.constantValue_ae (h := h) c,
    ThinPartAmbientCentering.constantValue_ae (h := h) 1,
    Lp.coeFn_smul c (ThinPartAmbientCentering.constantValue (h := h) 1)] with q hqc hq1 hqs
  rw [hqc,hqs,Pi.smul_apply,hq1,smul_eq_mul,mul_one]

/-- The actual partial-operator kernel is the one-dimensional constant subspace in actual L2. -/
theorem laplace_kernel_span :
    (ThinPartAmbientOperator.laplace C ha).ker =
      Submodule.span ℝ {ThinPartAmbientCentering.constantValue (h := h) 1} := by
  ext f
  rw [LinearPMap.mem_ker_iff,Submodule.mem_span_singleton]
  constructor
  · rintro ⟨u,hfu,hu⟩
    obtain ⟨c,hc⟩ := (laplace_zero_iff_constant Γ h ha C u).mp hu
    exact ⟨c,((constantValue_eq_smul_one Γ h c).symm.trans hc.symm).trans hfu.symm⟩
  · rintro ⟨c,hc⟩
    let u : ThinPartAmbientOperator.operatorDomain C ha :=
      ⟨ThinPartAmbientCentering.constantValue (h := h) c,ThinPartAmbientOperator.constant_domain C ha c⟩
    exact ⟨u,hc.symm.trans (constantValue_eq_smul_one Γ h c).symm,
      ThinPartAmbientOperator.laplace_constant C ha c⟩

/-- Zero eigenvalue multiplicity for the actual finite-volume operator is exactly one. -/
theorem laplace_kernel_finrank : Module.finrank ℝ (ThinPartAmbientOperator.laplace C ha).ker = 1 := by
  rw [laplace_kernel_span Γ h ha C]
  apply finrank_span_singleton
  have hzero : ThinPartAmbientCentering.constantValue (h := h) 0 = 0 := by
    apply Lp.ext
    filter_upwards [ThinPartAmbientCentering.constantValue_ae (h := h) 0,
      Lp.coeFn_zero ℝ 2 (ThinPartAmbientVolume.metricVolume Γ h)] with q hqc hq0
    exact hqc.trans hq0.symm
  intro h1
  have he := constantValue_injective Γ h ha (h1.trans hzero.symm)
  norm_num at he

end FiniteVolume
end Bolza.ThinPartGlobalRigidity
