/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.WPDiskEmbedding
public import Bolza.WPDiskMeanValue
public import Bolza.ThinPartSourceAtlasVolume
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Tactic.FinCases
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Bolza.WPDiskVolume
open Complex Metric Set Topology Filter MeasureTheory Bundle
open scoped ContDiff Manifold ENNReal
open scoped UpperHalfPlane ComplexConjugate
open Bolza.ThinPartCayleySchwarz

/-- actual rational Cayley derivative on its genuine disk. -/
theorem inverseExpr_hasDerivAt (z : ℍ) (u : ℂ) (hu : ‖u‖<1) :
    HasDerivAt (inverseExpr z) (((z:ℂ)-conj (z:ℂ))/(1-u)^2) u := by
  have h := ((hasDerivAt_const u (z:ℂ)).sub
    ((hasDerivAt_id u).mul_const (conj (z:ℂ)))).div
    ((hasDerivAt_const u (1:ℂ)).sub (hasDerivAt_id u)) (one_sub_ne u hu)
  convert h using 1
  · funext v
    dsimp [inverseExpr]
  · change ((z:ℂ)-conj (z:ℂ))/(1-u)^2 =
      ((0-1*conj (z:ℂ))*(1-u)-((z:ℂ)-u*conj (z:ℂ))*(0-1))/(1-u)^2
    congr 1
    ring

/-- no derivative zero is concealed in the area change. -/
theorem inverseExpr_deriv_ne (z : ℍ) (u : ℂ) (hu : ‖u‖<1) :
    ((z:ℂ)-conj (z:ℂ))/(1-u)^2 ≠ 0 := by
  apply div_ne_zero _ (pow_ne_zero 2 (one_sub_ne u hu))
  intro he
  have him := congrArg Complex.im he
  simp only [Complex.sub_im,Complex.conj_im,Complex.zero_im,UpperHalfPlane.coe_im] at him
  linarith [z.im_pos]

/-- the actual real Jacobian square in complex notation. -/
theorem inverseExpr_deriv_normSq (z : ℍ) (u : ℂ) :
    Complex.normSq (((z:ℂ)-conj (z:ℂ))/(1-u)^2) =
      (4*z.im^2)/(Complex.normSq (1-u))^2 := by
  rw [map_div₀,map_pow]
  congr 1
  simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.conj_re,
    Complex.conj_im,UpperHalfPlane.coe_im,sub_self,zero_mul,zero_add]
  ring

/-- the curvature -1 area density in the genuine disk. -/
theorem cayley_density (z : ℍ) (u : ℂ) (hu : ‖u‖<1) :
    Complex.normSq (((z:ℂ)-conj (z:ℂ))/(1-u)^2)/(fromDisk z u).im^2 =
      Bolza.WPDiskMeanValue.density u := by
  have hden : Complex.normSq (1-u) ≠ 0 := ne_of_gt (Complex.normSq_pos.mpr (one_sub_ne u hu))
  have hrad : 1-‖u‖^2 ≠ 0 := by
    have hn := norm_nonneg u
    nlinarith
  have him : (fromDisk z u).im = z.im*(1-‖u‖^2)/Complex.normSq (1-u) := by
    change Complex.im ((fromDisk z u:ℍ):ℂ)=_
    rw [fromDisk_coe z u hu,inverseExpr_im]
    rw [Complex.normSq_eq_norm_sq u]
  rw [inverseExpr_deriv_normSq,him,Bolza.WPDiskMeanValue.density]
  field_simp [hden,hrad,ne_of_gt z.im_pos]
  <;> ring


local notation "Ir" => 𝓘(ℝ,ℂ)
local notation "Plane" => Bolza.ThinPartFermi.Plane
local notation "P" => 𝓘(ℝ,Plane)
open Bolza.ThinPartFermiCovering

theorem fromDisk_coe_germ (z : ℍ) (u : ℂ) (hu : ‖u‖<1) :
    (fun v => ((fromDisk z v:ℍ):ℂ)) =ᶠ[𝓝 u] inverseExpr z := by
  filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hu] with v hv
  exact fromDisk_coe z v hv

theorem fromDisk_real_analyticAt (z : ℍ) (u : ℂ) (hu : ‖u‖<1) :
    ContMDiffAt Ir Ir ω (fromDisk z) u := by
  refine contMDiffAt_iff_target.mpr ⟨(fromDisk_analyticAt z u hu).continuousAt, ?_⟩
  exact (((inverseExpr_analyticAt z u hu).restrict_scalars ℝ).congr_of_eventuallyEq
    (fromDisk_coe_germ z u hu)).contMDiffAt

theorem toDisk_real_analytic (z : ℍ) :
    ContMDiff Ir Ir ω (fun w : ℍ => toDisk z w) := by
  intro w
  have h : ContDiffAt ℂ ω (toDisk z) (w:ℂ) :=
    (contDiffAt_id.sub contDiffAt_const).div
      (contDiffAt_id.sub contDiffAt_const) (denominator_ne z w)
  exact (h.restrict_scalars ℝ).contMDiffAt.comp w (coe_analytic w)

theorem cayley_realTangent (z : ℍ) (u v : ℂ) (hu : ‖u‖<1) :
    realTangent (fromDisk z u) (mfderiv Ir Ir (fromDisk z) u v) =
      Complex.equivRealProdCLM ((((z:ℂ)-conj (z:ℂ))/(1-u)^2)*v) := by
  have h := mfderiv_comp_apply_of_eq u
    (coe_analytic.mdifferentiable (by simp) (fromDisk z u))
    ((fromDisk_real_analyticAt z u hu).mdifferentiableAt (by simp)) rfl v
  rw [mfderiv_eq_fderiv] at h
  change fderiv ℝ (fun t => ((fromDisk z t:ℍ):ℂ)) u v =
    complexTangent (fromDisk z u) (mfderiv Ir Ir (fromDisk z) u v) at h
  rw [(fromDisk_coe_germ z u hu).fderiv_eq,
    (inverseExpr_hasDerivAt z u hu).complexToReal_fderiv.fderiv] at h
  change Complex.equivRealProdCLM (complexTangent _ _) = _
  rw [← h]
  simp [smul_eq_mul]

theorem complex_scaled_pair (a v w : ℂ) :
    (a*v).re*(a*w).re+(a*v).im*(a*w).im =
      Complex.normSq a*(v.re*w.re+v.im*w.im) := by
  simp only [Complex.mul_re,Complex.mul_im,Complex.normSq_apply]
  ring

theorem cayley_metric (z : ℍ) (u v w : ℂ) (hu : ‖u‖<1) :
    Bolza.ThinPartFermi.upperMetric (fromDisk z u)
      (realTangent _ (mfderiv Ir Ir (fromDisk z) u v))
      (realTangent _ (mfderiv Ir Ir (fromDisk z) u w)) =
      Bolza.WPDiskMeanValue.density u*(v.re*w.re+v.im*w.im) := by
  rw [cayley_realTangent z u v hu,cayley_realTangent z u w hu]
  change (((((z:ℂ)-conj (z:ℂ))/(1-u)^2)*v).re*((((z:ℂ)-conj (z:ℂ))/(1-u)^2)*w).re+
    ((((z:ℂ)-conj (z:ℂ))/(1-u)^2)*v).im*((((z:ℂ)-conj (z:ℂ))/(1-u)^2)*w).im)/(fromDisk z u).im^2 = _
  rw [complex_scaled_pair]
  calc
    _ = (Complex.normSq (((z:ℂ)-conj (z:ℂ))/(1-u)^2)/(fromDisk z u).im^2)*
        (v.re*w.re+v.im*w.im) := by ring
    _ = _ := by rw [cayley_density z u hu]

def cayleyDiffeomorph (z : ℍ) : PartialDiffeomorph Ir Ir ℂ ℍ ω where
  toFun := fromDisk z
  invFun := fun w => toDisk z w
  source := ball 0 1
  target := univ
  map_source' _ _ := mem_univ _
  map_target' w _ := by simpa only [mem_ball,dist_zero_right] using toDisk_lt z w
  left_inv' u hu := Bolza.WPDiskEmbedding.toDisk_fromDisk z u (by simpa only [mem_ball,dist_zero_right] using hu)
  right_inv' w _ := fromDisk_toDisk z w
  open_source := isOpen_ball
  open_target := isOpen_univ
  contMDiffOn_toFun u hu := (fromDisk_real_analyticAt z u (by simpa only [mem_ball,dist_zero_right] using hu)).contMDiffWithinAt
  contMDiffOn_invFun w _ := (toDisk_real_analytic z w).contMDiffWithinAt

section ChartHelpers
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {M : Type*} [TopologicalSpace M]

def fromEmbedding (f : E → M) (U : Set E) (hU : IsOpen U)
    (he : IsOpenEmbedding (U.domRestrict f)) : OpenPartialHomeomorph E M :=
  OpenPartialHomeomorph.ofContinuousOpenRestrict
    ((show InjOn f U from fun x hx y hy h => by
      exact congrArg Subtype.val (he.injective (a₁ := ⟨x,hx⟩) (a₂ := ⟨y,hy⟩) h)).toPartialEquiv f U)
    (continuousOn_iff_continuous_domRestrict.mpr he.continuous) he.isOpenMap hU

theorem fromEmbedding_apply (f : E → M) (U : Set E) (hU : IsOpen U)
    (he : IsOpenEmbedding (U.domRestrict f)) : (fromEmbedding f U hU he : E → M)=f := rfl

theorem fromEmbedding_source (f : E → M) (U : Set E) (hU : IsOpen U)
    (he : IsOpenEmbedding (U.domRestrict f)) : (fromEmbedding f U hU he).source=U := rfl

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [ChartedSpace F M]
local notation "I" => 𝓘(ℝ,E)
local notation "J" => 𝓘(ℝ,F)

theorem inverse_smooth (D : OpenPartialHomeomorph E M)
    (hD : ∀ x∈D.source, IsLocalDiffeomorphAt I J ω D x) :
    ContMDiffOn J I ω D.symm D.target := by
  intro y hy
  let x := D.symm y
  have hx : x∈D.source := D.map_target hy
  let L := hD x hx
  have he : (D.symm : M → E) =ᶠ[𝓝 y] L.localInverse := by
    have hc := D.continuousOn_symm.continuousAt (D.open_target.mem_nhds hy)
    have hn : L.localInverse.target∈𝓝 x := L.localInverse.open_target.mem_nhds L.localInverse_mem_target
    filter_upwards [D.open_target.mem_nhds hy,hc.preimage_mem_nhds hn] with t ht htx
    have hh := L.localInverse_left_inv htx
    rw [D.right_inv ht] at hh
    exact hh.symm
  have hs : ContMDiffAt J I ω L.localInverse y := by
    simpa only [x,D.right_inv hy] using L.contMDiffAt_localInverse
  exact (hs.congr_of_eventuallyEq he).contMDiffWithinAt

end ChartHelpers

theorem weighted_map {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (e : A ≃ᵐ B) (μ : Measure A) (ν : Measure B) (he : MeasurePreserving e μ ν)
    (f : B → ℝ≥0∞) : Measure.map e (μ.withDensity (f ∘ e))=ν.withDensity f := by
  ext s hs
  rw [Measure.map_apply e.measurable hs,withDensity_apply _ (e.measurable hs),withDensity_apply _ hs]
  simpa only [Set.image_preimage_eq s e.surjective,Function.comp_def] using
    he.setLIntegral_comp_emb e.measurableEmbedding f (e ⁻¹' s)

theorem weighted_restrict (R : ℝ) (g : ℂ → ℝ≥0∞) :
    Measure.map Complex.measurableEquivRealProd.symm
      ((volume.restrict (Complex.measurableEquivRealProd.symm ⁻¹' Metric.ball (0:ℂ) R)).withDensity
        (g ∘ Complex.measurableEquivRealProd.symm)) =
      (volume.restrict (Metric.ball (0:ℂ) R)).withDensity g := by
  apply weighted_map
  exact Complex.volume_preserving_equiv_real_prod.symm.restrict_preimage measurableSet_ball

def diskMeasure (R : ℝ) : Measure ℂ :=
  (volume.restrict (ball (0:ℂ) R)).withDensity
    (fun u => ENNReal.ofReal (Bolza.WPDiskMeanValue.density u))

theorem density_measurable : Measurable (fun u : ℂ => ENNReal.ofReal (Bolza.WPDiskMeanValue.density u)) :=
  ENNReal.measurable_ofReal.comp
    (measurable_const.div ((measurable_const.sub (continuous_norm.measurable.pow_const 2)).pow_const 2))

section Native
variable {M : Type*} [PseudoEMetricSpace M] [ChartedSpace Plane M] [IsManifold P ω M]
variable (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : Bolza.ThinPartAmbientCharts.LocalDisjoint Γ)
variable (pr : ℍ → M) (e : Bolza.ThinPartEmbeddedCollar.Ambient Γ ≃ₜ M)
variable (ep : ∀ z,e (Bolza.ThinPartEmbeddedCollar.ambientProjection Γ z)=pr z)
variable (sm : IsLocalDiffeomorph Ir P ω pr)
variable (z : ℍ) (d s : ℝ)
variable (hgap : ∀ g : Γ,g≠1 → d≤dist z ((g:ℍ ≃ᵢ ℍ) z)) (hs : 2*s≤d)

def complexParameter (pr : ℍ → M) (z : ℍ) : ℂ → M := pr ∘ fromDisk z

def parameter (pr : ℍ → M) (z : ℍ) : Plane → M :=
  complexParameter pr z ∘ Complex.equivRealProdCLM.symm

include ep hgap hs in
theorem parameter_openEmbedding :
    IsOpenEmbedding ((ball (0:ℂ) (Real.tanh (s/2))).domRestrict (complexParameter pr z)) := by
  convert Bolza.WPDiskEmbedding.source_disk_openEmbedding Γ e z d s hgap hs using 1
  funext u
  exact (ep (fromDisk z u)).symm

def complexChart : OpenPartialHomeomorph ℂ M :=
  fromEmbedding (complexParameter pr z) (ball 0 (Real.tanh (s/2))) isOpen_ball
    (parameter_openEmbedding Γ pr e ep z d s hgap hs)

theorem complexChart_apply :
    (complexChart Γ pr e ep z d s hgap hs : ℂ → M)=complexParameter pr z := rfl

theorem complexChart_source :
    (complexChart Γ pr e ep z d s hgap hs).source=ball (0:ℂ) (Real.tanh (s/2)) := rfl

def chart : OpenPartialHomeomorph M Plane :=
  (complexChart Γ pr e ep z d s hgap hs).symm.trans
    Complex.equivRealProdCLM.toHomeomorph.toOpenPartialHomeomorph

theorem chart_symm :
    ((chart Γ pr e ep z d s hgap hs).symm : Plane → M)=parameter pr z := rfl

theorem chart_target :
    (chart Γ pr e ep z d s hgap hs).target =
      Complex.equivRealProdCLM.symm ⁻¹' ball (0:ℂ) (Real.tanh (s/2)) := by
  ext p
  simp [chart,OpenPartialHomeomorph.trans_target,complexChart_source]

include ep in
theorem chart_source :
    (chart Γ pr e ep z d s hgap hs).source=pr '' ball z s := by
  have ht := Bolza.WPDiskEmbedding.diskProjection_range Γ z s
  ext p
  simp only [chart,OpenPartialHomeomorph.trans_source,Homeomorph.toOpenPartialHomeomorph_source,
    preimage_univ,mem_inter_iff,mem_univ,and_true,OpenPartialHomeomorph.symm_source]
  change p ∈ complexParameter pr z '' ball (0:ℂ) (Real.tanh (s/2)) ↔ _
  constructor
  · rintro ⟨u,hu,rfl⟩
    have hw := (Bolza.WPDiskEmbedding.fromDisk_ball_iff z u
      ((show ‖u‖<Real.tanh (s/2) from by simpa only [mem_ball,dist_zero_right] using hu).trans (Real.tanh_lt_one _)) s).mpr
      (by simpa only [mem_ball,dist_zero_right] using hu)
    exact ⟨fromDisk z u,hw,rfl⟩
  · rintro ⟨w,hw,rfl⟩
    refine ⟨toDisk z w,?_,?_⟩
    · simpa only [mem_ball,dist_zero_right] using (Bolza.WPDiskEmbedding.toDisk_ball_iff z w s).mpr hw
    · change pr (fromDisk z (toDisk z w))=pr w
      rw [fromDisk_toDisk]

include sm in
theorem complexParameter_localDiffeomorph (u : ℂ) (hu : ‖u‖<1) :
    IsLocalDiffeomorphAt Ir P ω (complexParameter pr z) u :=
  (cayleyDiffeomorph z).isLocalDiffeomorphAt Ir Ir ω (x := u)
    (by change u ∈ ball (0:ℂ) 1; simpa only [mem_ball,dist_zero_right] using hu) |>.comp P M (sm (fromDisk z u))

include sm in
theorem parameter_analyticAt (p : Plane) (hp : ‖Complex.equivRealProdCLM.symm p‖<1) :
    ContMDiffAt P P ω (parameter pr z) p :=
  ((complexParameter_localDiffeomorph pr sm z _ hp).contMDiffAt).comp p
    Complex.equivRealProdCLM.symm.contDiff.contDiffAt.contMDiffAt

include sm in
theorem chart_maximal : chart Γ pr e ep z d s hgap hs ∈ IsManifold.maximalAtlas P ω M := by
  let D := complexChart Γ pr e ep z d s hgap hs
  have hD : ∀ u∈D.source, IsLocalDiffeomorphAt Ir P ω D u := by
    intro u hu
    apply complexParameter_localDiffeomorph pr sm z u
    exact (show ‖u‖<Real.tanh (s/2) from by simpa only [D,complexChart_source,mem_ball,dist_zero_right] using hu).trans (Real.tanh_lt_one _)
  rw [IsManifold.mem_maximalAtlas_iff_contMDiffOn]
  constructor
  · intro p hp
    have hpD : p∈D.target := by
      simpa only [D,chart,OpenPartialHomeomorph.trans_source,Homeomorph.toOpenPartialHomeomorph_source,
        preimage_univ,mem_inter_iff,mem_univ,and_true,OpenPartialHomeomorph.symm_source] using hp
    have hd := (inverse_smooth D hD).contMDiffAt (D.open_target.mem_nhds hpD)
    exact (Complex.equivRealProdCLM.contDiff.contDiffAt.contMDiffAt.comp p hd).contMDiffWithinAt
  · intro p hp
    rw [chart_target] at hp
    rw [chart_symm]
    exact (parameter_analyticAt pr sm z p
      ((show ‖Complex.equivRealProdCLM.symm p‖<Real.tanh (s/2) from by simpa only [mem_preimage,mem_ball,dist_zero_right] using hp).trans (Real.tanh_lt_one _))).contMDiffWithinAt

section MeasurableParameter
variable [MeasurableSpace M] [BorelSpace M]
include sm in
theorem complexParameter_aemeasurable :
    AEMeasurable (complexParameter pr z) (diskMeasure (Real.tanh (s/2))) := by
  have hc : ContinuousOn (complexParameter pr z) (ball (0:ℂ) (Real.tanh (s/2))) := by
    intro u hu
    exact ((complexParameter_localDiffeomorph pr sm z u
      ((show ‖u‖<Real.tanh (s/2) from by simpa only [mem_ball,dist_zero_right] using hu).trans (Real.tanh_lt_one _))).contMDiffAt).continuousAt.continuousWithinAt
  exact (hc.aemeasurable measurableSet_ball).mono_ac (withDensity_absolutelyContinuous _ _)

end MeasurableParameter

section Metric
variable [RiemannianBundle (fun y : M => TangentSpace P y)]
variable (hg : ∀ (w : ℍ) (v u : TangentSpace Ir w),
    @inner ℝ (TangentSpace P (pr w)) _ (mfderiv Ir P pr w v) (mfderiv Ir P pr w u) =
      Bolza.ThinPartFermi.upperMetric w (realTangent w v) (realTangent w u))
include sm hg

theorem native_metric (u v w : ℂ) (hu : ‖u‖<1) :
    @inner ℝ (TangentSpace P (complexParameter pr z u)) _
      (mfderiv Ir P (complexParameter pr z) u v) (mfderiv Ir P (complexParameter pr z) u w) =
      Bolza.WPDiskMeanValue.density u*(v.re*w.re+v.im*w.im) := by
  have hc (t : ℂ) : mfderiv Ir P (complexParameter pr z) u t =
      mfderiv Ir P pr (fromDisk z u) (mfderiv Ir Ir (fromDisk z) u t) :=
    mfderiv_comp_apply_of_eq u (sm.mdifferentiable (by simp) (fromDisk z u))
      ((fromDisk_real_analyticAt z u hu).mdifferentiableAt (by simp)) rfl t
  rw [hc v,hc w]
  exact (hg (fromDisk z u) _ _).trans (cayley_metric z u v w hu)

theorem parameter_density (p : Plane) (hp : ‖Complex.equivRealProdCLM.symm p‖<1) :
    Bolza.ThinPartSourceChartGram.density (parameter pr z) p =
      Bolza.WPDiskMeanValue.density (Complex.equivRealProdCLM.symm p) := by
  let u := Complex.equivRealProdCLM.symm p
  have hc (v : Plane) : mfderiv P P (parameter pr z) p v =
      mfderiv Ir P (complexParameter pr z) u (Complex.equivRealProdCLM.symm v) := by
    have hd := mfderiv_comp_apply_of_eq p
      ((complexParameter_localDiffeomorph pr sm z u hp).mdifferentiableAt (by simp))
      ((Complex.equivRealProdCLM.symm.contDiff (n := ω)).contMDiff.mdifferentiable (by simp) p) rfl v
    rw [mfderiv_eq_fderiv,Complex.equivRealProdCLM.symm.hasFDerivAt.fderiv] at hd
    exact hd
  have hh (v w : Plane) :
      @inner ℝ (TangentSpace P (parameter pr z p)) _
        (mfderiv P P (parameter pr z) p v) (mfderiv P P (parameter pr z) p w) =
      Bolza.WPDiskMeanValue.density u * (v.1*w.1+v.2*w.2) := by
    change @inner ℝ (TangentSpace P (complexParameter pr z u)) _ _ _ = _
    rw [hc v,hc w]
    exact native_metric pr sm z hg u _ _ hp
  have hGram : Bolza.ThinPartSourceChartGram.gram (parameter pr z) p =
      !![Bolza.WPDiskMeanValue.density u,0;0,Bolza.WPDiskMeanValue.density u] := by
    ext i j
    simp only [Bolza.ThinPartSourceChartGram.gram,hh]
    fin_cases i <;> fin_cases j <;>
      simp [Bolza.ThinPartFermiMetricVolume.coordinateVector]
  rw [Bolza.ThinPartSourceChartGram.density,hGram,Matrix.det_fin_two]
  have hn : 0≤Bolza.WPDiskMeanValue.density u := by
    exact div_nonneg (by norm_num) (sq_nonneg _)
  simpa [u,← pow_two,Real.sqrt_sq hn]

section Measure
variable [MeasurableSpace M] [BorelSpace M]
include ep hgap hs

theorem chart_coordinate_measure :
    (Bolza.ThinPartSourceAtlasVolume.coordinateVolume (chart Γ pr e ep z d s hgap hs)).restrict
        (chart Γ pr e ep z d s hgap hs).target =
    (volume.restrict (Complex.equivRealProdCLM.symm ⁻¹' ball (0:ℂ) (Real.tanh (s/2)))).withDensity
      (fun p => ENNReal.ofReal (Bolza.WPDiskMeanValue.density (Complex.equivRealProdCLM.symm p))) := by
  rw [Bolza.ThinPartSourceAtlasVolume.coordinateVolume,restrict_withDensity
    (chart Γ pr e ep z d s hgap hs).open_target.measurableSet,chart_target]
  apply withDensity_congr_ae
  have hT : MeasurableSet (Complex.equivRealProdCLM.symm ⁻¹' ball (0:ℂ) (Real.tanh (s/2))) :=
    (isOpen_ball.preimage Complex.equivRealProdCLM.symm.continuous).measurableSet
  filter_upwards [ae_restrict_mem hT] with p hp
  rw [chart_symm]
  congr 1
  apply parameter_density pr sm z hg p
  exact (show ‖Complex.equivRealProdCLM.symm p‖<Real.tanh (s/2) from by
    simpa only [mem_preimage,mem_ball,dist_zero_right] using hp).trans (Real.tanh_lt_one _)

theorem native_area_pullback :
    Measure.map (parameter pr z)
      ((volume.restrict (Complex.equivRealProdCLM.symm ⁻¹' ball (0:ℂ) (Real.tanh (s/2)))).withDensity
        (fun p => ENNReal.ofReal (Bolza.WPDiskMeanValue.density (Complex.equivRealProdCLM.symm p)))) =
      (Bolza.ThinPartSourceVolume.metricVolume Γ h e).restrict (pr '' ball z s) := by
  have H := Bolza.ThinPartSourceAtlasVolume.chartMeasure_eq_restrict Γ h pr e ep sm hg
    (chart Γ pr e ep z d s hgap hs) (chart_maximal Γ pr e ep sm z d s hgap hs)
  rw [Bolza.ThinPartSourceAtlasVolume.chartMeasure,chart_coordinate_measure Γ pr e ep sm z d s hgap hs hg,
    chart_symm,chart_source Γ pr e ep z d s hgap hs] at H
  exact H


theorem native_complex_area_pullback :
    Measure.map (complexParameter pr z) (diskMeasure (Real.tanh (s/2))) =
      (Bolza.ThinPartSourceVolume.metricVolume Γ h e).restrict (pr '' ball z s) := by
  let μP : Measure Plane :=
    (volume.restrict (Complex.measurableEquivRealProd.symm ⁻¹' ball (0:ℂ) (Real.tanh (s/2)))).withDensity
      ((fun u => ENNReal.ofReal (Bolza.WPDiskMeanValue.density u)) ∘ Complex.measurableEquivRealProd.symm)
  have hb : Measure.map Complex.measurableEquivRealProd.symm μP = diskMeasure (Real.tanh (s/2)) :=
    weighted_restrict _ _
  have hm : AEMeasurable (complexParameter pr z) (Measure.map Complex.measurableEquivRealProd.symm μP) := by
    rw [hb]
    exact complexParameter_aemeasurable pr sm z s
  calc
    _ = Measure.map (complexParameter pr z) (Measure.map Complex.measurableEquivRealProd.symm μP) := by rw [hb]
    _ = Measure.map (complexParameter pr z ∘ Complex.measurableEquivRealProd.symm) μP :=
      AEMeasurable.map_map_of_aemeasurable hm Complex.measurableEquivRealProd.symm.measurable.aemeasurable
    _ = _ := native_area_pullback Γ h pr e ep sm z d s hgap hs hg

theorem native_disk_lintegral (F : M → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ u in ball (0:ℂ) (Real.tanh (s/2)),
      ENNReal.ofReal (Bolza.WPDiskMeanValue.density u)*F (complexParameter pr z u)) =
    ∫⁻ p in pr '' ball z s,F p ∂Bolza.ThinPartSourceVolume.metricVolume Γ h e := by
  have H := congrArg (fun μ : Measure M => ∫⁻ p,F p ∂μ)
    (native_complex_area_pullback Γ h pr e ep sm z d s hgap hs hg)
  rw [lintegral_map' hF.aemeasurable (complexParameter_aemeasurable pr sm z s)] at H
  unfold diskMeasure at H
  rw [lintegral_withDensity_eq_lintegral_mul_non_measurable _ density_measurable
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))] at H
  exact H

theorem native_disk_lintegral_le (F : M → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ u in ball (0:ℂ) (Real.tanh (s/2)),
      ENNReal.ofReal (Bolza.WPDiskMeanValue.density u)*F (complexParameter pr z u)) ≤
    ∫⁻ p,F p ∂Bolza.ThinPartSourceVolume.metricVolume Γ h e := by
  rw [native_disk_lintegral Γ h pr e ep sm z d s hgap hs hg F hF]
  exact lintegral_mono' Measure.restrict_le_self le_rfl

end Measure
end Metric
end Native
end Bolza.WPDiskVolume

run_cmd do
  for n in [
      ``Bolza.WPDiskVolume.inverseExpr_hasDerivAt,
      ``Bolza.WPDiskVolume.inverseExpr_deriv_ne,
      ``Bolza.WPDiskVolume.inverseExpr_deriv_normSq,
      ``Bolza.WPDiskVolume.cayley_density,
      ``Bolza.WPDiskVolume.fromDisk_coe_germ,
      ``Bolza.WPDiskVolume.fromDisk_real_analyticAt,
      ``Bolza.WPDiskVolume.toDisk_real_analytic,
      ``Bolza.WPDiskVolume.cayley_realTangent,
      ``Bolza.WPDiskVolume.complex_scaled_pair,
      ``Bolza.WPDiskVolume.cayley_metric,
      ``Bolza.WPDiskVolume.cayleyDiffeomorph,
      ``Bolza.WPDiskVolume.fromEmbedding,
      ``Bolza.WPDiskVolume.fromEmbedding_apply,
      ``Bolza.WPDiskVolume.fromEmbedding_source,
      ``Bolza.WPDiskVolume.inverse_smooth,
      ``Bolza.WPDiskVolume.weighted_map,
      ``Bolza.WPDiskVolume.weighted_restrict,
      ``Bolza.WPDiskVolume.diskMeasure,
      ``Bolza.WPDiskVolume.density_measurable,
      ``Bolza.WPDiskVolume.complexParameter,
      ``Bolza.WPDiskVolume.parameter,
      ``Bolza.WPDiskVolume.parameter_openEmbedding,
      ``Bolza.WPDiskVolume.complexChart,
      ``Bolza.WPDiskVolume.complexChart_apply,
      ``Bolza.WPDiskVolume.complexChart_source,
      ``Bolza.WPDiskVolume.chart,
      ``Bolza.WPDiskVolume.chart_symm,
      ``Bolza.WPDiskVolume.chart_target,
      ``Bolza.WPDiskVolume.chart_source,
      ``Bolza.WPDiskVolume.complexParameter_localDiffeomorph,
      ``Bolza.WPDiskVolume.parameter_analyticAt,
      ``Bolza.WPDiskVolume.chart_maximal,
      ``Bolza.WPDiskVolume.complexParameter_aemeasurable,
      ``Bolza.WPDiskVolume.native_metric,
      ``Bolza.WPDiskVolume.parameter_density,
      ``Bolza.WPDiskVolume.chart_coordinate_measure,
      ``Bolza.WPDiskVolume.native_area_pullback,
      ``Bolza.WPDiskVolume.native_complex_area_pullback,
      ``Bolza.WPDiskVolume.native_disk_lintegral,
      ``Bolza.WPDiskVolume.native_disk_lintegral_le] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in value"

#print Bolza.WPDiskVolume.inverseExpr_hasDerivAt
#print axioms Bolza.WPDiskVolume.inverseExpr_hasDerivAt
#print Bolza.WPDiskVolume.inverseExpr_deriv_ne
#print axioms Bolza.WPDiskVolume.inverseExpr_deriv_ne
#print Bolza.WPDiskVolume.inverseExpr_deriv_normSq
#print axioms Bolza.WPDiskVolume.inverseExpr_deriv_normSq
#print Bolza.WPDiskVolume.cayley_density
#print axioms Bolza.WPDiskVolume.cayley_density
#print Bolza.WPDiskVolume.fromDisk_coe_germ
#print axioms Bolza.WPDiskVolume.fromDisk_coe_germ
#print Bolza.WPDiskVolume.fromDisk_real_analyticAt
#print axioms Bolza.WPDiskVolume.fromDisk_real_analyticAt
#print Bolza.WPDiskVolume.toDisk_real_analytic
#print axioms Bolza.WPDiskVolume.toDisk_real_analytic
#print Bolza.WPDiskVolume.cayley_realTangent
#print axioms Bolza.WPDiskVolume.cayley_realTangent
#print Bolza.WPDiskVolume.complex_scaled_pair
#print axioms Bolza.WPDiskVolume.complex_scaled_pair
#print Bolza.WPDiskVolume.cayley_metric
#print axioms Bolza.WPDiskVolume.cayley_metric
#print Bolza.WPDiskVolume.cayleyDiffeomorph
#print axioms Bolza.WPDiskVolume.cayleyDiffeomorph
#print Bolza.WPDiskVolume.fromEmbedding
#print axioms Bolza.WPDiskVolume.fromEmbedding
#print Bolza.WPDiskVolume.fromEmbedding_apply
#print axioms Bolza.WPDiskVolume.fromEmbedding_apply
#print Bolza.WPDiskVolume.fromEmbedding_source
#print axioms Bolza.WPDiskVolume.fromEmbedding_source
#print Bolza.WPDiskVolume.inverse_smooth
#print axioms Bolza.WPDiskVolume.inverse_smooth
#print Bolza.WPDiskVolume.weighted_map
#print axioms Bolza.WPDiskVolume.weighted_map
#print Bolza.WPDiskVolume.weighted_restrict
#print axioms Bolza.WPDiskVolume.weighted_restrict
#print Bolza.WPDiskVolume.diskMeasure
#print axioms Bolza.WPDiskVolume.diskMeasure
#print Bolza.WPDiskVolume.density_measurable
#print axioms Bolza.WPDiskVolume.density_measurable
#print Bolza.WPDiskVolume.complexParameter
#print axioms Bolza.WPDiskVolume.complexParameter
#print Bolza.WPDiskVolume.parameter
#print axioms Bolza.WPDiskVolume.parameter
#print Bolza.WPDiskVolume.parameter_openEmbedding
#print axioms Bolza.WPDiskVolume.parameter_openEmbedding
#print Bolza.WPDiskVolume.complexChart
#print axioms Bolza.WPDiskVolume.complexChart
#print Bolza.WPDiskVolume.complexChart_apply
#print axioms Bolza.WPDiskVolume.complexChart_apply
#print Bolza.WPDiskVolume.complexChart_source
#print axioms Bolza.WPDiskVolume.complexChart_source
#print Bolza.WPDiskVolume.chart
#print axioms Bolza.WPDiskVolume.chart
#print Bolza.WPDiskVolume.chart_symm
#print axioms Bolza.WPDiskVolume.chart_symm
#print Bolza.WPDiskVolume.chart_target
#print axioms Bolza.WPDiskVolume.chart_target
#print Bolza.WPDiskVolume.chart_source
#print axioms Bolza.WPDiskVolume.chart_source
#print Bolza.WPDiskVolume.complexParameter_localDiffeomorph
#print axioms Bolza.WPDiskVolume.complexParameter_localDiffeomorph
#print Bolza.WPDiskVolume.parameter_analyticAt
#print axioms Bolza.WPDiskVolume.parameter_analyticAt
#print Bolza.WPDiskVolume.chart_maximal
#print axioms Bolza.WPDiskVolume.chart_maximal
#print Bolza.WPDiskVolume.complexParameter_aemeasurable
#print axioms Bolza.WPDiskVolume.complexParameter_aemeasurable
#print Bolza.WPDiskVolume.native_metric
#print axioms Bolza.WPDiskVolume.native_metric
#print Bolza.WPDiskVolume.parameter_density
#print axioms Bolza.WPDiskVolume.parameter_density
#print Bolza.WPDiskVolume.chart_coordinate_measure
#print axioms Bolza.WPDiskVolume.chart_coordinate_measure
#print Bolza.WPDiskVolume.native_area_pullback
#print axioms Bolza.WPDiskVolume.native_area_pullback
#print Bolza.WPDiskVolume.native_complex_area_pullback
#print axioms Bolza.WPDiskVolume.native_complex_area_pullback
#print Bolza.WPDiskVolume.native_disk_lintegral
#print axioms Bolza.WPDiskVolume.native_disk_lintegral
#print Bolza.WPDiskVolume.native_disk_lintegral_le
#print axioms Bolza.WPDiskVolume.native_disk_lintegral_le
