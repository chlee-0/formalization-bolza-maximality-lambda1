/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartAmbientDivergence

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartCollarWeakExtension
open Topology MeasureTheory Set Filter Bundle
open scoped UpperHalfPlane ENNReal ContDiff Manifold
open ThinPartFermi ThinPartFermiQuotient ThinPartFermiTangent
open ThinPartEmbeddedCollar ThinPartAmbientCharts
local notation "P" => 𝓘(ℝ, Plane)
variable (ell : ℝ) [NeZero ell] (Γ : Subgroup (ℍ ≃ᵢ ℍ))

/-- The actual inverse point of the embedded collar. -/
def inversePoint (hΓ : periodGroup ell ≤ Γ) (W : ℝ) (hsep : Separated ell Γ W)
    (y : Set.range (collarMap ell Γ hΓ W)) : Space ell :=
  ((collarHomeomorph ell Γ hΓ W hsep).symm y).val

theorem inversePoint_continuous (hΓ : periodGroup ell ≤ Γ) (W : ℝ) (hsep : Separated ell Γ W) :
    Continuous (inversePoint ell Γ hΓ W hsep) :=
  continuous_subtypeVal.comp (collarHomeomorph ell Γ hΓ W hsep).symm.continuous

theorem inversePoint_section (hΓ : periodGroup ell ≤ Γ) (W : ℝ) (hsep : Separated ell Γ W)
    (y : Set.range (collarMap ell Γ hΓ W)) : ambientMap ell Γ hΓ (inversePoint ell Γ hΓ W hsep y) = y.val :=
  congrArg Subtype.val ((collarHomeomorph ell Γ hΓ W hsep).apply_symm_apply y)

theorem inversePoint_apply (hΓ : periodGroup ell ≤ Γ) (W : ℝ) (hsep : Separated ell Γ W)
    (q : strip ell W) :
    inversePoint ell Γ hΓ W hsep ⟨collarMap ell Γ hΓ W q,⟨q,rfl⟩⟩ = q.val :=
  congrArg Subtype.val ((collarHomeomorph ell Γ hΓ W hsep).symm_apply_apply q)

/-- Borel scalar zero extension does not require endpoint continuity. -/
theorem scalarExtension_measurable (hΓ : periodGroup ell ≤ Γ) (W : ℝ) (hsep : Separated ell Γ W)
    (f : Space ell → ℝ) (hf : Measurable f) : Measurable (zeroExtension ell Γ hΓ W hsep f) := by
  apply (MeasurableEmbedding.subtypeVal (collar_range_open ell Γ hΓ W).measurableSet).measurable_extend
  · exact hf.comp (inversePoint_continuous ell Γ hΓ W hsep).measurable
  · exact measurable_const

/-- Any actual ambient scalar with the literal collar and outside values is the scalar extension. -/
theorem scalar_reconstruction (hΓ : periodGroup ell ≤ Γ) (W : ℝ) (hsep : Separated ell Γ W)
    (f : Space ell → ℝ) (g : Ambient Γ → ℝ)
    (hp : ∀ q ∈ strip ell W, g (ambientMap ell Γ hΓ q) = f q)
    (hz : ∀ y ∉ Set.range (collarMap ell Γ hΓ W), g y = 0) :
    g = zeroExtension ell Γ hΓ W hsep f := by
  funext y
  by_cases hy : y ∈ Set.range (collarMap ell Γ hΓ W)
  · obtain ⟨q,rfl⟩ := hy
    rw [zeroExtension_apply]
    exact hp q.val q.property
  · rw [hz y hy,zeroExtension_outside ell Γ hΓ W hsep f y hy]

/-- Full actual scalar integral transport for Borel, possibly discontinuous, data supported in the collar. -/
theorem scalarExtension_integral (hell : 0 < ell) (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (hΓ : periodGroup ell ≤ Γ) (W : ℝ) (hsep : Separated ell Γ W)
    (f : Space ell → ℝ) (hf : Measurable f) (hs : ∀ q ∉ strip ell W, f q = 0) :
    (∫ y, zeroExtension ell Γ hΓ W hsep f y ∂ThinPartAmbientVolume.metricVolume Γ h) =
      ∫ q, f q ∂ThinPartFermiMetricVolume.metricVolume ell := by
  have he := ThinPartCollarVolume.collar_integral ell Γ hell h ha hΓ W hsep _
    (scalarExtension_measurable ell Γ hΓ W hsep f hf).aestronglyMeasurable
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (zeroExtension_outside ell Γ hΓ W hsep f)] at he
  rw [← he]
  have hp : (∫ q in strip ell W, zeroExtension ell Γ hΓ W hsep f (ambientMap ell Γ hΓ q)
      ∂ThinPartFermiMetricVolume.metricVolume ell) =
      ∫ q in strip ell W, f q ∂ThinPartFermiMetricVolume.metricVolume ell := by
    apply setIntegral_congr_fun (strip_open ell W).measurableSet
    intro q hq
    exact ThinPartCollarVolume.zeroExtension_pullback ell Γ hΓ W hsep f q hq
  rw [hp,setIntegral_eq_integral_of_forall_compl_eq_zero hs]

/-- The Borel zero extension is integrable whenever the actual cylinder datum is integrable. -/
theorem scalarExtension_integrable (hell : 0 < ell) (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (hΓ : periodGroup ell ≤ Γ) (W : ℝ) (hsep : Separated ell Γ W)
    (f : Space ell → ℝ) (hf : Measurable f) (hi : Integrable f (ThinPartFermiMetricVolume.metricVolume ell)) :
    Integrable (zeroExtension ell Γ hΓ W hsep f) (ThinPartAmbientVolume.metricVolume Γ h) := by
  have he := ThinPartCollarVolume.collar_integrable_iff ell Γ hell h ha hΓ W hsep _
    (scalarExtension_measurable ell Γ hΓ W hsep f hf).aestronglyMeasurable
  have hp : Integrable (fun q => zeroExtension ell Γ hΓ W hsep f (ambientMap ell Γ hΓ q))
      ((ThinPartFermiMetricVolume.metricVolume ell).restrict (strip ell W)) := by
    apply hi.restrict.congr
    filter_upwards [ae_restrict_mem (strip_open ell W).measurableSet] with q hq
    exact (ThinPartCollarVolume.zeroExtension_pullback ell Γ hΓ W hsep f q hq).symm
  have ht := IntegrableOn.integrable_indicator (he.mp hp) (collar_range_open ell Γ hΓ W).measurableSet
  have hg : (Set.range (collarMap ell Γ hΓ W)).indicator (zeroExtension ell Γ hΓ W hsep f) =
      zeroExtension ell Γ hΓ W hsep f := by
    funext y
    by_cases hy : y ∈ Set.range (collarMap ell Γ hΓ W)
    · exact Set.indicator_of_mem hy _
    · rw [Set.indicator_of_notMem hy,zeroExtension_outside ell Γ hΓ W hsep f y hy]
  rwa [hg] at ht

/-- Squaring commutes pointwise with the actual scalar zero extension. -/
theorem scalarExtension_square (hΓ : periodGroup ell ≤ Γ) (W : ℝ) (hsep : Separated ell Γ W) (f : Space ell → ℝ) :
    (fun y => zeroExtension ell Γ hΓ W hsep f y^2) = zeroExtension ell Γ hΓ W hsep (fun q => f q^2) := by
  apply scalar_reconstruction ell Γ hΓ W hsep
  · intro q hq
    rw [ThinPartCollarVolume.zeroExtension_pullback ell Γ hΓ W hsep f q hq]
  · intro y hy
    rw [zeroExtension_outside ell Γ hΓ W hsep f y hy]
    norm_num

/-- Actual ambient trial L2 uses the Borel collar law and does not require ambient T2. -/
theorem trialExtension_memLp (hell : 0 < ell) (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (hΓ : periodGroup ell ≤ Γ) (W : ℝ) (hsep : Separated ell Γ W) (w : ℝ) (hw : 0 < w) :
    MemLp (zeroExtension ell Γ hΓ W hsep (trial ell (NeZero.ne ell) w)) 2
      (ThinPartAmbientVolume.metricVolume Γ h) := by
  have hm := ThinPartFermiMetricVolume.trial_memLp ell w hell
  have hf := (trial_continuous ell (NeZero.ne ell) w hw).measurable
  apply (memLp_two_iff_integrable_sq (scalarExtension_measurable ell Γ hΓ W hsep _ hf).aestronglyMeasurable).2
  rw [scalarExtension_square]
  exact scalarExtension_integrable ell Γ hell h ha hΓ W hsep _ (hf.pow_const 2)
    ((memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mp hm)

/-- Literal ambient mass, without a hidden global finite-volume or T2 hypothesis. -/
theorem trialExtension_mass (hell : 0 < ell) (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (hΓ : periodGroup ell ≤ Γ) (W : ℝ) (hsep : Separated ell Γ W) (w : ℝ) (hw : 0 < w) (hwW : w < W) :
    (∫ y, zeroExtension ell Γ hΓ W hsep (trial ell (NeZero.ne ell) w) y^2
      ∂ThinPartAmbientVolume.metricVolume Γ h) = ell*w := by
  rw [scalarExtension_square]
  rw [scalarExtension_integral ell Γ hell h ha hΓ W hsep _
    ((trial_continuous ell (NeZero.ne ell) w hw).measurable.pow_const 2) (fun q hq => by
      have hz : trial ell (NeZero.ne ell) w q = 0 := by
        by_contra hn
        exact hq (trial_tsupport_inside ell w W hwW (subset_tsupport _ hn))
      rw [hz]; norm_num)]
  exact ThinPartFermiMetricVolume.trial_mass ell w hell hw

theorem trialExtension_not_ae_zero (hell : 0 < ell) (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (hΓ : periodGroup ell ≤ Γ) (W : ℝ) (hsep : Separated ell Γ W) (w : ℝ) (hw : 0 < w) (hwW : w < W) :
    ¬ zeroExtension ell Γ hΓ W hsep (trial ell (NeZero.ne ell) w) =ᵐ[ThinPartAmbientVolume.metricVolume Γ h] 0 := by
  intro hz
  have he := integral_congr_ae (hz.mono (fun y hy => show
    zeroExtension ell Γ hΓ W hsep (trial ell (NeZero.ne ell) w) y^2 = (0 : ℝ) by rw [hy]; norm_num))
  rw [trialExtension_mass ell Γ hell h ha hΓ W hsep w hw hwW] at he
  have hh : ell*w = 0 := by simpa using he
  exact (ne_of_gt (mul_pos hell hw)) hh

/-- The literal radial derivative is Borel despite its two cutoff jumps. -/
theorem radial_measurable (w : ℝ) : Measurable (radialGradient ell (NeZero.ne ell) w) := by
  exact ((ThinPartCollarExtension.psiPrime_continuous w).measurable.indicator measurableSet_Icc).comp
    (ThinPartFermiRiemannian.radius_analytic ell).continuous.measurable

theorem radial_zero_outside (w W : ℝ) (hwW : w < W) (q : Space ell) (hq : q ∉ strip ell W) :
    radialGradient ell (NeZero.ne ell) w q = 0 := by
  by_contra hn
  exact hq (radial_tsupport_inside ell (deriv (ThinPartCollarIntegrals.psi w)) w W hwW (subset_tsupport _ hn))

theorem trialGradient_zero_outside (w W : ℝ) (hwW : w < W) (q : Space ell) (hq : q ∉ strip ell W) :
    trialGradient ell w q = 0 := by
  apply (globalCoordinates ell q).injective
  rw [trialGradient,field_coordinates,map_zero,radial_zero_outside ell w W hwW q hq]
  rfl

/-- Actual Borel measurability into the tangent bundle, rather than only scalar slot measurability. -/
theorem trialGradient_measurable (w : ℝ) :
    @Measurable (Space ell) (TangentBundle P (Space ell)) inferInstance (borel _)
      (fun q => (⟨q,trialGradient ell w q⟩ : TangentBundle P (Space ell))) := by
  letI : MeasurableSpace (TangentBundle P (Space ell)) := borel _
  letI : BorelSpace (TangentBundle P (Space ell)) := ⟨rfl⟩
  exact (ThinPartFermiWeakGradient.tangentRealization_continuous ell).measurable.comp
    (measurable_id.prodMk ((radial_measurable ell w).prodMk measurable_const))

/-- Actual tangent zero extension through the actual smooth isometric collar inverse. -/
def fieldExtension (h : LocalDisjoint Γ) (hΓ : periodGroup ell ≤ Γ) (W : ℝ)
    (hsep : Separated ell Γ W) (Y : Space ell → Plane) (y : Ambient Γ) : Plane := by
  letI := chartedSpace Γ h
  classical
  exact if hy : y ∈ Set.range (collarMap ell Γ hΓ W) then
    mfderiv P P (ambientMap ell Γ hΓ) (inversePoint ell Γ hΓ W hsep ⟨y,hy⟩)
      (Y (inversePoint ell Γ hΓ W hsep ⟨y,hy⟩)) else 0

theorem fieldExtension_apply (h : LocalDisjoint Γ) (hΓ : periodGroup ell ≤ Γ) (W : ℝ)
    (hsep : Separated ell Γ W) (Y : Space ell → Plane) (q : strip ell W) :
    letI := chartedSpace Γ h
    fieldExtension ell Γ h hΓ W hsep Y (collarMap ell Γ hΓ W q) =
      mfderiv P P (ambientMap ell Γ hΓ) q.val (Y q.val) := by
  letI := chartedSpace Γ h
  have hy : collarMap ell Γ hΓ W q ∈ Set.range (collarMap ell Γ hΓ W) := ⟨q,rfl⟩
  unfold fieldExtension
  rw [dif_pos hy]
  have hc := inversePoint_apply ell Γ hΓ W hsep q
  rw [hc]

theorem fieldExtension_outside (h : LocalDisjoint Γ) (hΓ : periodGroup ell ≤ Γ) (W : ℝ)
    (hsep : Separated ell Γ W) (Y : Space ell → Plane) (y : Ambient Γ)
    (hy : y ∉ Set.range (collarMap ell Γ hΓ W)) : fieldExtension ell Γ h hΓ W hsep Y y = 0 := by
  simp only [fieldExtension,dif_neg hy]

/-- The actual tangent map transports Borel fields; zero patching uses actual bundle Borel sets. -/
theorem fieldExtension_measurable (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (hΓ : periodGroup ell ≤ Γ) (W : ℝ) (hsep : Separated ell Γ W) (Y : Space ell → Plane) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    @Measurable (Space ell) (TangentBundle P (Space ell)) inferInstance (borel _)
      (fun q => (⟨q,Y q⟩ : TangentBundle P (Space ell))) →
    @Measurable (Ambient Γ) (TangentBundle P (Ambient Γ)) inferInstance (borel _)
      (fun y => (⟨y,fieldExtension ell Γ h hΓ W hsep Y y⟩ : TangentBundle P (Ambient Γ))) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : MeasurableSpace (TangentBundle P (Space ell)) := borel _
  letI : BorelSpace (TangentBundle P (Space ell)) := ⟨rfl⟩
  letI : MeasurableSpace (TangentBundle P (Ambient Γ)) := borel _
  letI : BorelSpace (TangentBundle P (Ambient Γ)) := ⟨rfl⟩
  intro hY
  classical
  let R := Set.range (collarMap ell Γ hΓ W)
  let c := inversePoint ell Γ hΓ W hsep
  have hm : Measurable (fun y : R => tangentMap P P (ambientMap ell Γ hΓ)
      (⟨c y,Y (c y)⟩ : TangentBundle P (Space ell))) :=
    ((ambientMap_analytic Γ h ha ell hΓ).continuous_tangentMap (by simp)).measurable.comp
      (hY.comp (inversePoint_continuous ell Γ hΓ W hsep).measurable)
  have hz : Measurable (fun y : (Rᶜ : Set (Ambient Γ)) => (⟨y.val,0⟩ : TangentBundle P (Ambient Γ))) :=
    (Bundle.Trivialization.continuous_zeroSection ℝ).measurable.comp measurable_subtypeVal
  have he : (fun y => (⟨y,fieldExtension ell Γ h hΓ W hsep Y y⟩ : TangentBundle P (Ambient Γ))) =
      fun y => if hy : y ∈ R then tangentMap P P (ambientMap ell Γ hΓ)
        (⟨c ⟨y,hy⟩,Y (c ⟨y,hy⟩)⟩ : TangentBundle P (Space ell)) else ⟨y,0⟩ := by
    funext y
    classical
    by_cases hy : y ∈ R
    · dsimp only [R,c] at hy ⊢
      simp only [fieldExtension,dif_pos hy]
      change (⟨y,mfderiv P P (ambientMap ell Γ hΓ) (c ⟨y,hy⟩) (Y (c ⟨y,hy⟩))⟩ : TangentBundle P (Ambient Γ)) =
        ⟨ambientMap ell Γ hΓ (c ⟨y,hy⟩),mfderiv P P (ambientMap ell Γ hΓ) (c ⟨y,hy⟩) (Y (c ⟨y,hy⟩))⟩
      rw [inversePoint_section]
    · dsimp only [R,c] at hy ⊢
      simp only [fieldExtension,dif_neg hy]
  rw [he]
  exact hm.dite hz (collar_range_open ell Γ hΓ W).measurableSet

/-- The literal ambient trial gradient, extended by zero outside the open collar. -/
def gradientExtension (h : LocalDisjoint Γ) (hΓ : periodGroup ell ≤ Γ) (W : ℝ)
    (hsep : Separated ell Γ W) (w : ℝ) : Ambient Γ → Plane :=
  fieldExtension ell Γ h hΓ W hsep (trialGradient ell w)

theorem gradientExtension_measurable (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (hΓ : periodGroup ell ≤ Γ) (W : ℝ) (hsep : Separated ell Γ W) (w : ℝ) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    @Measurable (Ambient Γ) (TangentBundle P (Ambient Γ)) inferInstance (borel _)
      (fun y => (⟨y,gradientExtension ell Γ h hΓ W hsep w y⟩ : TangentBundle P (Ambient Γ))) :=
  fieldExtension_measurable ell Γ h ha hΓ W hsep _ (trialGradient_measurable ell w)

/-- Actual installed norm square is the Borel scalar extension of the literal radial square. -/
theorem gradientExtension_norm_sq (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (hΓ : periodGroup ell ≤ Γ) (W : ℝ) (hsep : Separated ell Γ W) (w : ℝ) (y : Ambient Γ) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    (@norm (TangentSpace P y) _ (gradientExtension ell Γ h hΓ W hsep w y))^2 =
      zeroExtension ell Γ hΓ W hsep (fun q => radialGradient ell (NeZero.ne ell) w q^2) y := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  rw [← real_inner_self_eq_norm_sq,ThinPartAmbientMetric.installed_inner]
  by_cases hy : y ∈ Set.range (collarMap ell Γ hΓ W)
  · obtain ⟨q,rfl⟩ := hy
    rw [gradientExtension,fieldExtension_apply,zeroExtension_apply]
    exact ThinPartCollarTangent.pushed_trial_square ell Γ h ha hΓ w q.val
  · rw [gradientExtension,fieldExtension_outside ell Γ h hΓ W hsep _ y hy,
      zeroExtension_outside ell Γ hΓ W hsep _ y hy]
    simp only [map_zero,IsZeroApply.zero_apply]

/-- Actual ambient square integrability follows from full collar measure transport. -/
theorem gradientExtension_energy_integrable (hell : 0 < ell) (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (hΓ : periodGroup ell ≤ Γ) (W : ℝ) (hsep : Separated ell Γ W) (w : ℝ) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    Integrable (fun y => (@norm (TangentSpace P y) _ (gradientExtension ell Γ h hΓ W hsep w y))^2)
      (ThinPartAmbientVolume.metricVolume Γ h) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  simp_rw [gradientExtension_norm_sq]
  have hm := ThinPartFermiWeakGraph.radialGradient_memLp ell hell w
  exact scalarExtension_integrable ell Γ hell h ha hΓ W hsep _ ((radial_measurable ell w).pow_const 2)
    ((memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mp hm)

/-- Exact energy is now an actual full ambient-volume integral of the installed tangent norm. -/
theorem gradientExtension_energy (hell : 0 < ell) (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (hΓ : periodGroup ell ≤ Γ) (W : ℝ) (hsep : Separated ell Γ W) (w : ℝ) (hw : 0 < w) (hwW : w < W) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    (∫ y, (@norm (TangentSpace P y) _ (gradientExtension ell Γ h hΓ W hsep w y))^2
      ∂ThinPartAmbientVolume.metricVolume Γ h) =
      ell*(∫ r in -w..w, deriv (ThinPartCollarIntegrals.psi w) r^2*Real.cosh r) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  simp_rw [gradientExtension_norm_sq]
  rw [scalarExtension_integral ell Γ hell h ha hΓ W hsep _ ((radial_measurable ell w).pow_const 2)
    (fun q hq => by rw [radial_zero_outside ell w W hwW q hq]; norm_num)]
  rw [ThinPartFermiMetricVolume.metricVolume_eq_area ell hell]
  exact radial_energy ell hell w hw

/-- The sharp existing one-dimensional energy budget survives the actual ambient zero extension. -/
theorem gradientExtension_energy_upper (hell : 0 < ell) (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (hΓ : periodGroup ell ≤ Γ) (W : ℝ) (hsep : Separated ell Γ W) (w : ℝ) (hw : 0 < w) (hwW : w < W) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    (∫ y, (@norm (TangentSpace P y) _ (gradientExtension ell Γ h hΓ W hsep w y))^2
      ∂ThinPartAmbientVolume.metricVolume Γ h) ≤ ell*w*(1/2+Real.pi^2/(4*w^2)) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  rw [gradientExtension_energy ell Γ hell h ha hΓ W hsep w hw hwW]
  have hb := ThinPartCollarIntegrals.energy_upper w hw
  nlinarith [mul_le_mul_of_nonneg_left hb hell.le]

/-- Actual mixed cylinder pairing against an actual ambient test. -/
def pairing (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (hΓ : periodGroup ell ≤ Γ)
    (w : ℝ) (X : Ambient Γ → Plane) (q : Space ell) : ℝ := by
  letI := chartedSpace Γ h
  exact ThinPartAmbientMetric.metricMap Γ h ha (ambientMap ell Γ hΓ q)
    (mfderiv P P (ambientMap ell Γ hΓ) q (trialGradient ell w q)) (X (ambientMap ell Γ hΓ q))

theorem pairing_formula (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (hΓ : periodGroup ell ≤ Γ)
    (w : ℝ) (X : Ambient Γ → Plane) (q : Space ell) :
    pairing ell Γ h ha hΓ w X q = radialGradient ell (NeZero.ne ell) w q*
      (ThinPartFermiWeakTests.components ell (ThinPartCollarTangent.pullback ell Γ h hΓ X) q).1 := by
  letI := chartedSpace Γ h
  rw [pairing,ThinPartCollarTangent.mixed_metric ell Γ h ha hΓ X]
  unfold fiberMetric trialGradient
  rw [field_coordinates]
  simp only [ThinPartCollarCylinder.metric,Prod.fst_zero,Prod.snd_zero,mul_zero,zero_mul,add_zero]
  rfl

theorem pairing_measurable (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (hΓ : periodGroup ell ≤ Γ)
    (w : ℝ) (X : Ambient Γ → Plane) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    ContMDiff P (P).tangent 1 (fun y => (⟨y,X y⟩ : TangentBundle P (Ambient Γ))) →
      Measurable (pairing ell Γ h ha hΓ w X) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  intro hX
  have he : pairing ell Γ h ha hΓ w X = fun q => radialGradient ell (NeZero.ne ell) w q*
      (ThinPartFermiWeakTests.components ell (ThinPartCollarTangent.pullback ell Γ h hΓ X) q).1 :=
    funext (pairing_formula ell Γ h ha hΓ w X)
  rw [he]
  exact (radial_measurable ell w).mul
    (ThinPartCollarTangent.pullback_components_C1 ell Γ h ha hΓ X hX).continuous.measurable.fst

/-- Actual ambient mixed metric pairing is the scalar extension of the literal cylinder pairing. -/
theorem pairing_extension (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (hΓ : periodGroup ell ≤ Γ) (W : ℝ) (hsep : Separated ell Γ W) (w : ℝ) (X : Ambient Γ → Plane) :
    (fun y => ThinPartAmbientMetric.metricMap Γ h ha y (gradientExtension ell Γ h hΓ W hsep w y) (X y)) =
      zeroExtension ell Γ hΓ W hsep (pairing ell Γ h ha hΓ w X) := by
  apply scalar_reconstruction ell Γ hΓ W hsep
  · intro q hq
    rw [gradientExtension,show ambientMap ell Γ hΓ q = collarMap ell Γ hΓ W ⟨q,hq⟩ from rfl,
      fieldExtension_apply]
    rfl
  · intro y hy
    rw [gradientExtension,fieldExtension_outside ell Γ h hΓ W hsep _ y hy]
    simp only [map_zero,IsZeroApply.zero_apply]

theorem ambient_pairing_integrable (hell : 0 < ell) (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (hΓ : periodGroup ell ≤ Γ) (W : ℝ) (hsep : Separated ell Γ W) (w : ℝ) (X : Ambient Γ → Plane) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    ContMDiff P (P).tangent 1 (fun y => (⟨y,X y⟩ : TangentBundle P (Ambient Γ))) →
    Integrable (fun y => ThinPartAmbientMetric.metricMap Γ h ha y
      (gradientExtension ell Γ h hΓ W hsep w y) (X y)) (ThinPartAmbientVolume.metricVolume Γ h) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  intro hX
  rw [pairing_extension]
  exact scalarExtension_integrable ell Γ hell h ha hΓ W hsep _
    (pairing_measurable ell Γ h ha hΓ w X hX)
    (ThinPartCollarTangent.pullback_gradient_pairing_integrable ell Γ hell h ha hΓ w X hX)

theorem ambient_pairing_integral (hell : 0 < ell) (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (hΓ : periodGroup ell ≤ Γ) (W : ℝ) (hsep : Separated ell Γ W) (w : ℝ) (hwW : w < W) (X : Ambient Γ → Plane) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    ContMDiff P (P).tangent 1 (fun y => (⟨y,X y⟩ : TangentBundle P (Ambient Γ))) →
    (∫ y, ThinPartAmbientMetric.metricMap Γ h ha y (gradientExtension ell Γ h hΓ W hsep w y) (X y)
      ∂ThinPartAmbientVolume.metricVolume Γ h) =
      ∫ q, pairing ell Γ h ha hΓ w X q ∂ThinPartFermiMetricVolume.metricVolume ell := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  intro hX
  rw [pairing_extension]
  apply scalarExtension_integral ell Γ hell h ha hΓ W hsep _ (pairing_measurable ell Γ h ha hΓ w X hX)
  intro q hq
  rw [pairing_formula,radial_zero_outside ell w W hwW q hq,zero_mul]

/-- Literal trial times actual intrinsic ambient divergence, represented on the cylinder. -/
def trialDiv (h : LocalDisjoint Γ) (hΓ : periodGroup ell ≤ Γ) (w : ℝ) (X : Ambient Γ → Plane) (q : Space ell) : ℝ :=
  trial ell (NeZero.ne ell) w q*ThinPartAmbientDivergence.divergence Γ h X (ambientMap ell Γ hΓ q)

theorem trialDiv_measurable (hell : 0 < ell) (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (hΓ : periodGroup ell ≤ Γ) (w : ℝ) (hw : 0 < w) (X : Ambient Γ → Plane) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    ContMDiff P (P).tangent 1 (fun y => (⟨y,X y⟩ : TangentBundle P (Ambient Γ))) →
      Measurable (trialDiv ell Γ h hΓ w X) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  intro hX
  have he : trialDiv ell Γ h hΓ w X = fun q => trial ell (NeZero.ne ell) w q*
      ThinPartFermiWeakTests.divergence ell (ThinPartCollarTangent.pullback ell Γ h hΓ X) q := by
    funext q
    exact congrArg (fun r => trial ell (NeZero.ne ell) w q*r)
      (ThinPartAmbientDivergence.divergence_cylinder Γ ell hell h ha hΓ X hX q)
  rw [he]
  exact (trial_continuous ell (NeZero.ne ell) w hw).measurable.mul
    (ThinPartFermiWeakTests.divergence_continuous ell _
      (ThinPartCollarTangent.pullback_C1 ell Γ h ha hΓ X hX)).measurable

/-- The actual ambient trial-divergence product vanishes outside the collar without differentiating trial endpoints. -/
theorem trialDiv_extension (h : LocalDisjoint Γ) (hΓ : periodGroup ell ≤ Γ)
    (W : ℝ) (hsep : Separated ell Γ W) (w : ℝ) (X : Ambient Γ → Plane) :
    (fun y => zeroExtension ell Γ hΓ W hsep (trial ell (NeZero.ne ell) w) y*
      ThinPartAmbientDivergence.divergence Γ h X y) =
      zeroExtension ell Γ hΓ W hsep (trialDiv ell Γ h hΓ w X) := by
  apply scalar_reconstruction ell Γ hΓ W hsep
  · intro q hq
    rw [ThinPartCollarVolume.zeroExtension_pullback ell Γ hΓ W hsep _ q hq]
    rfl
  · intro y hy
    rw [zeroExtension_outside ell Γ hΓ W hsep _ y hy,zero_mul]

theorem ambient_trialDiv_integrable (hell : 0 < ell) (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (hΓ : periodGroup ell ≤ Γ) (W : ℝ) (hsep : Separated ell Γ W) (w : ℝ) (hw : 0 < w) (X : Ambient Γ → Plane) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    ContMDiff P (P).tangent 1 (fun y => (⟨y,X y⟩ : TangentBundle P (Ambient Γ))) →
    Integrable (fun y => zeroExtension ell Γ hΓ W hsep (trial ell (NeZero.ne ell) w) y*
      ThinPartAmbientDivergence.divergence Γ h X y) (ThinPartAmbientVolume.metricVolume Γ h) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  intro hX
  rw [trialDiv_extension]
  exact scalarExtension_integrable ell Γ hell h ha hΓ W hsep _
    (trialDiv_measurable ell Γ hell h ha hΓ w hw X hX)
    (ThinPartAmbientDivergence.divergence_product_integrable Γ ell hell h ha hΓ w X hX)

theorem ambient_trialDiv_integral (hell : 0 < ell) (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (hΓ : periodGroup ell ≤ Γ) (W : ℝ) (hsep : Separated ell Γ W) (w : ℝ) (hw : 0 < w) (hwW : w < W) (X : Ambient Γ → Plane) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    ContMDiff P (P).tangent 1 (fun y => (⟨y,X y⟩ : TangentBundle P (Ambient Γ))) →
    (∫ y, zeroExtension ell Γ hΓ W hsep (trial ell (NeZero.ne ell) w) y*
      ThinPartAmbientDivergence.divergence Γ h X y ∂ThinPartAmbientVolume.metricVolume Γ h) =
      ∫ q, trialDiv ell Γ h hΓ w X q ∂ThinPartFermiMetricVolume.metricVolume ell := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  intro hX
  rw [trialDiv_extension]
  apply scalarExtension_integral ell Γ hell h ha hΓ W hsep _ (trialDiv_measurable ell Γ hell h ha hΓ w hw X hX)
  intro q hq
  have hz : trial ell (NeZero.ne ell) w q = 0 := by
    by_contra hn
    exact hq (trial_tsupport_inside ell w W hwW (subset_tsupport _ hn))
  simp only [trialDiv,hz,zero_mul]

/-- Genuine weak gradient identity on full ambient metric volume for every actual global C1 test. -/
theorem weak_ambient_pairing (hell : 0 < ell) (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (hΓ : periodGroup ell ≤ Γ) (W : ℝ) (hsep : Separated ell Γ W) (w : ℝ) (hw : 0 < w) (hwW : w < W) (X : Ambient Γ → Plane) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    ContMDiff P (P).tangent 1 (fun y => (⟨y,X y⟩ : TangentBundle P (Ambient Γ))) →
    (∫ y, zeroExtension ell Γ hΓ W hsep (trial ell (NeZero.ne ell) w) y*
      ThinPartAmbientDivergence.divergence Γ h X y ∂ThinPartAmbientVolume.metricVolume Γ h) =
    -(∫ y, ThinPartAmbientMetric.metricMap Γ h ha y (gradientExtension ell Γ h hΓ W hsep w y) (X y)
      ∂ThinPartAmbientVolume.metricVolume Γ h) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  intro hX
  rw [ambient_trialDiv_integral ell Γ hell h ha hΓ W hsep w hw hwW X hX,
    ambient_pairing_integral ell Γ hell h ha hΓ W hsep w hwW X hX]
  exact ThinPartAmbientDivergence.weak_divergence_pairing Γ ell hell h ha hΓ w hw X hX

/-- The ambient weak gradient uses actual installed tangent inner products. -/
theorem weak_installed_pairing (hell : 0 < ell) (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (hΓ : periodGroup ell ≤ Γ) (W : ℝ) (hsep : Separated ell Γ W) (w : ℝ) (hw : 0 < w) (hwW : w < W) (X : Ambient Γ → Plane) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    letI : RiemannianBundle (fun y : Ambient Γ => TangentSpace P y) := ThinPartAmbientMetric.bundle Γ h ha
    ContMDiff P (P).tangent 1 (fun y => (⟨y,X y⟩ : TangentBundle P (Ambient Γ))) →
    (∫ y, zeroExtension ell Γ hΓ W hsep (trial ell (NeZero.ne ell) w) y*
      ThinPartAmbientDivergence.divergence Γ h X y ∂ThinPartAmbientVolume.metricVolume Γ h) =
    -(∫ y, @inner ℝ (TangentSpace P y) _ (gradientExtension ell Γ h hΓ W hsep w y) (X y)
      ∂ThinPartAmbientVolume.metricVolume Γ h) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun y : Ambient Γ => TangentSpace P y) := ThinPartAmbientMetric.bundle Γ h ha
  intro hX
  simp_rw [ThinPartAmbientMetric.installed_inner]
  exact weak_ambient_pairing ell Γ hell h ha hΓ W hsep w hw hwW X hX

/-- The concrete cyclic ell=1,w=1,W=2 model realizes the actual ambient energy bound. -/
theorem genuine_cyclic_energy :
    letI := chartedSpace (periodGroup 1) (cyclic_localDisjoint 1)
    letI := analytic_manifold (periodGroup 1) (cyclic_localDisjoint 1) (cyclic_analytic 1)
    letI : RiemannianBundle (fun y : Ambient (periodGroup 1) => TangentSpace P y) :=
      ThinPartAmbientMetric.bundle (periodGroup 1) (cyclic_localDisjoint 1) (cyclic_analytic 1)
    (∫ y, (@norm (TangentSpace P y) _ (gradientExtension 1 (periodGroup 1) (cyclic_localDisjoint 1) le_rfl 2 (cyclic_separated 1 2) 1 y))^2
      ∂ThinPartAmbientVolume.metricVolume (periodGroup 1) (cyclic_localDisjoint 1)) ≤ 1/2+Real.pi^2/4 := by
  simpa only [one_mul,one_pow,mul_one] using gradientExtension_energy_upper 1 (periodGroup 1) zero_lt_one
    (cyclic_localDisjoint 1) (cyclic_analytic 1) le_rfl 2 (cyclic_separated 1 2) 1 zero_lt_one (by norm_num)

end Bolza.ThinPartCollarWeakExtension
