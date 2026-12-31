/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartEuclideanApproximation

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartEuclideanTranslation
open Topology MeasureTheory Set Filter Metric ContinuousLinearMap
open scoped ENNReal ContDiff Convolution Pointwise
open ThinPartFermi ThinPartEuclideanSmoothing ThinPartEuclideanApproximation
local notation "M" => (lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)
local instance planeHaar : Measure.IsAddHaarMeasure (volume : Measure Plane) :=
  ThinPartEuclideanSmoothing.planeHaar

/-- Actual Euclidean translations act on L2 using the installed invariant volume. -/
def translate (b : Plane) (f : L2) : L2 :=
  Lp.compMeasurePreserving (fun x => x+b) (measurePreserving_add_right (volume : Measure Plane) b) f

theorem translate_ae (b : Plane) (f : L2) : ∀ᵐ x, translate b f x = f (x+b) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_add_right (volume : Measure Plane) b)

theorem translate_norm (b : Plane) (f : L2) : ‖translate b f‖ = ‖f‖ :=
  Lp.norm_compMeasurePreserving f (measurePreserving_add_right (volume : Measure Plane) b)

theorem translate_sub_norm (b : Plane) (f g : L2) :
    ‖translate b f-translate b g‖ = ‖f-g‖ := by
  unfold translate
  rw [← map_sub]
  exact Lp.norm_compMeasurePreserving (f-g) _

theorem translate_isometry (b : Plane) : Isometry (translate b) :=
  Isometry.of_dist_eq (fun f g => by simpa only [dist_eq_norm] using translate_sub_norm b f g)

theorem translate_tendsto (b : Plane) (F : ℕ → L2) (f : L2)
    (ht : Tendsto F atTop (𝓝 f)) : Tendsto (fun n => translate b (F n)) atTop (𝓝 (translate b f)) :=
  ((translate_isometry b).continuous.tendsto f).comp ht

/-- Selected L2 representatives are correctly translated even when the original scalar was literal. -/
theorem translate_toLp_ae (b : Plane) (F : Plane → ℝ) (hf : MemLp F 2 volume) :
    ∀ᵐ x, translate b (hf.toLp F) x = F (x+b) := by
  filter_upwards [translate_ae b (hf.toLp F),
    (measurePreserving_add_right (volume : Measure Plane) b).quasiMeasurePreserving.ae hf.coeFn_toLp]
    with x hx hy
  exact hx.trans hy

/-- The unit-time averaging measure is literal restricted Lebesgue measure. -/
def unitMeasure : Measure ℝ := volume.restrict (Icc 0 1)
local instance unitFinite : IsFiniteMeasure unitMeasure := by unfold unitMeasure; infer_instance

theorem unit_mass : unitMeasure.real univ = 1 := by
  simp [unitMeasure,measureReal_def,Real.volume_Icc]

/-- A scalar variance identity gives the exact square bound for unit-time averages. -/
theorem unit_square_le (q : ℝ → ℝ) (hq : Continuous q) :
    (∫ s, q s ∂unitMeasure)^2 ≤ ∫ s, (q s)^2 ∂unitMeasure := by
  let A := ∫ s, q s ∂unitMeasure
  have hi : Integrable q unitMeasure := hq.integrableOn_Icc
  have hi2 : Integrable (fun s => (q s)^2) unitMeasure := (hq.pow 2).integrableOn_Icc
  have hi1 : Integrable (fun s => 2*A*q s) unitMeasure := hi.const_mul (2*A)
  have hc : Integrable (fun _ : ℝ => A^2) unitMeasure := integrable_const _
  have hiA : Integrable (fun s => (q s)^2-2*A*q s) unitMeasure := hi2.sub hi1
  have he : (fun s => (q s-A)^2) = fun s => (q s)^2-2*A*q s+A^2 := by funext s; ring
  have hn := integral_nonneg (μ := unitMeasure) (fun s => sq_nonneg (q s-A))
  rw [he,integral_add hiA hc,integral_sub hi2 hi1,integral_const_mul,
    integral_const,unit_mass] at hn
  change 0 ≤ (∫ s, (q s)^2 ∂unitMeasure)-2*A*A+1 • A^2 at hn
  simp only [one_smul] at hn
  change A^2 ≤ ∫ s, (q s)^2 ∂unitMeasure
  nlinarith

/-- The actual straight segment has its literal directional derivative. -/
theorem segment_derivative (F : Plane → ℝ) (hF : ContDiff ℝ 1 F)
    (x v : Plane) (t s : ℝ) :
    HasDerivAt (fun r : ℝ => F (x+r • (t • v)))
      (t*fderiv ℝ F (x+s • (t • v)) v) s := by
  have hh := (hF.differentiable one_ne_zero (x+s • (t • v))).hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_const s x).add ((hasDerivAt_id s).smul_const (t • v)))
  simpa only [Function.comp_def,Pi.add_apply,id_eq,one_smul,zero_add,map_smul,smul_eq_mul] using hh

/-- Actual FTC and unit-time Jensen control each smooth translation increment. -/
theorem smooth_increment_sq (F : Plane → ℝ) (hF : ContDiff ℝ 1 F)
    (x v : Plane) (t : ℝ) :
    (F (x+t • v)-F x)^2 ≤ t^2*∫ s, (fderiv ℝ F (x+s • (t • v)) v)^2 ∂unitMeasure := by
  have hq : Continuous (fun s : ℝ => fderiv ℝ F (x+s • (t • v)) v) :=
    ((hF.continuous_fderiv one_ne_zero).comp (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const
  have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => segment_derivative F hF x v t s)
    ((continuous_const.mul hq).intervalIntegrable (μ := volume) 0 1)
  rw [intervalIntegral.integral_of_le zero_le_one,restrict_Ioc_eq_restrict_Icc] at hf
  have he : F (x+t • v)-F x = t*∫ s, fderiv ℝ F (x+s • (t • v)) v ∂unitMeasure := by
    simpa [unitMeasure,integral_const_mul] using hf.symm
  rw [he,mul_pow]
  exact mul_le_mul_of_nonneg_left (unit_square_le _ hq) (sq_nonneg t)

/-- Translation preserves literal square integrability and square mass. -/
theorem translated_square (g : Plane → ℝ) (hg : MemLp g 2 volume) (b : Plane) :
    Integrable (fun x => (g (x+b))^2) volume ∧
      (∫ x, (g (x+b))^2) = ∫ x, (g x)^2 := by
  have hi := (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mp hg
  have hm := measurePreserving_add_right (volume : Measure Plane) b
  exact ⟨hm.integrable_comp_of_integrable hi,
    hm.integral_comp (Homeomorph.addRight b).measurableEmbedding (fun x => (g x)^2)⟩

/-- The derivative square along a whole segment is jointly integrable, derived from its
invariant L2 mass and the finite time measure, without a domination premise. -/
theorem segment_square_integrable (g : Plane → ℝ) (hg : MemLp g 2 volume)
    (hgc : Continuous g) (b : Plane) :
    Integrable (fun p : ℝ × Plane => (g (p.2+p.1 • b))^2) (unitMeasure.prod volume) := by
  have hm : Continuous (fun p : ℝ × Plane => (g (p.2+p.1 • b))^2) := by fun_prop
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  refine ⟨Eventually.of_forall (fun s => (translated_square g hg (s • b)).1),?_⟩
  have hi : Integrable (fun _ : ℝ => ∫ x, (g x)^2) unitMeasure := integrable_const _
  apply hi.congr
  filter_upwards with s
  simp only [Real.norm_eq_abs,abs_pow,sq_abs]
  exact (translated_square g hg (s • b)).2.symm

/-- Fubini transports full segment derivative-square mass back to the original L2 mass. -/
theorem segment_square_mass (g : Plane → ℝ) (hg : MemLp g 2 volume)
    (hgc : Continuous g) (b : Plane) :
    Integrable (fun x => ∫ s, (g (x+s • b))^2 ∂unitMeasure) volume ∧
    (∫ x, ∫ s, (g (x+s • b))^2 ∂unitMeasure) = ∫ x, (g x)^2 := by
  have hi := segment_square_integrable g hg hgc b
  refine ⟨hi.integral_prod_right,?_⟩
  rw [← integral_integral_swap hi]
  simp_rw [(translated_square g hg (_ • b)).2]
  rw [integral_const,unit_mass,one_smul]

/-- Smooth full-plane L2 values obey the quantitative translation bound with their actual
directional derivative L2 mass. All joint/time integrability is derived. -/
theorem smooth_translation_sq (F : Plane → ℝ) (hF : ContDiff ℝ 1 F)
    (hf : MemLp F 2 volume) (v : Plane) (hg : MemLp (fun x => fderiv ℝ F x v) 2 volume) (t : ℝ) :
    (∫ x, (F (x+t • v)-F x)^2) ≤ t^2*∫ x, (fderiv ℝ F x v)^2 := by
  have hgc : Continuous (fun x => fderiv ℝ F x v) :=
    (hF.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hq := segment_square_mass _ hg hgc (t • v)
  have hft : MemLp (fun x => F (x+t • v)-F x) 2 volume :=
    (hf.comp_measurePreserving (measurePreserving_add_right (volume : Measure Plane) (t • v))).sub hf
  have hil := (memLp_two_iff_integrable_sq hft.aestronglyMeasurable).mp hft
  calc
    _ ≤ ∫ x, t^2*∫ s, (fderiv ℝ F (x+s • (t • v)) v)^2 ∂unitMeasure :=
      integral_mono hil (hq.1.const_mul (t^2)) (fun x => smooth_increment_sq F hF x v t)
    _ = _ := by rw [integral_const_mul,hq.2]

/-- The smooth estimate holds on the actual translated L2 classes. -/
theorem smooth_translation_bound (F : Plane → ℝ) (hF : ContDiff ℝ 1 F)
    (hf : MemLp F 2 volume) (v : Plane) (hg : MemLp (fun x => fderiv ℝ F x v) 2 volume) (t : ℝ) :
    ‖translate (t • v) (hf.toLp F)-hf.toLp F‖ ≤ |t| *‖hg.toLp (fun x => fderiv ℝ F x v)‖ := by
  have hn : ‖translate (t • v) (hf.toLp F)-hf.toLp F‖^2 = ∫ x, (F (x+t • v)-F x)^2 := by
    rw [norm_sq]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (translate (t • v) (hf.toLp F)) (hf.toLp F),
      translate_toLp_ae (t • v) F hf,hf.coeFn_toLp] with x hx hy hz
    rw [hx,Pi.sub_apply,hy,hz]
  have hgN : ‖hg.toLp (fun x => fderiv ℝ F x v)‖^2 = ∫ x, (fderiv ℝ F x v)^2 := by
    rw [norm_sq]
    apply integral_congr_ae
    filter_upwards [hg.coeFn_toLp] with x hx
    rw [hx]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (abs_nonneg _) (norm_nonneg _))).mp
  rw [hn,mul_pow,sq_abs,hgN]
  exact smooth_translation_sq F hF hf v hg t

/-- The quantitative smooth bound passes to any actual full-plane L2 weak derivative,
using the proved strong mollifier approximation on the original value. -/
theorem weak_translation_bound (f g : L2) (v : Plane)
    (hw : ∀ φ : Plane → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      (∫ x, f x*fderiv ℝ φ x v) = -(∫ x, g x*φ x)) (t : ℝ) :
    ‖translate (t • v) f-f‖ ≤ |t| *‖g‖ := by
  have hbound (n : ℕ) : ‖translate (t • v) (mollify n f)-mollify n f‖ ≤ |t| *‖g‖ := by
    let F : Plane → ℝ := f ⋆[M,volume] (ThinPartLocalRigidity.bump n).normed volume
    have hF : ContDiff ℝ 1 F := (mollify_contDiff n f).of_le (by norm_num)
    have hf : MemLp F 2 volume := MemLp.ae_eq (mollify_ae n f) (Lp.memLp _)
    have hga : ∀ᵐ x, mollify n g x = fderiv ℝ F x v := by
      filter_upwards [mollify_ae n g] with x hx
      exact hx.trans (convolution_weak_derivative f g v _
        (ThinPartLocalRigidity.bump n).contDiff_normed
        (ThinPartLocalRigidity.bump n).hasCompactSupport_normed hw x).symm
    have hg : MemLp (fun x => fderiv ℝ F x v) 2 volume := MemLp.ae_eq hga (Lp.memLp _)
    have hfe : hf.toLp F = mollify n f := by
      apply Lp.ext
      exact hf.coeFn_toLp.trans (Filter.EventuallyEq.symm (mollify_ae n f))
    have hge : hg.toLp (fun x => fderiv ℝ F x v) = mollify n g := by
      apply Lp.ext
      exact hg.coeFn_toLp.trans (Filter.EventuallyEq.symm hga)
    have hh := smooth_translation_bound F hF hf v hg t
    rw [hfe,hge] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (mollify_norm n g) (abs_nonneg t))
  have ht := ((translate_tendsto (t • v) _ _ (mollify_tendsto f)).sub (mollify_tendsto f)).norm
  exact le_of_tendsto ht (Eventually.of_forall hbound)

/-- Actual translated classes compose by addition, including their selected representative laws. -/
theorem translate_add (b c : Plane) (f : L2) :
    translate (b+c) f = translate b (translate c f) := by
  apply Lp.ext
  filter_upwards [translate_ae (b+c) f,translate_ae b (translate c f),
    (measurePreserving_add_right (volume : Measure Plane) b).quasiMeasurePreserving.ae (translate_ae c f)]
    with x hx hy hz
  rw [hx,hy,hz,add_assoc]

/-- The actual increment norm is subadditive in the translation vector. -/
theorem translation_increment_add (b c : Plane) (f : L2) :
    ‖translate (b+c) f-f‖ ≤ ‖translate b f-f‖+‖translate c f-f‖ := by
  rw [translate_add]
  calc
    _ ≤ ‖translate b (translate c f)-translate b f‖+‖translate b f-f‖ := by
      simpa only [dist_eq_norm] using dist_triangle (translate b (translate c f)) (translate b f) f
    _ = ‖translate b f-f‖+‖translate c f-f‖ := by rw [translate_sub_norm]; ring

open scoped UpperHalfPlane Manifold
open ThinPartEmbeddedCollar ThinPartAmbientCharts ThinPartAmbientScalarH1
variable (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
variable (C : ThinPartAmbientL2.Cover Γ h) (z : ℍ) (a : Plane → ℝ)
variable (ha' : ContDiff ℝ 1 a) (hc : HasCompactSupport a)
variable (hs : tsupport a ⊆ (localChart Γ h z).target)

/-- Every actual localized complete-H1 value obeys the translation bound with its selected
weak directional derivative. No classical derivative of the original value is assumed. -/
theorem localized_translation_bound (v : Plane) (u : ScalarH1 C ha) (t : ℝ) :
    ‖translate (t • v) (ThinPartEuclideanH1.localizedValue Γ h ha C z a ha' hc u)-
      ThinPartEuclideanH1.localizedValue Γ h ha C z a ha' hc u‖ ≤
      |t| *‖ThinPartEuclideanH1.localizedDerivative Γ h ha C z a ha' hc hs v u‖ :=
  weak_translation_bound _ _ v (fun φ hφ hcφ =>
    (ThinPartEuclideanH1.localized_weak Γ h ha C z a ha' hc hs v u φ hφ hcφ).2.2) t

include hs in
/-- A fixed direction has a quantitative translation bound uniform over the actual H1 carrier. -/
theorem localized_direction_uniform (v : Plane) :
    letI := scalarNormedGroup C ha
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (u : ScalarH1 C ha) (t : ℝ),
      ‖translate (t • v) (ThinPartEuclideanH1.localizedValue Γ h ha C z a ha' hc u)-
        ThinPartEuclideanH1.localizedValue Γ h ha C z a ha' hc u‖ ≤ |t| *B*‖u‖ := by
  letI := scalarNormedGroup C ha
  obtain ⟨B,hB,hbound⟩ := ThinPartEuclideanH1.localized_bounded Γ h ha C z a ha' hc hs v
  refine ⟨B,hB,fun u t => ?_⟩
  have hg : ‖ThinPartEuclideanH1.localizedDerivative Γ h ha C z a ha' hc hs v u‖ ≤ B*‖u‖ := by
    have hh := hbound u
    have hn := norm_nonneg (ThinPartEuclideanH1.localizedValue Γ h ha C z a ha' hc u)
    linarith
  exact (localized_translation_bound Γ h ha C z a ha' hc hs v u t).trans
    (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hg (abs_nonneg t))

include hs in
/-- Two actual coordinate directions give a uniform translation estimate for every vector.
The vector norm is the installed product norm on Plane, with no metric convention change. -/
theorem localized_uniform_translation :
    letI := scalarNormedGroup C ha
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (u : ScalarH1 C ha) (b : Plane),
      ‖translate b (ThinPartEuclideanH1.localizedValue Γ h ha C z a ha' hc u)-
        ThinPartEuclideanH1.localizedValue Γ h ha C z a ha' hc u‖ ≤ ‖b‖*B*‖u‖ := by
  letI := scalarNormedGroup C ha
  obtain ⟨B1,hB1,h1⟩ := localized_direction_uniform Γ h ha C z a ha' hc hs (1,0)
  obtain ⟨B2,hB2,h2⟩ := localized_direction_uniform Γ h ha C z a ha' hc hs (0,1)
  refine ⟨B1+B2,add_nonneg hB1 hB2,fun u b => ?_⟩
  have he : b = b.1 • ((1,0) : Plane)+b.2 • ((0,1) : Plane) := by ext <;> simp
  have hh := translation_increment_add (b.1 • ((1,0) : Plane)) (b.2 • ((0,1) : Plane))
    (ThinPartEuclideanH1.localizedValue Γ h ha C z a ha' hc u)
  rw [← he] at hh
  have hn1 : |b.1| ≤ ‖b‖ := by simpa only [Real.norm_eq_abs] using norm_fst_le b
  have hn2 : |b.2| ≤ ‖b‖ := by simpa only [Real.norm_eq_abs] using norm_snd_le b
  have hb1 := mul_le_mul_of_nonneg_right hn1 (mul_nonneg hB1 (norm_nonneg u))
  have hb2 := mul_le_mul_of_nonneg_right hn2 (mul_nonneg hB2 (norm_nonneg u))
  have ht1 := h1 u b.1
  have ht2 := h2 u b.2
  nlinarith

/-- Genuine cyclic nonzero localized values have the derived quantitative L2 translation law. -/
theorem genuine_cyclic_translation :
    let Γ := periodGroup 1
    let h := ThinPartAmbientCharts.cyclic_localDisjoint 1
    let ha := ThinPartAmbientCharts.cyclic_analytic 1
    let C := ThinPartAmbientL2.canonicalCover Γ h
    ∃ (z : ℍ) (a : Plane → ℝ) (ha' : ContDiff ℝ 1 a) (hc : HasCompactSupport a)
      (hs : tsupport a ⊆ (localChart Γ h z).target) (u : ScalarH1 C ha),
      let f := ThinPartEuclideanH1.localizedValue Γ h ha C z a ha' hc u
      f ≠ 0 ∧ ∃ B : ℝ, 0 ≤ B ∧ ∀ b : Plane, ‖translate b f-f‖ ≤ B*‖b‖ := by
  obtain ⟨z,a,ha',hc,hs,u,hu⟩ := ThinPartEuclideanH1.genuine_cyclic_localization
  let Γ := periodGroup 1
  let h := ThinPartAmbientCharts.cyclic_localDisjoint 1
  let ha := ThinPartAmbientCharts.cyclic_analytic 1
  let C := ThinPartAmbientL2.canonicalCover Γ h
  letI := scalarNormedGroup C ha
  obtain ⟨B,hB,hbound⟩ := localized_uniform_translation Γ h ha C z a ha' hc hs
  refine ⟨z,a,ha',hc,hs,u,hu,B*‖u‖,mul_nonneg hB (norm_nonneg _),fun b => ?_⟩
  have hh := hbound u b
  nlinarith

end Bolza.ThinPartEuclideanTranslation
