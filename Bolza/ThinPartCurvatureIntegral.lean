/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartSourceMetricRegularity

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartCurvatureIntegral
open Topology Filter MeasureTheory Bundle
open scoped ContDiff Manifold Bundle UpperHalfPlane ENNReal
open ThinPartFermi ThinPartCurvatureLocality
local notation "P" => 𝓘(ℝ, Plane)

section Metric
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold P ω M]
    [RiemannianBundle (fun q : M => TangentSpace P q)]
    [IsContMDiffRiemannianBundle P 1 Plane (fun q : M => TangentSpace P q)]
variable (f : Plane → M) (sm : IsLocalDiffeomorph P P ω f)

/-- The literal sectional expression of the actual Levi-Civita connection on analytic inverse-branch frames. -/
def frameSectional (p u v : Plane) : ℝ :=
  inner ℝ (ThinPartConnectionTransport.curvature M (localFrame f sm p u)
    (localFrame f sm p v) (localFrame f sm p v) (f p)) (mfderiv P P f p u) /
      (inner ℝ (mfderiv P P f p u) (mfderiv P P f p u) *
        inner ℝ (mfderiv P P f p v) (mfderiv P P f p v) -
          (inner ℝ (mfderiv P P f p u) (mfderiv P P f p v))^2)

/-- A global curvature function, defined by actual sectional curvature at a chosen covering preimage. -/
def gaussian (sf : Function.Surjective f) (q : M) : ℝ :=
  frameSectional f sm (Classical.choose (sf q)) (1,0) (0,1)

/-- The sectional expression defining the global function is evaluated at the original point. -/
theorem selected_point (sf : Function.Surjective f) (q : M) :
    f (Classical.choose (sf q)) = q := Classical.choose_spec (sf q)

variable (hm : ∀ (p u v : Plane), ThinPartSourceMetricRegularity.pairing (f p)
    (mfderiv P P f p u) (mfderiv P P f p v) = ThinPartFermiCurvature.metric p u v)
include hm

/-- Every genuine coordinate basis has curvature minus one for the actual connection. -/
theorem frameSectional_eq (p u v : Plane) (hd : u.1*v.2-u.2*v.1 ≠ 0) :
    frameSectional f sm p u v = -1 := by
  letI : RiemannianBundle (fun p : Plane => TangentSpace P p) := ThinPartFermiCurvature.bundle
  exact localFrame_sectional f sm (fun p u v => (hm p u v).trans
    (ThinPartFermiCurvature.installed_inner p u v).symm) p u v hd

/-- The value is derived from Levi-Civita curvature, rather than assigned as a constant. -/
theorem gaussian_eq (sf : Function.Surjective f) (q : M) : gaussian f sm sf q = -1 := by
  exact frameSectional_eq f sm hm _ (1,0) (0,1) (by norm_num)

/-- Choice of lift and of nondegenerate analytic frame does not change the curvature function. -/
theorem frame_independence (sf : Function.Surjective f) (p u v : Plane)
    (hd : u.1*v.2-u.2*v.1 ≠ 0) :
    frameSectional f sm p u v = gaussian f sm sf (f p) := by
  rw [frameSectional_eq f sm hm p u v hd,gaussian_eq f sm hm sf]

/-- The same function equals sectional curvature on every admitted C2 extension, in the installed metric. -/
theorem arbitrary_sectional (sf : Function.Surjective f) (p : Plane)
    (X Y : (q : M) → TangentSpace P q)
    (hX : MDifferentiableAt P (P).tangent (fun q => (⟨q,X q⟩ : TangentBundle P M)) (f p))
    (hY : ContMDiffAt P (P).tangent 2 (fun q => (⟨q,Y q⟩ : TangentBundle P M)) (f p))
    (hd : inner ℝ (X (f p)) (X (f p)) * inner ℝ (Y (f p)) (Y (f p)) -
      (inner ℝ (X (f p)) (Y (f p)))^2 ≠ 0) :
    inner ℝ (ThinPartConnectionTransport.curvature M X Y Y (f p)) (X (f p)) /
      (inner ℝ (X (f p)) (X (f p)) * inner ℝ (Y (f p)) (Y (f p)) -
        (inner ℝ (X (f p)) (Y (f p)))^2) = gaussian f sm sf (f p) := by
  letI : RiemannianBundle (fun p : Plane => TangentSpace P p) := ThinPartFermiCurvature.bundle
  rw [gaussian_eq f sm hm sf]
  exact ThinPartCurvatureThird.target_sectional_C2 f sm (fun p u v => (hm p u v).trans
    (ThinPartFermiCurvature.installed_inner p u v).symm) p X Y hX hY hd

/-- Although preimages were chosen without continuity, the derived geometric function is continuous. -/
theorem gaussian_continuous (sf : Function.Surjective f) : Continuous (gaussian f sm sf) := by
  have he : gaussian f sm sf = fun _ => (-1 : ℝ) := funext (gaussian_eq f sm hm sf)
  rw [he]
  exact continuous_const

end Metric

section OriginalCover
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold P ω M]
    [RiemannianBundle (fun q : M => TangentSpace P q)]
variable (pr : ℍ → M) (sm : IsLocalDiffeomorph 𝓘(ℝ,ℂ) P ω pr)
    (hg : ∀ (z : ℍ) (u v : TangentSpace 𝓘(ℝ,ℂ) z),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) P pr z u) (mfderiv 𝓘(ℝ,ℂ) P pr z v) =
        upperMetric z (ThinPartFermiCovering.realTangent z u) (ThinPartFermiCovering.realTangent z v))
    (sp : Function.Surjective pr)

/-- Global original-source Gaussian curvature from its actual connection; metric regularity is derived. -/
def sourceGaussian : M → ℝ :=
  letI := ThinPartSourceMetricRegularity.source_analytic_bundle pr sm hg sp
  gaussian (pr ∘ lift 1) (ThinPartSourceMetricRegularity.cover_local pr sm)
    (sp.comp (ThinPartFermi.homeomorph 1 one_ne_zero).surjective)

theorem sourceGaussian_eq (q : M) : sourceGaussian pr sm hg sp q = -1 := by
  letI := ThinPartSourceMetricRegularity.source_analytic_bundle pr sm hg sp
  exact gaussian_eq (pr ∘ lift 1) (ThinPartSourceMetricRegularity.cover_local pr sm)
    (ThinPartSourceMetricRegularity.cover_pairing pr sm hg) _ q

/-- Actual geometric curvature is independent of which surjective analytic-isometric cover is used. -/
theorem sourceGaussian_cover_independent (pr' : ℍ → M)
    (sm' : IsLocalDiffeomorph 𝓘(ℝ,ℂ) P ω pr')
    (hg' : ∀ (z : ℍ) (u v : TangentSpace 𝓘(ℝ,ℂ) z),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) P pr' z u) (mfderiv 𝓘(ℝ,ℂ) P pr' z v) =
        upperMetric z (ThinPartFermiCovering.realTangent z u) (ThinPartFermiCovering.realTangent z v))
    (sp' : Function.Surjective pr') :
    sourceGaussian pr sm hg sp = sourceGaussian pr' sm' hg' sp' := by
  funext q
  rw [sourceGaussian_eq,sourceGaussian_eq]

variable [MeasurableSpace M] [BorelSpace M]

theorem sourceGaussian_measurable : Measurable (sourceGaussian pr sm hg sp) := by
  have he : sourceGaussian pr sm hg sp = fun _ => (-1 : ℝ) := funext (sourceGaussian_eq pr sm hg sp)
  rw [he]
  exact measurable_const

/-- A finite Gram volume is required for integrability; noncompact infinite-volume examples are retained. -/
theorem sourceGaussian_integrable_iff (μ : Measure M) :
    Integrable (sourceGaussian pr sm hg sp) μ ↔ IsFiniteMeasure μ := by
  have he : sourceGaussian pr sm hg sp = fun _ => (-1 : ℝ) := funext (sourceGaussian_eq pr sm hg sp)
  rw [he]
  exact integrable_const_iff_isFiniteMeasure (by norm_num : (-1 : ℝ) ≠ 0)

/-- The actual curvature integral is minus the finite area. No Euler-characteristic identity is assumed. -/
theorem sourceGaussian_integral (μ : Measure M) [IsFiniteMeasure μ] :
    (∫ q, sourceGaussian pr sm hg sp q ∂μ) = -(μ Set.univ).toReal := by
  have he : sourceGaussian pr sm hg sp = fun _ => (-1 : ℝ) := funext (sourceGaussian_eq pr sm hg sp)
  rw [he,integral_const]
  simp [measureReal_def]

end OriginalCover

section OriginalGramVolume
open ThinPartEmbeddedCollar ThinPartAmbientCharts
variable (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
variable {M : Type*} [PseudoEMetricSpace M] [ChartedSpace Plane M] [IsManifold P ω M]
    [RiemannianBundle (fun q : M => TangentSpace P q)] [MeasurableSpace M] [BorelSpace M]
variable (pr : ℍ → M) (e : Ambient Γ ≃ₜ M) (ep : ∀ z, e (ambientProjection Γ z) = pr z)
    (sm : IsLocalDiffeomorph 𝓘(ℝ,ℂ) P ω pr)
    (hg : ∀ (z : ℍ) (u v : TangentSpace 𝓘(ℝ,ℂ) z),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) P pr z u) (mfderiv 𝓘(ℝ,ℂ) P pr z v) =
        upperMetric z (ThinPartFermiCovering.realTangent z u) (ThinPartFermiCovering.realTangent z v))

include e ep in
/-- Whole-source reconstruction supplies covering surjectivity, with no compactness premise. -/
theorem source_surjective : Function.Surjective pr := by
  intro y
  obtain ⟨q,rfl⟩ := e.surjective y
  exact ⟨q.out,(ep q.out).symm.trans (congrArg e (Quotient.out_eq q))⟩

/-- The actual original inverse-chart Gram determinant gives the curvature density minus cosh. -/
theorem original_chart_density (z : ℍ) (p : Plane) :
    sourceGaussian pr sm hg (source_surjective Γ pr e ep)
      ((ThinPartSourceVolume.chart Γ h e z).symm p) *
        Real.sqrt (ThinPartSourceVolume.chartGram Γ h e z p).det = -Real.cosh p.1 := by
  rw [sourceGaussian_eq,ThinPartSourceVolume.chart_density Γ h pr e ep sm hg]
  ring

include ep sm hg in
/-- Compactness gives finite actual original Gram volume, rather than a numerical area. -/
theorem original_finite_volume [CompactSpace M] :
    IsFiniteMeasure (ThinPartSourceVolume.metricVolume Γ h e) := by
  letI : CompactSpace (Ambient Γ) := e.symm.compactSpace
  letI := ThinPartUniformizingAction.finite_volume Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
  constructor
  rw [ThinPartSourceVolume.total_volume Γ h pr e ep sm hg]
  exact measure_lt_top _ _

/-- Global actual geometric curvature integral for the compact original source and its glued Gram measure. -/
theorem original_curvature_integral [CompactSpace M] :
    (∫ q, sourceGaussian pr sm hg (source_surjective Γ pr e ep) q
      ∂ThinPartSourceVolume.metricVolume Γ h e) =
        -(ThinPartSourceVolume.metricVolume Γ h e Set.univ).toReal := by
  letI := original_finite_volume Γ h pr e ep sm hg
  exact sourceGaussian_integral pr sm hg _ _

/-- Any separately specified measure with the literal local Gram laws has this same curvature integral. -/
theorem specified_measure_integral [CompactSpace M] (μ : Measure M)
    (hμ : ∀ z, μ.restrict (ThinPartSourceVolume.chart Γ h e z).source =
      ThinPartSourceVolume.chartMeasure Γ h e z) :
    IsFiniteMeasure μ ∧
      (∫ q, sourceGaussian pr sm hg (source_surjective Γ pr e ep) q ∂μ) = -(μ Set.univ).toReal := by
  have he := ThinPartSourceVolume.metricVolume_unique Γ h pr e ep sm hg μ hμ
  subst μ
  exact ⟨original_finite_volume Γ h pr e ep sm hg,original_curvature_integral Γ h pr e ep sm hg⟩

end OriginalGramVolume

section Native
open ThinPartEmbeddedCollar ThinPartAmbientCharts

/-- The whole native quotient's Gaussian curvature uses its installed metric and actual covering. -/
def nativeGaussian (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) : Ambient Γ → ℝ := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) :=
    ThinPartAmbientMetric.bundle Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
  exact sourceGaussian (ambientProjection Γ) (ThinPartSmoothSource.projection_local_diffeomorph Γ h)
    (ThinPartAmbientMetric.installed_projection_inner Γ h (ThinPartIsometryAnalytic.groups_analytic Γ))
    (fun q => ⟨q.out,Quotient.out_eq q⟩)

theorem nativeGaussian_eq (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (q : Ambient Γ) :
    nativeGaussian Γ h q = -1 := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) :=
    ThinPartAmbientMetric.bundle Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
  exact sourceGaussian_eq _ _ _ _ q

/-- Compact native sources have the actual Gram-volume curvature integral minus area. -/
theorem native_curvature_integral (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] :
    Integrable (nativeGaussian Γ h) (ThinPartAmbientVolume.metricVolume Γ h) ∧
      (∫ q, nativeGaussian Γ h q ∂ThinPartAmbientVolume.metricVolume Γ h) =
        -(ThinPartAmbientVolume.metricVolume Γ h Set.univ).toReal := by
  letI := ThinPartUniformizingAction.finite_volume Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
  have he : nativeGaussian Γ h = fun _ => (-1 : ℝ) := funext (nativeGaussian_eq Γ h)
  rw [he]
  refine ⟨integrable_const _,?_⟩
  rw [integral_const]
  simp [measureReal_def]

/-- A genuine cyclic source has nonzero actual Gaussian curvature, with no compactness claim. -/
theorem cyclic_curvature_instance :
    ∃ q : Ambient (periodGroup 1), nativeGaussian (periodGroup 1) (cyclic_localDisjoint 1) q ≠ 0 := by
  refine ⟨ambientProjection (periodGroup 1) UpperHalfPlane.I,?_⟩
  rw [nativeGaussian_eq]
  norm_num

end Native

end Bolza.ThinPartCurvatureIntegral
