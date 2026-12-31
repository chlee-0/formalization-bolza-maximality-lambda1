/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartWholeUniformizingBranch

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartChamberTopology
open Set Topology Filter MeasureTheory Bundle
open scoped ContDiff Manifold UpperHalfPlane ENNReal
open ThinPartCoordinateChambers ThinPartStereographicWalls
open ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts
local notation "CC" => 𝓘(ℂ,ℂ)
local notation "P" => 𝓘(ℝ,Plane)
local notation "CR" => 𝓘(ℝ,ℂ)

/-- A literal label among the existing48 motions, ordering coordinates Z,X,Y. -/
def northLabel : Label := ((Equiv.swap (0 : Fin 3) 2).trans (Equiv.swap 0 1),fun _ => false)

theorem north_motion (x : V) : motion northLabel x=![x 2,x 0,x 1] := by
  funext i
  fin_cases i <;> simp [motion_apply,northLabel,sign,Equiv.trans_apply,Equiv.swap_apply_def]

/-- The actual stereographic north chamber, with strict inequalities. -/
def domain : Set ℂ := {z | 0<z.im ∧ z.im<z.re ∧ Complex.normSq z+2*z.re<1}

/-- The matching closed region is distinguished from its open integration chart. -/
def closedRegion : Set ℂ := {z | 0≤z.im ∧ z.im≤z.re ∧ Complex.normSq z+2*z.re≤1}

theorem domain_tile (z : ℂ) : z∈domain ↔ stereo z∈tile northLabel := by
  change _ ↔ motion northLabel (stereo z)∈chamber
  rw [chamber_iff,north_motion]
  have hd := denominator_pos z
  change (0<z.im ∧ z.im<z.re ∧ Complex.normSq z+2*z.re<1) ↔
    (0<2*z.im/(1+Complex.normSq z) ∧
      2*z.im/(1+Complex.normSq z)<2*z.re/(1+Complex.normSq z) ∧
      2*z.re/(1+Complex.normSq z)<(1-Complex.normSq z)/(1+Complex.normSq z))
  simp only [div_pos_iff_of_pos_right hd,div_lt_div_iff_of_pos_right hd]
  constructor <;> rintro ⟨h1,h2,h3⟩ <;> constructor
  · linarith
  · constructor <;> linarith
  · linarith
  · constructor <;> linarith

theorem domain_open : IsOpen domain := by
  exact (isOpen_lt continuous_const Complex.continuous_im).inter
    ((isOpen_lt Complex.continuous_im Complex.continuous_re).inter
      (isOpen_lt (Complex.continuous_normSq.add (continuous_const.mul Complex.continuous_re)) continuous_const))

theorem closedRegion_closed : IsClosed closedRegion := by
  exact (isClosed_le continuous_const Complex.continuous_im).inter
    ((isClosed_le Complex.continuous_im Complex.continuous_re).inter
      (isClosed_le (Complex.continuous_normSq.add (continuous_const.mul Complex.continuous_re)) continuous_const))

theorem domain_subset_closed : domain⊆closedRegion := by
  intro z hz
  exact ⟨hz.1.le,hz.2.1.le,hz.2.2.le⟩

/-- The curved chamber side is a genuine Euclidean disk boundary. -/
theorem disk_iff (z : ℂ) : Complex.normSq z+2*z.re<1 ↔ z∈Metric.ball (-1 : ℂ) (Real.sqrt 2) := by
  have hh : dist z (-1)^2=Complex.normSq z+2*z.re+1 := by
    rw [Complex.dist_eq,Complex.sq_norm]
    simp [Complex.normSq_apply]
    ring
  have hs : Real.sqrt 2^2=2 := Real.sq_sqrt (by norm_num)
  have hp : 0<Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  change _ ↔ dist z (-1)<Real.sqrt 2
  have hn := dist_nonneg (x:=z) (y:=(-1 : ℂ))
  constructor <;> intro h <;> nlinarith

theorem domain_disk : domain={z : ℂ | 0<z.im} ∩
    ({z | 0<z.re-z.im} ∩ Metric.ball (-1 : ℂ) (Real.sqrt 2)) := by
  ext z
  simp only [domain,Set.mem_setOf_eq,Set.mem_inter_iff,←disk_iff]
  constructor <;> rintro ⟨h1,h2,h3⟩ <;> exact ⟨h1,by linarith,h3⟩

theorem domain_convex : Convex ℝ domain := by
  rw [domain_disk]
  exact ((convex_Ioi (0 : ℝ)).linear_preimage Complex.imCLM.toLinearMap).inter
    (((convex_Ioi (0 : ℝ)).linear_preimage (Complex.reCLM-Complex.imCLM).toLinearMap).inter (convex_ball _ _))

theorem interior_model : (⟨1/4,1/8⟩ : ℂ)∈domain := by
  norm_num [domain,Complex.normSq_apply]

theorem domain_contractible : ContractibleSpace domain :=
  domain_convex.contractibleSpace ⟨_,interior_model⟩

theorem domain_simplyConnected : SimplyConnectedSpace domain := by
  letI := domain_contractible
  infer_instance

/-- Only actual lines/circles separate the open chamber from its closed region. -/
theorem closed_open_ae : closedRegion =ᵐ[volume] domain := by
  have h1 : ∀ᵐ z : ℂ ∂volume,z.im≠0 := by
    apply ae_iff.mpr
    simpa using line_null 0 1 0 (by simp)
  have h2 : ∀ᵐ z : ℂ ∂volume,z.im≠z.re := by
    apply ae_iff.mpr
    have hn : (volume : Measure ℂ) {z | z.im=z.re}=0 := by
      apply measure_mono_null _ (line_null (-1) 1 0 (by simp))
      intro z hz
      change (-1)*z.re+1*z.im+0=0
      change z.im=z.re at hz
      linarith
    simpa only [not_not] using hn
  have h3 : ∀ᵐ z : ℂ ∂volume,Complex.normSq z+2*z.re≠1 := by
    apply ae_iff.mpr
    have hn : (volume : Measure ℂ) {z | Complex.normSq z+2*z.re=1}=0 := by
      apply measure_mono_null _ (circular_null 1 2 0 (-1) (by norm_num))
      intro z hz
      change 1*Complex.normSq z+2*z.re+0*z.im+(-1)=0
      change Complex.normSq z+2*z.re=1 at hz
      linarith
    simpa only [not_not] using hn
  filter_upwards [h1,h2,h3] with z hz1 hz2 hz3
  change (z∈closedRegion) ↔ z∈domain
  constructor
  · intro hz
    exact ⟨lt_of_le_of_ne hz.1 hz1.symm,lt_of_le_of_ne hz.2.1 hz2,lt_of_le_of_ne hz.2.2 hz3⟩
  · exact fun hz => domain_subset_closed hz

theorem weighted_closed_open_ae (q : ℂ → ℝ≥0∞) : closedRegion =ᵐ[volume.withDensity q] domain :=
  (withDensity_absolutelyContinuous volume q).ae_le closed_open_ae

theorem closed_open_integral (f : ℂ → ℝ) :
    (∫ z in closedRegion,f z)=(∫ z in domain,f z) := setIntegral_congr_set closed_open_ae

theorem weighted_closed_open_integral (q : ℂ → ℝ≥0∞) (f : ℂ → ℝ) :
    (∫ z in closedRegion,f z ∂volume.withDensity q)=(∫ z in domain,f z ∂volume.withDensity q) :=
  setIntegral_congr_set (weighted_closed_open_ae q)

/-- Actual chart-target identification discharges whole-branch simple connectedness. -/
theorem chart_target_simplyConnected {M : Type*} [TopologicalSpace M]
    (c : OpenPartialHomeomorph M ℂ) (ht : c.target=domain) : SimplyConnectedSpace c.target := by
  rw [ht]
  exact domain_simplyConnected

/-- A genuine chart with this literal target has a prescribed whole holomorphic
branch. No topology or analytic-continuation correctness premise remains. -/
theorem exists_chamber_branch {M : Type*} [PseudoEMetricSpace M] [ChartedSpace ℂ M] [IsManifold CC ω M]
    (pr : ℍ → M) (cov : IsCoveringMap pr) (cs : IsLocalDiffeomorph CC CC ω pr)
    (c : OpenPartialHomeomorph M ℂ) (hc : c∈IsManifold.maximalAtlas CC ω M) (ht : c.target=domain)
    (w0 : c.target) (z : ℍ) (hab : pr z=c.symm w0) :
    ∃ H : ℂ → ℍ,H w0=z ∧ Set.InjOn H c.target ∧
      ∀ w∈c.target,pr (H w)=c.symm w ∧ ContMDiffAt CC CC ω H w := by
  letI := chart_target_simplyConnected c ht
  refine ⟨ThinPartWholeUniformizingBranch.branch pr cov c w0 z hab,
    ThinPartWholeUniformizingBranch.branch_base pr cov c w0 z hab,
    ThinPartWholeUniformizingBranch.branch_injective pr cov c w0 z hab,?_⟩
  intro w hw
  exact ⟨ThinPartWholeUniformizingBranch.branch_projection pr cov c w0 z hab w hw,
    ThinPartWholeUniformizingBranch.branch_holomorphic pr cov c w0 z hab cs hc w hw⟩

section ActualSource
variable {M : Type*} [PseudoEMetricSpace M] [ChartedSpace Plane M] [IsManifold P ω M]
    [ChartedSpace ℂ M] [IsManifold CC ω M]
    [MeasurableSpace M] [BorelSpace M] [RiemannianBundle (fun y : M => TangentSpace P y)] [CompactSpace M]
variable (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (pr : ℍ → M) (e : Ambient Γ ≃ₜ M)
    (ep : ∀ z,e (ambientProjection Γ z)=pr z) (cov : IsCoveringMap pr) (sm : IsLocalDiffeomorph CR P ω pr) (cs : IsLocalDiffeomorph CC CC ω pr)
    (hg : ∀ (z : ℍ) (u v : TangentSpace CR z),
      inner ℝ (mfderiv CR P pr z u) (mfderiv CR P pr z v)=
        upperMetric z (ThinPartFermiCovering.realTangent z u) (ThinPartFermiCovering.realTangent z v))
local notation "μ" => ThinPartSourceVolume.metricVolume Γ h e
include h ep sm hg cs

theorem source_laplacian :
    letI := ThinPartSourceMetricRegularity.source_analytic_bundle pr sm hg
      (ThinPartCurvatureIntegral.source_surjective Γ pr e ep)
    letI : IsContMDiffRiemannianBundle P 1 Plane (fun y : M => TangentSpace P y) :=
      IsContMDiffRiemannianBundle.of_le (show (1 : ℕ∞ω) ≤ ω by simp)
    ∀ (c : OpenPartialHomeomorph M ℂ) (hc : c∈IsManifold.maximalAtlas CC ω M)
      (hr : ThinPartRealModel.chart c∈IsManifold.maximalAtlas P ω M)
      (ht : c.target=domain),
      letI := chart_target_simplyConnected c ht
      ∀ (w0 : c.target) (z : ℍ) (hab : pr z=c.symm w0)
      (g : M → ℝ),ContMDiff P 𝓘(ℝ,ℝ) ∞ g → ∀ p∈(ThinPartRealModel.chart c).target,
        ThinPartSourceSmooth.laplacian Γ h e g ((ThinPartRealModel.chart c).symm p)=
          ThinPartConformalLaplacian.flatLaplacian (g ∘ (ThinPartRealModel.chart c).symm) p/
            ThinPartUniformizingCoefficient.coefficient (ThinPartWholeUniformizingBranch.branch pr cov c w0 z hab) p := by
  letI := ThinPartSourceMetricRegularity.source_analytic_bundle pr sm hg
    (ThinPartCurvatureIntegral.source_surjective Γ pr e ep)
  letI : IsContMDiffRiemannianBundle P 1 Plane (fun y : M => TangentSpace P y) :=
    IsContMDiffRiemannianBundle.of_le (show (1 : ℕ∞ω) ≤ ω by simp)
  intro c hc hr ht
  letI := chart_target_simplyConnected c ht
  intro w0 z hab g hs p hp
  exact ThinPartWholeUniformizingBranch.source_laplacian Γ h pr e ep cov sm cs hg c hc hr w0 z hab g hs p hp


theorem source_budget_integrals :
    letI := ThinPartSourceMetricRegularity.source_analytic_bundle pr sm hg
      (ThinPartCurvatureIntegral.source_surjective Γ pr e ep)
    letI : IsContMDiffRiemannianBundle P 1 Plane (fun y : M => TangentSpace P y) :=
      IsContMDiffRiemannianBundle.of_le (show (1 : ℕ∞ω) ≤ ω by simp)
    ∀ {ι : Type*} [Fintype ι] (c : OpenPartialHomeomorph M ℂ)
      (hc : c∈IsManifold.maximalAtlas CC ω M)
      (hr : ThinPartRealModel.chart c∈IsManifold.maximalAtlas P ω M)
      (ht : c.target=domain),
      letI := chart_target_simplyConnected c ht
      ∀ (w0 : c.target) (z : ℍ) (hab : pr z=c.symm w0),
      ∀ (g : ι → M → ℝ),(∀ i,ContMDiff P 𝓘(ℝ,ℝ) ∞ (g i)) → ∀ sigma : ℝ,
        let d:=ThinPartRealModel.chart c
        let H:=ThinPartWholeUniformizingBranch.branch pr cov c w0 z hab
        (∫ y in d.source,ThinPartChamberBudgets.massDensity g y ∂μ)=
          ∑ i,∫ p in d.target,ThinPartUniformizingCoefficient.coefficient H p*(g i (d.symm p))^2 ∧
        (∫ y in d.source,ThinPartChamberBudgets.energyDensity Γ h e g y ∂μ)=
          ∑ i,∫ p in d.target,(fderiv ℝ (g i ∘ d.symm) p (1,0))^2+(fderiv ℝ (g i ∘ d.symm) p (0,1))^2 ∧
        (∫ y in d.source,ThinPartChamberBudgets.residualDensity Γ h e g sigma y ∂μ)=
          ∑ i,∫ p in d.target,ThinPartUniformizingCoefficient.coefficient H p*
            (ThinPartConformalLaplacian.flatLaplacian (g i ∘ d.symm) p/
              ThinPartUniformizingCoefficient.coefficient H p-sigma*g i (d.symm p))^2 := by
  letI := ThinPartSourceMetricRegularity.source_analytic_bundle pr sm hg
    (ThinPartCurvatureIntegral.source_surjective Γ pr e ep)
  letI : IsContMDiffRiemannianBundle P 1 Plane (fun y : M => TangentSpace P y) :=
    IsContMDiffRiemannianBundle.of_le (show (1 : ℕ∞ω) ≤ ω by simp)
  intro ι _ c hc hr ht
  letI := chart_target_simplyConnected c ht
  intro w0 z hab g hs sigma
  exact ThinPartWholeUniformizingBranch.source_budget_integrals Γ h pr e ep cov sm cs hg c hc hr w0 z hab g hs sigma

end ActualSource

end Bolza.ThinPartChamberTopology
