/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartAttainedDisplacement

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartMinimizingAxis
open Topology Set MeasureTheory Bundle
open scoped UpperHalfPlane MatrixGroups ContDiff Manifold ENNReal
open ThinPartFermi ThinPartFermiQuotient ThinPartFermiCovering ThinPartFermiPaths ThinPartFermiTangent
open ThinPartEmbeddedCollar ThinPartAmbientCharts ThinPartUniformizingAction
open ThinPartHyperbolicNormalForm ThinPartConjugatedAction ThinPartAttainedDisplacement
local notation "P" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)

variable (ell : ℝ) [NeZero ell] (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (hΓ : periodGroup ell ≤ Γ)

/-- The actual projected core axis, before any collar-separation input. -/
def projectedAxis (t : ℝ) : Ambient Γ := ambientMap ell Γ hΓ (axis ell t)

theorem projectedAxis_native (t : ℝ) :
    projectedAxis ell Γ hΓ t = ambientProjection Γ (lift ell (0,t)) := rfl

theorem projectedAxis_period (t : ℝ) :
    projectedAxis ell Γ hΓ (t+1) = projectedAxis ell Γ hΓ t := by
  unfold projectedAxis
  rw [axis_period]

theorem projectedAxis_continuous : Continuous (projectedAxis ell Γ hΓ) :=
  (ambientMap_continuous ell Γ hΓ).comp (axis_analytic ell).continuous

/-- The full actual circle map, using the already constructed cylinder homeomorphism. -/
def coreCircle (q : UnitAddCircle) : Ambient Γ :=
  ambientMap ell Γ hΓ ((cylinderHomeomorph ell (NeZero.ne ell)).symm (0,q))

theorem coreCircle_coe (t : ℝ) : coreCircle ell Γ hΓ (t : UnitAddCircle) = projectedAxis ell Γ hΓ t := by
  have hh : cylinderHomeomorph ell (NeZero.ne ell) (axis ell t) = (0,(t : UnitAddCircle)) := by
    change cylinderHomeomorph ell (NeZero.ne ell) (quotientMap ell (lift ell (0,t))) = _
    rw [cylinderHomeomorph_mk,project_lift ell (NeZero.ne ell)]
    rfl
  unfold coreCircle projectedAxis
  rw [← hh,Homeomorph.symm_apply_apply]

theorem coreCircle_continuous : Continuous (coreCircle ell Γ hΓ) :=
  (ambientMap_continuous ell Γ hΓ).comp
    ((cylinderHomeomorph ell (NeZero.ne ell)).symm.continuous.comp
      (continuous_const.prodMk continuous_id))

/-- A minimum-displacement bound prevents identifications within one half-open core period. -/
theorem projectedAxis_injOn (hell : 0 < ell)
    (hmin : ∀ g : Γ, g ≠ 1 → ∀ z : ℍ, ell ≤ dist z ((g : ℍ ≃ᵢ ℍ) z)) :
    InjOn (projectedAxis ell Γ hΓ) (Ico 0 1) := by
  intro s hs t ht he
  rw [projectedAxis_native,projectedAxis_native] at he
  obtain ⟨g,hg⟩ := (ambientProjection_eq_iff Γ _ _).mp he
  by_cases hg1 : g = 1
  · have hl : lift ell (0,s) = lift ell (0,t) := by
      simpa only [hg1,OneMemClass.coe_one,IsometryEquiv.coe_one,id_eq] using hg
    have hh := congrArg (inverse ell) hl
    rw [inverse_left ell (NeZero.ne ell),inverse_left ell (NeZero.ne ell)] at hh
    exact congrArg Prod.snd hh
  · have hb := hmin g hg1 (lift ell (0,s))
    rw [hg,axis_distance,abs_mul,abs_of_pos hell] at hb
    have hst : |s-t| < 1 := abs_lt.mpr ⟨by linarith [hs.1,ht.2],by linarith [hs.2,ht.1]⟩
    nlinarith

/-- On less than half a period, every nonidentity deck representative is strictly farther
than the actual native axis segment. The half-period endpoint is intentionally excluded. -/
theorem short_axis_deck_strict (hell : 0 < ell)
    (hmin : ∀ g : Γ, g ≠ 1 → ∀ z : ℍ, ell ≤ dist z ((g : ℍ ≃ᵢ ℍ) z))
    (s t : ℝ) (hst : |s-t| < 1/2) (g : Γ) (hg : g ≠ 1) :
    dist (lift ell (0,s)) (lift ell (0,t)) <
      dist (lift ell (0,s)) ((g : ℍ ≃ᵢ ℍ) (lift ell (0,t))) := by
  have hb := hmin g hg (lift ell (0,t))
  have htri := dist_triangle (lift ell (0,t)) (lift ell (0,s))
    ((g : ℍ ≃ᵢ ℍ) (lift ell (0,t)))
  rw [dist_comm (lift ell (0,t)) (lift ell (0,s))] at htri
  have hd := axis_distance ell s t
  rw [abs_mul,abs_of_pos hell] at hd
  have hsmall : dist (lift ell (0,s)) (lift ell (0,t)) < ell/2 := by
    rw [hd]
    nlinarith
  linarith

/-- The same actual native short segment minimizes over every deck representative. -/
theorem short_axis_deck_minimum (hell : 0 < ell)
    (hmin : ∀ g : Γ, g ≠ 1 → ∀ z : ℍ, ell ≤ dist z ((g : ℍ ≃ᵢ ℍ) z))
    (s t : ℝ) (hst : |s-t| < 1/2) (g : Γ) :
    dist (lift ell (0,s)) (lift ell (0,t)) ≤
      dist (lift ell (0,s)) ((g : ℍ ≃ᵢ ℍ) (lift ell (0,t))) := by
  by_cases hg : g = 1
  · simp only [hg,OneMemClass.coe_one,IsometryEquiv.coe_one,id_eq,le_refl]
  · exact (short_axis_deck_strict ell Γ hell hmin s t hst g hg).le

/-- The actual circle map is injective, not merely an endpoint-identified interval map. -/
theorem coreCircle_injective (hell : 0 < ell)
    (hmin : ∀ g : Γ, g ≠ 1 → ∀ z : ℍ, ell ≤ dist z ((g : ℍ ≃ᵢ ℍ) z)) :
    Function.Injective (coreCircle ell Γ hΓ) := by
  intro x y hxy
  let E := AddCircle.equivIco (1 : ℝ) 0
  have hx : ((E x : ℝ) : UnitAddCircle) = x := AddCircle.coe_equivIco
  have hy : ((E y : ℝ) : UnitAddCircle) = y := AddCircle.coe_equivIco
  have hs : (E x : ℝ) ∈ Ico 0 1 := by simpa using (E x).property
  have ht : (E y : ℝ) ∈ Ico 0 1 := by simpa using (E y).property
  have he : (E x : ℝ) = (E y : ℝ) := projectedAxis_injOn ell Γ hΓ hell hmin hs ht (by
    rw [← coreCircle_coe,← coreCircle_coe,hx,hy]
    exact hxy)
  exact hx.symm.trans ((congrArg (fun t : ℝ => (t : UnitAddCircle)) he).trans hy)

/-- Compactness of the actual circle and derived ambient Hausdorffness give a closed embedding. -/
theorem coreCircle_closedEmbedding (h : LocalDisjoint Γ) (hell : 0 < ell)
    (hmin : ∀ g : Γ, g ≠ 1 → ∀ z : ℍ, ell ≤ dist z ((g : ℍ ≃ᵢ ℍ) z)) :
    IsClosedEmbedding (coreCircle ell Γ hΓ) := by
  letI := ThinPartAmbientLocalTests.ambient_t2 Γ h
  exact (coreCircle_continuous ell Γ hΓ).isClosedEmbedding (coreCircle_injective ell Γ hΓ hell hmin)

/-- The periodic real parametrization is genuinely analytic in the actual ambient atlas. -/
theorem projectedAxis_analytic (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) :
    letI := chartedSpace Γ h
    ContMDiff IR P ω (projectedAxis ell Γ hΓ) := by
  letI := chartedSpace Γ h
  exact (ambientMap_analytic Γ h ha ell hΓ).comp (axis_analytic ell)

/-- Actual tangent metric of the core velocity, calculated in genuine Fermi coordinates. -/
theorem axis_velocity_metric (t : ℝ) :
    ThinPartFermiTangent.fiberMetric ell (axis ell t)
      (mfderiv IR P (axis ell) t 1) (mfderiv IR P (axis ell) t 1) = ell^2 := by
  have hc : mfderiv IR P (fun s : ℝ => ((0 : ℝ),s)) t 1 = (0,1) := by
    rw [mfderiv_eq_fderiv]
    exact congrArg (fun L => L 1)
      (((hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) t).prodMk (hasFDerivAt_id (𝕜 := ℝ) t)).fderiv)
  have hv : mfderiv IR P (axis ell) t 1 = mfderiv P P (parameter ell) (0,t) (0,1) := by
    change mfderiv IR P (parameter ell ∘ (fun s : ℝ => ((0 : ℝ),s))) t 1 = _
    rw [mfderiv_comp_apply_of_eq t ((parameter_analytic ell).mdifferentiable (by simp) (0,t))
      (((show ContDiff ℝ ω (fun s : ℝ => ((0 : ℝ),s)) from
        contDiff_const.prodMk contDiff_id).contMDiff).mdifferentiable (by simp) t) rfl,hc]
  rw [hv]
  change ThinPartFermiTangent.fiberMetric ell (parameter ell (0,t)) _ _ = _
  rw [ThinPartFermiTangent.parameter_metric]
  simp [ThinPartCollarCylinder.metric]

/-- The installed ambient tangent norm has the actual period as constant speed. -/
theorem projectedAxis_speed (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (hell : 0 < ell) (t : ℝ) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    ‖mfderiv IR P (projectedAxis ell Γ hΓ) t 1‖ = ell := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  have hv : mfderiv IR P (projectedAxis ell Γ hΓ) t 1 =
      mfderiv P P (ambientMap ell Γ hΓ) (axis ell t) (mfderiv IR P (axis ell) t 1) :=
    mfderiv_comp_apply_of_eq t ((ambientMap_analytic Γ h ha ell hΓ).mdifferentiable (by simp) _)
      ((axis_analytic ell).mdifferentiable (by simp) t) rfl 1
  have hm := (ThinPartAmbientMetric.installed_cylinder_inner Γ h ha ell hΓ (axis ell t)
    (mfderiv IR P (axis ell) t 1) (mfderiv IR P (axis ell) t 1)).trans (axis_velocity_metric ell t)
  rw [real_inner_self_eq_norm_sq,← hv] at hm
  nlinarith [norm_nonneg (mfderiv IR P (projectedAxis ell Γ hΓ) t 1)]

/-- The actual analytic closed curve is regular; no endpoint regularity of the trial is involved. -/
theorem projectedAxis_velocity_ne_zero (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (hell : 0 < ell) (t : ℝ) :
    letI := chartedSpace Γ h
    mfderiv IR P (projectedAxis ell Γ hΓ) t 1 ≠ 0 := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  intro hz
  have hh := projectedAxis_speed ell Γ hΓ h ha hell t
  rw [hz,norm_zero] at hh
  linarith

/-- The full-period length is taken in the actual installed ambient Riemannian bundle. -/
theorem projectedAxis_length (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (hell : 0 < ell) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    Manifold.pathELength P (projectedAxis ell Γ hΓ) 0 1 = ENNReal.ofReal ell := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc]
  simp_rw [← ofReal_norm,projectedAxis_speed ell Γ hΓ h ha hell]
  simp

/-- The actual core closes downstairs but its native lift has distinct endpoints. -/
theorem projectedAxis_lift_endpoints (hell : 0 < ell) :
    projectedAxis ell Γ hΓ 1 = projectedAxis ell Γ hΓ 0 ∧ lift ell (0,1) ≠ lift ell (0,0) := by
  refine ⟨by simpa using projectedAxis_period ell Γ hΓ 0,?_⟩
  exact (genuine_axis_lift ell).2

/-- Every actual real ambient path has a unique continuous native lift with a chosen initial point. -/
theorem ambient_existsUnique_lift (h : LocalDisjoint Γ) (gamma : C(ℝ, Ambient Γ))
    (t₀ : ℝ) (z : ℍ) (hz : ambientProjection Γ z = gamma t₀) :
    ∃! G : C(ℝ, ℍ), G t₀ = z ∧ ambientProjection Γ ∘ G = gamma :=
  (projection_covering Γ h).existsUnique_continuousMap_lifts gamma t₀ z hz

/-- Continuous lifts locally agree with the actual analytic inverse projection branches. -/
theorem ambient_lift_local (h : LocalDisjoint Γ) (G : C(ℝ, ℍ)) (t : ℝ) :
    G =ᶠ[nhds t] branch Γ h (G t) ∘ ambientProjection Γ ∘ G := by
  have ht : G t ∈ (branch Γ h (G t)).target :=
    (projection_localHomeomorph Γ h).self_mem_localInverseAt_target
  have hn := G.continuous.continuousAt.preimage_mem_nhds
    ((branch Γ h (G t)).open_target.mem_nhds ht)
  filter_upwards [hn] with u hu
  have hh := (branch Γ h (G t)).right_inv hu
  rw [branch_symm] at hh
  exact hh.symm

/-- Actual branch analyticity derives regularity of every continuous ambient lift. -/
theorem ambient_lift_contMDiff (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (n : ℕ∞ω) (gamma : ℝ → Ambient Γ)
    (hg : letI := chartedSpace Γ h; ContMDiff IR P n gamma)
    (G : C(ℝ, ℍ)) (hG : ambientProjection Γ ∘ G = gamma) :
    ContMDiff IR 𝓘(ℝ,ℂ) n G := by
  letI := chartedSpace Γ h
  intro t
  have ht : gamma t ∈ (branch Γ h (G t)).source := by
    simpa only [← hG,Function.comp_apply] using branch_source Γ h (G t)
  have hl := ((branch_analytic Γ h ha (G t) (gamma t) ht).of_le le_top).comp t (hg t)
  apply hl.congr_of_eventuallyEq
  have he := ambient_lift_local Γ h G t
  rw [hG] at he
  exact he

/-- Smooth ambient paths have genuine global smooth native lifts. -/
theorem ambient_exists_smooth_lift (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (gamma : ℝ → Ambient Γ)
    (hg : letI := chartedSpace Γ h; ContMDiff IR P 1 gamma)
    (t₀ : ℝ) (z : ℍ) (hz : ambientProjection Γ z = gamma t₀) :
    ∃ G : C(ℝ, ℍ), ContMDiff IR 𝓘(ℝ,ℂ) 1 G ∧ G t₀ = z ∧ ambientProjection Γ ∘ G = gamma := by
  letI := chartedSpace Γ h
  obtain ⟨G,⟨h₀,hG⟩,_⟩ := ambient_existsUnique_lift Γ h ⟨gamma,hg.continuous⟩ t₀ z hz
  exact ⟨G,ambient_lift_contMDiff Γ h ha 1 gamma hg G hG,h₀,hG⟩

/-- The actual installed ambient projection norm equals the literal hyperbolic tangent norm. -/
theorem ambient_projection_norm (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (z : ℍ) (v : TangentSpace 𝓘(ℝ,ℂ) z) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    ‖mfderiv 𝓘(ℝ,ℂ) P (ambientProjection Γ) z v‖ =
      Real.sqrt (upperMetric z (realTangent z v) (realTangent z v)) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  have hh := ThinPartAmbientMetric.installed_projection_inner Γ h ha z v v
  rw [real_inner_self_eq_norm_sq] at hh
  rw [← hh,Real.sqrt_sq (norm_nonneg _)]

/-- Actual native-path speed is transported into the installed ambient metric. -/
theorem ambient_projection_speed (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (G : ℝ → ℍ) (hG : ContMDiff IR 𝓘(ℝ,ℂ) 1 G) (t : ℝ) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    ‖mfderiv IR P (ambientProjection Γ ∘ G) t 1‖ = hyperbolicSpeed G t := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  rw [mfderiv_comp_apply_of_eq t ((projection_analytic Γ h ha).mdifferentiable (by simp) (G t))
    (hG.mdifferentiable (by simp) t) rfl]
  exact ambient_projection_norm Γ h ha (G t) _

/-- The full ambient length of every smooth native projection is its actual conformal length. -/
theorem ambient_projection_length (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (G : ℝ → ℍ) (hG : ContMDiff IR 𝓘(ℝ,ℂ) 1 G) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    Manifold.pathELength P (ambientProjection Γ ∘ G) 0 1 = conformalPathLength G := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc]
  apply lintegral_congr
  intro t
  rw [← ofReal_norm,ambient_projection_speed Γ h ha G hG]

/-- Every smooth ambient competitor has a smooth lift with exactly the same actual length. -/
theorem ambient_exists_length_lift (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (gamma : ℝ → Ambient Γ)
    (hg : letI := chartedSpace Γ h; ContMDiff IR P 1 gamma)
    (z : ℍ) (hz : ambientProjection Γ z = gamma 0) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    ∃ G : C(ℝ, ℍ), ContMDiff IR 𝓘(ℝ,ℂ) 1 G ∧ G 0 = z ∧ ambientProjection Γ ∘ G = gamma ∧
      Manifold.pathELength P gamma 0 1 = conformalPathLength G := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  obtain ⟨G,hG,h₀,hp⟩ := ambient_exists_smooth_lift Γ h ha gamma hg 0 z hz
  exact ⟨G,hG,h₀,hp,hp ▸ ambient_projection_length Γ h ha G hG⟩

/-- Native short-axis separation controls every actual smooth ambient competitor. -/
theorem short_axis_path_lower_bound (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (hell : 0 < ell)
    (hmin : ∀ g : Γ, g ≠ 1 → ∀ z : ℍ, ell ≤ dist z ((g : ℍ ≃ᵢ ℍ) z))
    (s t : ℝ) (hst : |s-t| < 1/2) (gamma : ℝ → Ambient Γ)
    (hg : letI := chartedSpace Γ h; ContMDiff IR P 1 gamma)
    (h₀ : gamma 0 = projectedAxis ell Γ hΓ s) (h₁ : gamma 1 = projectedAxis ell Γ hΓ t) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    ENNReal.ofReal (dist (lift ell (0,s)) (lift ell (0,t))) ≤ Manifold.pathELength P gamma 0 1 := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  obtain ⟨G,hG,hG₀,hp,hlen⟩ := ambient_exists_length_lift Γ h ha gamma hg (lift ell (0,s)) h₀.symm
  have he : ambientProjection Γ (lift ell (0,t)) = ambientProjection Γ (G 1) := by
    rw [← projectedAxis_native ell Γ hΓ t,← h₁,← hp]
    rfl
  obtain ⟨g,hg₁⟩ := (ambientProjection_eq_iff Γ _ _).mp he
  calc
    ENNReal.ofReal (dist (lift ell (0,s)) (lift ell (0,t))) ≤
        ENNReal.ofReal (dist (lift ell (0,s)) ((g : ℍ ≃ᵢ ℍ) (lift ell (0,t)))) :=
      ENNReal.ofReal_le_ofReal (short_axis_deck_minimum ell Γ hell hmin s t hst g)
    _ = edist (G 0) (G 1) := by rw [edist_dist,hG₀,hg₁]
    _ ≤ conformalPathLength G := ThinPartHyperbolicDistance.edist_le_conformalPathLength G hG
    _ = Manifold.pathELength P gamma 0 1 := hlen.symm

/-- An actual globally analytic parametrization of any directed core subarc. -/
def axisSegment (s t u : ℝ) : Ambient Γ := projectedAxis ell Γ hΓ (s+(t-s)*u)

theorem axisSegment_analytic (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (s t : ℝ) :
    letI := chartedSpace Γ h
    ContMDiff IR P ω (axisSegment ell Γ hΓ s t) := by
  letI := chartedSpace Γ h
  exact (projectedAxis_analytic ell Γ hΓ h ha).comp
    (contDiff_const.add (contDiff_const.mul contDiff_id)).contMDiff

theorem axisSegment_endpoints (s t : ℝ) :
    axisSegment ell Γ hΓ s t 0 = projectedAxis ell Γ hΓ s ∧
    axisSegment ell Γ hΓ s t 1 = projectedAxis ell Γ hΓ t := by
  constructor
  · simp [axisSegment]
  · change projectedAxis ell Γ hΓ (s+(t-s)*1) = projectedAxis ell Γ hΓ t
    congr 1
    ring

theorem axisSegment_speed (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (hell : 0 < ell)
    (s t u : ℝ) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    ‖mfderiv IR P (axisSegment ell Γ hΓ s t) u 1‖ = ell*|t-s| := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  have hc : ContDiff ℝ ω (fun v : ℝ => s+(t-s)*v) := contDiff_const.add (contDiff_const.mul contDiff_id)
  have hd : mfderiv IR IR (fun v : ℝ => s+(t-s)*v) u 1 = t-s := by
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ (fun v : ℝ => s+(t-s)*v) u 1 = t-s
    have hf := ((hasFDerivAt_const (𝕜 := ℝ) s u).add
      ((hasFDerivAt_id (𝕜 := ℝ) u).const_mul (t-s))).fderiv
    simpa using congrArg (fun L => L 1) hf
  have hv : mfderiv IR P (axisSegment ell Γ hΓ s t) u 1 =
      mfderiv IR P (projectedAxis ell Γ hΓ) (s+(t-s)*u) (t-s) := by
    rw [show axisSegment ell Γ hΓ s t = projectedAxis ell Γ hΓ ∘ (fun v : ℝ => s+(t-s)*v) from rfl]
    rw [mfderiv_comp_apply_of_eq u ((projectedAxis_analytic ell Γ hΓ h ha).mdifferentiable (by simp) _)
      (hc.contMDiff.mdifferentiable (by simp) u) rfl,hd]
  have hlin : mfderiv IR P (projectedAxis ell Γ hΓ) (s+(t-s)*u) (t-s) =
      (t-s) • mfderiv IR P (projectedAxis ell Γ hΓ) (s+(t-s)*u) 1 := by
    simpa only [smul_eq_mul,mul_one] using
      (mfderiv IR P (projectedAxis ell Γ hΓ) (s+(t-s)*u)).map_smul (t-s) (1 : ℝ)
  rw [hv,hlin,norm_smul,Real.norm_eq_abs,projectedAxis_speed ell Γ hΓ h ha hell,mul_comm]

/-- Actual ambient subarc length equals its native axis endpoint distance, in either direction. -/
theorem axisSegment_length (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (hell : 0 < ell) (s t : ℝ) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    Manifold.pathELength P (axisSegment ell Γ hΓ s t) 0 1 =
      ENNReal.ofReal (dist (lift ell (0,s)) (lift ell (0,t))) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  calc
    _ = ENNReal.ofReal (ell*|t-s|) := by
      rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc]
      simp_rw [← ofReal_norm,axisSegment_speed ell Γ hΓ h ha hell]
      simp
    _ = _ := by rw [axis_distance,abs_mul,abs_of_pos hell,abs_sub_comm t s]

/-- Concrete local length minimality against every actual global C1 ambient path. -/
theorem axisSegment_minimizes (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (hell : 0 < ell)
    (hmin : ∀ g : Γ, g ≠ 1 → ∀ z : ℍ, ell ≤ dist z ((g : ℍ ≃ᵢ ℍ) z))
    (s t : ℝ) (hst : |s-t| < 1/2) (gamma : ℝ → Ambient Γ)
    (hg : letI := chartedSpace Γ h; ContMDiff IR P 1 gamma)
    (h₀ : gamma 0 = projectedAxis ell Γ hΓ s) (h₁ : gamma 1 = projectedAxis ell Γ hΓ t) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    Manifold.pathELength P (axisSegment ell Γ hΓ s t) 0 1 ≤ Manifold.pathELength P gamma 0 1 := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  rw [axisSegment_length ell Γ hΓ h ha hell]
  exact short_axis_path_lower_bound ell Γ hΓ h ha hell hmin s t hst gamma hg h₀ h₁

/-- The actual ambient Riemannian intrinsic distance is exactly native axis distance locally. -/
theorem short_axis_riemannianEDist (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (hell : 0 < ell)
    (hmin : ∀ g : Γ, g ≠ 1 → ∀ z : ℍ, ell ≤ dist z ((g : ℍ ≃ᵢ ℍ) z))
    (s t : ℝ) (hst : |s-t| < 1/2) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    Manifold.riemannianEDist P (projectedAxis ell Γ hΓ s) (projectedAxis ell Γ hΓ t) =
      ENNReal.ofReal (dist (lift ell (0,s)) (lift ell (0,t))) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  apply le_antisymm
  · have hb := Manifold.riemannianEDist_le_pathELength (I := P) (γ := axisSegment ell Γ hΓ s t)
      ((axisSegment_analytic ell Γ hΓ h ha s t).of_le (by simp)).contMDiffOn
      (axisSegment_endpoints ell Γ hΓ s t).1 (axisSegment_endpoints ell Γ hΓ s t).2 zero_le_one
    exact hb.trans_eq (axisSegment_length ell Γ hΓ h ha hell s t)
  · apply le_of_forall_gt
    intro r hr
    obtain ⟨gamma,h₀,h₁,hg,hlen,_,_⟩ := Manifold.exists_lt_locally_constant_of_riemannianEDist_lt hr zero_lt_one
    exact (short_axis_path_lower_bound ell Γ hΓ h ha hell hmin s t hst gamma hg h₀ h₁).trans_lt hlen

/-- Conjugation preserves the actual all-source displacement minimum. -/
theorem normalized_minimum (Λ : Subgroup SL(2,ℝ)) (p : SL(2,ℝ)) (a : ℝ)
    (hmin : ∀ k : Λ, k ≠ 1 → ∀ z : ℍ, a ≤ dist z (nativeSL2 (k : SL(2,ℝ)) z)) :
    ∀ g : nativeGroup (normalizedGroup Λ p), g ≠ 1 → ∀ z : ℍ,
      a ≤ dist z ((g : ℍ ≃ᵢ ℍ) z) := by
  intro g hg z
  have hgc : (g : ℍ ≃ᵢ ℍ) ∈ conjugated (nativeGroup Λ) (nativeSL2 p) := by
    rw [← nativeGroup_normalized]
    exact g.property
  obtain ⟨k,hk⟩ := element_lift (nativeGroup Λ) (nativeSL2 p) ⟨g,hgc⟩
  obtain ⟨b,hb,hbk⟩ := k.property
  have hne : (⟨b,hb⟩ : Λ) ≠ 1 := by
    intro he
    have hb1 : b = 1 := congrArg Subtype.val he
    apply hg
    apply Subtype.ext
    change (g : ℍ ≃ᵢ ℍ) = 1
    apply IsometryEquiv.ext
    intro u
    change (g : ℍ ≃ᵢ ℍ) u = u
    apply (nativeSL2 p).injective
    have hh := hk u
    rw [← hbk,hb1,map_one] at hh
    simpa only [IsometryEquiv.coe_one,id_eq] using hh
  have hm := hmin ⟨b,hb⟩ hne (nativeSL2 p z)
  rw [hbk,← hk z,(nativeSL2 p).dist_eq] at hm
  exact hm

/-- Every specified compact source action now has an actual embedded core circle of the attained
positive period, with the period subgroup and positive-root exclusion derived from that action. -/
theorem source_embedded_axis (Λ : Subgroup SL(2,ℝ))
    [DiscreteTopology Λ] [IsMulTorsionFree Λ]
    [CompactSpace (Ambient (nativeGroup Λ))] :
    ∃ ell, ∃ hell : 0 < ell, letI : NeZero ell := ⟨ne_of_gt hell⟩;
      ∃ g : Λ, g ≠ 1 ∧ ∃ p : SL(2,ℝ),
        (∀ k : Λ, ∀ n : ℕ, 2 ≤ n → k^n ≠ g) ∧
        (nativeSL2 p)⁻¹*nativeSL2 (g : SL(2,ℝ))*nativeSL2 p = nativeSL2 (periodMatrix ell) ∧
        ∃ hΓ : periodGroup ell ≤ nativeGroup (normalizedGroup Λ p),
          IsClosedEmbedding (coreCircle ell (nativeGroup (normalizedGroup Λ p)) hΓ) ∧
          (∀ k : nativeGroup (normalizedGroup Λ p), k ≠ 1 → ∀ z : ℍ,
            ell ≤ dist z ((k : ℍ ≃ᵢ ℍ) z)) := by
  obtain ⟨ell,hell,g,hg,p,hroot,hp,hΓ,hmin,hd,hvol⟩ := attained_primitive_period Λ
  refine ⟨ell,hell,?_⟩
  letI : NeZero ell := ⟨ne_of_gt hell⟩
  have hm := normalized_minimum Λ p ell hmin
  exact ⟨g,hg,p,hroot,hp,hΓ,coreCircle_closedEmbedding ell _ hΓ
    (normalized_localDisjoint Λ p) hell hm,hm⟩

/-- The genuine cyclic model has an embedded actual core circle, without compact quotient data. -/
theorem genuine_cyclic_core : IsClosedEmbedding (coreCircle 1 (periodGroup 1) le_rfl) := by
  letI := cyclicHausdorff 1
  apply (coreCircle_continuous 1 (periodGroup 1) le_rfl).isClosedEmbedding
  intro x y he
  have hxy := cyclicMap_injective 1 he
  have hh := congrArg (cylinderHomeomorph 1 one_ne_zero) hxy
  change (cylinderHomeomorph 1 one_ne_zero)
    ((cylinderHomeomorph 1 one_ne_zero).symm (0,x)) =
      (cylinderHomeomorph 1 one_ne_zero) ((cylinderHomeomorph 1 one_ne_zero).symm (0,y)) at hh
  simpa only [Homeomorph.apply_symm_apply,Prod.mk.injEq,true_and] using hh

/-- The actual cyclic model's installed core length is one. -/
theorem genuine_cyclic_length :
    let Γ := periodGroup 1
    let h := cyclic_localDisjoint 1
    let ha := cyclic_analytic 1
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    Manifold.pathELength P (projectedAxis 1 Γ le_rfl) 0 1 = 1 := by
  exact (projectedAxis_length 1 _ le_rfl (cyclic_localDisjoint 1) (cyclic_analytic 1) zero_lt_one).trans
    (by norm_num)

end Bolza.ThinPartMinimizingAxis
