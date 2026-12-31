/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartCompactThin

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartLoopDomains
open Topology Set MeasureTheory Bundle
open scoped UpperHalfPlane MatrixGroups ContDiff Manifold ENNReal
open ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts ThinPartClosedLoops
local notation "P" => 𝓘(ℝ,Plane)
local notation "IR" => 𝓘(ℝ,ℝ)

/-- A literal smooth monotone clock, constant on neighborhoods of both interval endpoints. -/
def flatTime (t : ℝ) : ℝ := Real.smoothTransition (2*t-1/2)

theorem flatTime_mem (t : ℝ) : flatTime t ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

theorem flatTime_smooth : ContDiff ℝ ∞ flatTime := by
  unfold flatTime
  fun_prop

theorem flatTime_monotone : Monotone flatTime := by
  apply Real.smoothTransition.monotone.comp
  intro t u htu
  change 2*t-1/2 ≤ 2*u-1/2
  linarith

theorem flatTime_zero : flatTime 0 = 0 := by
  apply Real.smoothTransition.zero_iff_nonpos.mpr
  norm_num

theorem flatTime_one : flatTime 1 = 1 := by
  apply Real.smoothTransition.eq_one_iff_one_le.mpr
  norm_num

theorem flatTime_germs : flatTime =ᶠ[nhds 0] (fun _ => 0) ∧ flatTime =ᶠ[nhds 1] (fun _ => 1) := by
  constructor
  · filter_upwards [Iio_mem_nhds (by norm_num : (0:ℝ) < 1/4)] with t ht
    change t < 1/4 at ht
    apply Real.smoothTransition.zero_iff_nonpos.mpr
    change 2*t-1/2 ≤ 0
    linarith
  · filter_upwards [Ioi_mem_nhds (by norm_num : (3/4:ℝ) < 1)] with t ht
    change 3/4 < t at ht
    apply Real.smoothTransition.eq_one_iff_one_le.mpr
    change 1 ≤ 2*t-1/2
    linarith

def flatParameter (t : unitInterval) : unitInterval := ⟨flatTime t,flatTime_mem t⟩

theorem flatParameter_continuous : Continuous flatParameter :=
  (flatTime_smooth.continuous.comp continuous_subtypeVal).subtype_mk _

theorem flatParameter_zero : flatParameter 0 = 0 := Subtype.ext flatTime_zero

theorem flatParameter_one : flatParameter 1 = 1 := Subtype.ext flatTime_one

/-- Endpoint casts preserve exactly the based null-homotopy condition. -/
theorem null_cast_iff {X : Type*} [TopologicalSpace X] {x y : X} (he : x = y) (p : Path y y) :
    (p.cast he he).Homotopic (Path.refl x) ↔ p.Homotopic (Path.refl y) := by
  subst x
  rfl

/-- The checked genuine reparametrization homotopy preserves the whole based loop class. -/
theorem null_flat_reparam_iff {X : Type*} [TopologicalSpace X] {x : X} (p : Path x x) :
    (p.reparam flatParameter flatParameter_continuous flatParameter_zero flatParameter_one).Homotopic (Path.refl x) ↔
      p.Homotopic (Path.refl x) := by
  have hh : p.Homotopic (p.reparam flatParameter flatParameter_continuous flatParameter_zero flatParameter_one) :=
    ⟨Path.Homotopy.reparam p flatParameter flatParameter_continuous flatParameter_zero flatParameter_one⟩
  exact ⟨fun hn => hh.trans hn,fun hn => hh.symm.trans hn⟩

variable (Γ : Subgroup (ℍ ≃ᵢ ℍ))

/-- The actual based Path of a curve only continuous on the closed interval. -/
def intervalLoopPath (gamma : ℝ → Ambient Γ) (hc : ContinuousOn gamma (Icc 0 1))
    (hcl : gamma 1 = gamma 0) : Path (gamma 0) (gamma 0) where
  toFun t := gamma (t : ℝ)
  continuous_toFun := hc.comp_continuous continuous_subtypeVal (fun t => t.property)
  source' := rfl
  target' := hcl

theorem flatten_continuous (gamma : ℝ → Ambient Γ) (hc : ContinuousOn gamma (Icc 0 1)) :
    Continuous (gamma ∘ flatTime) := hc.comp_continuous flatTime_smooth.continuous flatTime_mem

theorem flatten_closed (gamma : ℝ → Ambient Γ) (hcl : gamma 1 = gamma 0) :
    (gamma ∘ flatTime) 1 = (gamma ∘ flatTime) 0 := by
  simpa only [Function.comp_apply,flatTime_zero,flatTime_one] using hcl

/-- Interval C1 data become genuine global C1 data by the literal flat clock. -/
theorem flatten_C1 (h : LocalDisjoint Γ) (gamma : ℝ → Ambient Γ)
    (hg : letI := chartedSpace Γ h; ContMDiffOn IR P 1 gamma (Icc 0 1)) :
    letI := chartedSpace Γ h
    ContMDiff IR P 1 (gamma ∘ flatTime) := by
  letI := chartedSpace Γ h
  rw [← contMDiffOn_univ]
  apply hg.comp
  · rw [contMDiffOn_univ,contMDiff_iff_contDiff]
    exact flatTime_smooth.of_le (by simp)
  · intro t ht
    exact flatTime_mem t

/-- The actual installed length is exactly unchanged, including the cutoff-flat endpoint regions. -/
theorem flatten_length (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (gamma : ℝ → Ambient Γ)
    (hg : letI := chartedSpace Γ h; ContMDiffOn IR P 1 gamma (Icc 0 1)) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    Manifold.pathELength P (gamma ∘ flatTime) 0 1 = Manifold.pathELength P gamma 0 1 := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  have hm := Manifold.pathELength_comp_of_monotoneOn (I := P) (γ := gamma) (f := flatTime)
    zero_le_one (flatTime_monotone.monotoneOn _) (flatTime_smooth.differentiable (by simp)).differentiableOn
  rw [flatTime_zero,flatTime_one] at hm
  exact hm (hg.mdifferentiableOn one_ne_zero)

/-- Flat-clock replacement preserves and reflects actual null homotopy. -/
theorem flatten_null_iff (gamma : ℝ → Ambient Γ) (hc : ContinuousOn gamma (Icc 0 1)) (hcl : gamma 1 = gamma 0) :
    (loopPath Γ (gamma ∘ flatTime) (flatten_continuous Γ gamma hc) (flatten_closed Γ gamma hcl)).Homotopic
      (Path.refl ((gamma ∘ flatTime) 0)) ↔
    (intervalLoopPath Γ gamma hc hcl).Homotopic (Path.refl (gamma 0)) := by
  let q := loopPath Γ (gamma ∘ flatTime) (flatten_continuous Γ gamma hc) (flatten_closed Γ gamma hcl)
  let p := intervalLoopPath Γ gamma hc hcl
  have hb : gamma 0 = (gamma ∘ flatTime) 0 := by rw [Function.comp_apply,flatTime_zero]
  have he : q.cast hb hb = p.reparam flatParameter flatParameter_continuous flatParameter_zero flatParameter_one := by
    ext t
    rfl
  change q.Homotopic (Path.refl ((gamma ∘ flatTime) 0)) ↔ p.Homotopic (Path.refl (gamma 0))
  rw [← null_cast_iff hb q,he]
  exact null_flat_reparam_iff p

/-- Literal installed lengths of all actual interval-C1 noncontractible loops. -/
def intervalLoopLengths (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) : Set ℝ≥0∞ := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  exact {L | ∃ gamma : ℝ → Ambient Γ, ∃ hg : ContMDiffOn IR P 1 gamma (Icc 0 1), ∃ hcl : gamma 1 = gamma 0,
    ¬(intervalLoopPath Γ gamma hg.continuousOn hcl).Homotopic (Path.refl (gamma 0)) ∧
      Manifold.pathELength P gamma 0 1 = L}

/-- Exact equality of the whole length sets, using a homotopic replacement rather than extension. -/
theorem interval_lengths_eq (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) :
    intervalLoopLengths Γ h ha = loopLengths Γ h ha := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  apply Set.Subset.antisymm
  · rintro L ⟨gamma,hg,hcl,hn,hlen⟩
    refine ⟨gamma ∘ flatTime,flatten_C1 Γ h gamma hg,flatten_closed Γ gamma hcl,?_,?_⟩
    · exact fun hh => hn ((flatten_null_iff Γ gamma hg.continuousOn hcl).mp hh)
    · exact (flatten_length Γ h ha gamma hg).trans hlen
  · rintro L ⟨gamma,hg,hcl,hn,hlen⟩
    exact ⟨gamma,hg.contMDiffOn,hcl,hn,hlen⟩

def intervalSystole (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) : ℝ≥0∞ := sInf (intervalLoopLengths Γ h ha)

theorem intervalSystole_eq_c1 (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) : intervalSystole Γ h ha = c1Systole Γ h ha := by
  unfold intervalSystole c1Systole
  rw [interval_lengths_eq Γ h ha]

/-- Literal lengths of all C1 based Path loops on the actual interval manifold with boundary. -/
def pathLoopLengths (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) : Set ℝ≥0∞ := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  exact {L | ∃ x : Ambient Γ, ∃ gamma : Path x x, ∃ hg : ContMDiff (𝓡∂ 1) P 1 gamma,
    ¬gamma.Homotopic (Path.refl x) ∧
      (∫⁻ t : unitInterval, ‖mfderiv (𝓡∂ 1) P gamma t 1‖ₑ) = L}

/-- Canonical interval tangent vectors and the checked projIcc length theorem identify the Path domain. -/
theorem path_lengths_eq_interval (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) :
    pathLoopLengths Γ h ha = intervalLoopLengths Γ h ha := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  apply Set.Subset.antisymm
  · rintro L ⟨x,gamma,hg,hn,hlen⟩
    let g : ℝ → Ambient Γ := gamma ∘ projIcc 0 1 zero_le_one
    have hc : ContMDiffOn IR P 1 g (Icc 0 1) := (contMDiffOn_comp_projIcc_iff).mpr hg
    have hcl : g 1 = g 0 := by simp [g]
    let p := intervalLoopPath Γ g hc.continuousOn hcl
    have hb : x = g 0 := by simp [g]
    have he : p.cast hb hb = gamma := by
      ext t
      change gamma (projIcc 0 1 zero_le_one (t : ℝ)) = gamma t
      exact congrArg (fun u : unitInterval => gamma u) (projIcc_of_mem zero_le_one t.property)
    have hiff := null_cast_iff hb p
    rw [he] at hiff
    refine ⟨g,hc,hcl,fun hh => hn (hiff.mpr hh),?_⟩
    exact (Manifold.lintegral_norm_mfderiv_Icc_eq_pathELength_projIcc (I := P) (γ := gamma)).symm.trans hlen
  · rintro L ⟨gamma,hg,hcl,hn,hlen⟩
    let p := intervalLoopPath Γ gamma hg.continuousOn hcl
    have hc : ContMDiff (𝓡∂ 1) P 1 p := by
      rw [← contMDiffOn_comp_projIcc_iff]
      apply hg.congr
      intro t ht
      change gamma (↑(projIcc 0 1 zero_le_one t) : ℝ) = gamma t
      exact congrArg gamma (congrArg Subtype.val (projIcc_of_mem zero_le_one ht))
    refine ⟨gamma 0,p,hc,hn,?_⟩
    calc
      _ = Manifold.pathELength P (p ∘ projIcc 0 1 zero_le_one) 0 1 :=
        Manifold.lintegral_norm_mfderiv_Icc_eq_pathELength_projIcc
      _ = Manifold.pathELength P gamma 0 1 := by
        apply Manifold.pathELength_congr
        intro t ht
        change gamma (↑(projIcc 0 1 zero_le_one t) : ℝ) = gamma t
        exact congrArg gamma (congrArg Subtype.val (projIcc_of_mem zero_le_one ht))
      _ = L := hlen

def pathSystole (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) : ℝ≥0∞ := sInf (pathLoopLengths Γ h ha)

theorem pathSystole_eq_c1 (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) : pathSystole Γ h ha = c1Systole Γ h ha := by
  unfold pathSystole
  rw [path_lengths_eq_interval Γ h ha]
  exact intervalSystole_eq_c1 Γ h ha

/-- The actual cyclic C1 Path-loop domain has positive infimum exactly one. -/
theorem genuine_cyclic_path : pathSystole (periodGroup 1) (cyclic_localDisjoint 1) (cyclic_analytic 1) = 1 := by
  rw [pathSystole_eq_c1,genuine_cyclic_systole]


/-- The period is attained in the genuine C1 Path-loop length set. -/
theorem period_mem_pathLengths (ell : ℝ) [NeZero ell] (hΓ : periodGroup ell ≤ Γ)
    (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (hell : 0 < ell) :
    ENNReal.ofReal ell ∈ pathLoopLengths Γ h ha := by
  rw [path_lengths_eq_interval Γ h ha,interval_lengths_eq Γ h ha]
  exact period_mem_loopLengths Γ ell hΓ h ha hell

/-- Every actual C1 Path-loop obeys the global motion minimum, including its interval endpoints. -/
theorem path_loop_lower (ell : ℝ) [NeZero ell] (hΓ : periodGroup ell ≤ Γ)
    (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (hell : 0 < ell)
    (hmin : ∀ g : Γ, g ≠ 1 → ∀ z : ℍ, ell ≤ dist z ((g : ℍ ≃ᵢ ℍ) z))
    {x : Ambient Γ} (gamma : Path x x)
    (hg : letI := chartedSpace Γ h; ContMDiff (𝓡∂ 1) P 1 gamma)
    (hn : ¬gamma.Homotopic (Path.refl x)) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    ENNReal.ofReal ell ≤ ∫⁻ t : unitInterval, ‖mfderiv (𝓡∂ 1) P gamma t 1‖ₑ := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  have he := (pathSystole_eq_c1 Γ h ha).trans (c1Systole_eq_period Γ ell hΓ h ha hell hmin)
  rw [← he]
  exact sInf_le (show (∫⁻ t : unitInterval, ‖mfderiv (𝓡∂ 1) P gamma t 1‖ₑ) ∈ pathLoopLengths Γ h ha from
    ⟨x,gamma,hg,hn,rfl⟩)

/-- The actual compact-source thin endpoint accepts the full manifold-boundary C1 Path domain. -/
theorem source_path_thin_endpoint (Λ : Subgroup SL(2,ℝ))
    [DiscreteTopology Λ] [IsMulTorsionFree Λ]
    [CompactSpace (Ambient (ThinPartUniformizingAction.nativeGroup Λ))]
    (A : ThinPartAmbientL2.Cover (ThinPartUniformizingAction.nativeGroup Λ)
      (ThinPartUniformizingAction.nativeGroup_localDisjoint Λ))
    (hsys : pathSystole (ThinPartUniformizingAction.nativeGroup Λ)
      (ThinPartUniformizingAction.nativeGroup_localDisjoint Λ) (ThinPartUniformizingAction.nativeGroup_analytic Λ) ≤ ENNReal.ofReal (31/20))
    (harea : (ThinPartAmbientVolume.metricVolume (ThinPartUniformizingAction.nativeGroup Λ)
      (ThinPartUniformizingAction.nativeGroup_localDisjoint Λ)).real univ = 4*Real.pi)
    (lambda : ℝ) (hlambda : 0 ≤ lambda) :
    letI := chartedSpace (ThinPartUniformizingAction.nativeGroup Λ) (ThinPartUniformizingAction.nativeGroup_localDisjoint Λ)
    letI := analytic_manifold (ThinPartUniformizingAction.nativeGroup Λ) (ThinPartUniformizingAction.nativeGroup_localDisjoint Λ)
      (ThinPartUniformizingAction.nativeGroup_analytic Λ)
    letI : RiemannianBundle (fun q : Ambient (ThinPartUniformizingAction.nativeGroup Λ) => TangentSpace P q) :=
      ThinPartAmbientMetric.bundle _ (ThinPartUniformizingAction.nativeGroup_localDisjoint Λ) (ThinPartUniformizingAction.nativeGroup_analytic Λ)
    (∀ u : ThinPartAmbientScalarH1.ScalarH1 A (ThinPartUniformizingAction.nativeGroup_analytic Λ),
      (∫ q, ThinPartAmbientScalarH1.value A (ThinPartUniformizingAction.nativeGroup_analytic Λ) u q
        ∂ThinPartAmbientVolume.metricVolume _ (ThinPartUniformizingAction.nativeGroup_localDisjoint Λ)) = 0 →
      lambda*‖ThinPartAmbientScalarH1.value A (ThinPartUniformizingAction.nativeGroup_analytic Λ) u‖^2 ≤
        ∫ q, @norm (TangentSpace P q) _ (ThinPartAmbientScalarH1.gradient A (ThinPartUniformizingAction.nativeGroup_analytic Λ) u q)^2
          ∂ThinPartAmbientVolume.metricVolume _ (ThinPartUniformizingAction.nativeGroup_localDisjoint Λ)) →
      lambda < 3823719/1000000 := by
  rw [pathSystole_eq_c1] at hsys
  exact ThinPartCompactThin.source_thin_endpoint Λ A hsys harea lambda hlambda

end Bolza.ThinPartLoopDomains
