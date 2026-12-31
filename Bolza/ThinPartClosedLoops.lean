/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartConjugatedH1

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartClosedLoops
open Topology Set MeasureTheory Bundle
open scoped UpperHalfPlane MatrixGroups ContDiff Manifold ENNReal
open ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts ThinPartMinimizingAxis
open ThinPartFermiPaths ThinPartUniformizingAction ThinPartConjugatedAction
local notation "P" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)
variable (Γ : Subgroup (ℍ ≃ᵢ ℍ))

/-- The actual based loop given by a continuous real parametrization on the unit interval. -/
def loopPath (gamma : ℝ → Ambient Γ) (hc : Continuous gamma) (hcl : gamma 1 = gamma 0) :
    Path (gamma 0) (gamma 0) where
  toFun t := gamma (t : ℝ)
  continuous_toFun := hc.comp continuous_subtypeVal
  source' := rfl
  target' := hcl

/-- On the actual native covering, null homotopy is exactly closing of any genuine lifted loop. -/
theorem null_iff_lift_closed (h : LocalDisjoint Γ) {x : Ambient Γ} (gamma : Path x x)
    (G : C(unitInterval, ℍ)) (hG : ambientProjection Γ ∘ G = gamma) :
    gamma.Homotopic (Path.refl x) ↔ G 1 = G 0 := by
  let cov := projection_covering Γ h
  have h0 : gamma.toContinuousMap 0 = ambientProjection Γ (G 0) := (congrFun hG 0).symm
  have hx : x = ambientProjection Γ (G 0) := gamma.source.symm.trans h0
  constructor
  · intro hn
    have hl : G = cov.liftPath gamma.toContinuousMap (G 0) h0 :=
      (cov.eq_liftPath_iff' h0).mpr ⟨hG,rfl⟩
    have he := cov.liftPath_apply_one_eq_of_homotopicRel hn (G 0) h0 hx
    have hr : (ContinuousMap.const unitInterval (G 0)) =
        cov.liftPath (Path.refl x).toContinuousMap (G 0) hx :=
      (cov.eq_liftPath_iff' hx).mpr ⟨funext (fun _ => hx.symm),rfl⟩
    rw [← hl,← hr] at he
    exact he
  · intro hcl
    let L : Path (G 0) (G 0) := ⟨G,rfl,hcl⟩
    have hh := (SimplyConnectedSpace.paths_homotopic L (Path.refl (G 0))).map
      (⟨ambientProjection Γ,ambientProjection_continuous Γ⟩ : C(ℍ,Ambient Γ))
    have hh' := hh.pathCast hx hx
    have he : ((L.map (ambientProjection_continuous Γ)).cast hx hx) = gamma := by
      ext t
      exact congrFun hG t
    have hr : (((Path.refl (G 0)).map (ambientProjection_continuous Γ)).cast hx hx) = Path.refl x := by
      ext t
      exact hx.symm
    rw [he,hr] at hh'
    exact hh'

/-- The null-homotopy criterion for the literal restriction of a global real path. -/
theorem real_null_iff_lift_closed (h : LocalDisjoint Γ) (gamma : ℝ → Ambient Γ)
    (hc : Continuous gamma) (hcl : gamma 1 = gamma 0)
    (G : C(ℝ,ℍ)) (hG : ambientProjection Γ ∘ G = gamma) :
    (loopPath Γ gamma hc hcl).Homotopic (Path.refl (gamma 0)) ↔ G 1 = G 0 := by
  let L : C(unitInterval,ℍ) := ⟨fun t => G (t : ℝ),G.continuous.comp continuous_subtypeVal⟩
  exact null_iff_lift_closed Γ h (loopPath Γ gamma hc hcl) L
    (funext (fun t => congrFun hG (t : ℝ)))

/-- Every actual noncontractible C1 loop is bounded below by every global native motion bound. -/
theorem noncontractible_length_lower (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (a : ℝ) (hmin : ∀ g : Γ, g ≠ 1 → ∀ z : ℍ, a ≤ dist z ((g : ℍ ≃ᵢ ℍ) z))
    (gamma : ℝ → Ambient Γ)
    (hg : letI := chartedSpace Γ h; ContMDiff IR P 1 gamma)
    (hcl : gamma 1 = gamma 0)
    (hn : ¬(loopPath Γ gamma (by letI := chartedSpace Γ h; exact hg.continuous) hcl).Homotopic (Path.refl (gamma 0))) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    ENNReal.ofReal a ≤ Manifold.pathELength P gamma 0 1 := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  obtain ⟨z,hz⟩ := Quotient.mk_surjective (gamma 0)
  obtain ⟨G,hG,hG0,hproj,hlen⟩ := ambient_exists_length_lift Γ h ha gamma hg z hz
  have hne : G 1 ≠ G 0 := fun he => hn ((real_null_iff_lift_closed Γ h gamma hg.continuous hcl G hproj).mpr he)
  have he : ambientProjection Γ (G 0) = ambientProjection Γ (G 1) := by
    have h0 := congrFun hproj 0
    have h1 := congrFun hproj 1
    change ambientProjection Γ (G 0) = gamma 0 at h0
    change ambientProjection Γ (G 1) = gamma 1 at h1
    exact h0.trans (hcl.symm.trans h1.symm)
  obtain ⟨g,hg1⟩ := (ambientProjection_eq_iff Γ _ _).mp he
  have hg : g ≠ 1 := by
    intro hg
    apply hne
    rw [hg] at hg1
    exact hg1.symm
  calc
    ENNReal.ofReal a ≤ ENNReal.ofReal (dist (G 0) ((g : ℍ ≃ᵢ ℍ) (G 0))) :=
      ENNReal.ofReal_le_ofReal (hmin g hg (G 0))
    _ = edist (G 0) (G 1) := by rw [edist_dist,hg1]
    _ ≤ conformalPathLength G := ThinPartHyperbolicDistance.edist_le_conformalPathLength G hG
    _ = _ := hlen.symm

variable (ell : ℝ) [NeZero ell] (hΓ : periodGroup ell ≤ Γ)

/-- The minimizing core is a genuinely non-null-homotopic loop, rather than just a closed image. -/
theorem projectedAxis_noncontractible (h : LocalDisjoint Γ) (hell : 0 < ell) :
    let hc := projectedAxis_continuous ell Γ hΓ
    let hcl := (projectedAxis_lift_endpoints ell Γ hΓ hell).1
    ¬(loopPath Γ (projectedAxis ell Γ hΓ) hc hcl).Homotopic
      (Path.refl (projectedAxis ell Γ hΓ 0)) := by
  dsimp only
  let G : C(ℝ,ℍ) := ⟨fun t => lift ell (0,t),
    ((homeomorph ell (NeZero.ne ell)).continuous.comp (continuous_const.prodMk continuous_id))⟩
  have hp : ambientProjection Γ ∘ G = projectedAxis ell Γ hΓ := rfl
  intro hn
  have he := (real_null_iff_lift_closed Γ h (projectedAxis ell Γ hΓ)
    (projectedAxis_continuous ell Γ hΓ) (projectedAxis_lift_endpoints ell Γ hΓ hell).1 G hp).mp hn
  exact (projectedAxis_lift_endpoints ell Γ hΓ hell).2 he

/-- Literal lengths of all non-null-homotopic actual C1 real loop parametrizations on [0,1]. -/
def loopLengths (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) : Set ℝ≥0∞ := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  exact {L | ∃ gamma : ℝ → Ambient Γ, ∃ hg : ContMDiff IR P 1 gamma, ∃ hcl : gamma 1 = gamma 0,
    ¬(loopPath Γ gamma hg.continuous hcl).Homotopic (Path.refl (gamma 0)) ∧
      Manifold.pathELength P gamma 0 1 = L}

/-- The length infimum in the explicitly specified actual C1 loop domain. -/
def c1Systole (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) : ℝ≥0∞ := sInf (loopLengths Γ h ha)

include hΓ in
/-- The same actual minimizing core supplies a nonempty length set with its literal period. -/
theorem period_mem_loopLengths (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (hell : 0 < ell) :
    ENNReal.ofReal ell ∈ loopLengths Γ h ha := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  refine ⟨projectedAxis ell Γ hΓ,(projectedAxis_analytic ell Γ hΓ h ha).of_le (by simp),
    (projectedAxis_lift_endpoints ell Γ hΓ hell).1,projectedAxis_noncontractible Γ ell hΓ h hell,?_⟩
  exact projectedAxis_length ell Γ hΓ h ha hell

include hΓ in
/-- The attained native period is exactly the infimum over all actual noncontractible C1 loops. -/
theorem c1Systole_eq_period (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (hell : 0 < ell)
    (hmin : ∀ g : Γ, g ≠ 1 → ∀ z : ℍ, ell ≤ dist z ((g : ℍ ≃ᵢ ℍ) z)) :
    c1Systole Γ h ha = ENNReal.ofReal ell := by
  apply le_antisymm
  · exact sInf_le (period_mem_loopLengths Γ ell hΓ h ha hell)
  · apply le_sInf
    rintro L ⟨gamma,hg,hcl,hn,rfl⟩
    exact noncontractible_length_lower Γ h ha ell hmin gamma hg hcl hn



/-- The integer cyclic model has the actual positive global native motion bound. -/
theorem cyclic_motion_lower (hell : 0 < ell) :
    ∀ g : periodGroup ell, g ≠ 1 → ∀ z : ℍ, ell ≤ dist z ((g : ℍ ≃ᵢ ℍ) z) := by
  intro g hg z
  obtain ⟨n,hn⟩ := (periodGroup_iff ell (g : ℍ ≃ᵢ ℍ)).mp g.property
  have hn0 : n ≠ 0 := by
    intro hz
    apply hg
    apply Subtype.ext
    rw [hn,hz]
    apply IsometryEquiv.ext
    intro u
    simpa only [Int.cast_zero,shiftEquiv_apply,OneMemClass.coe_one,IsometryEquiv.coe_one,id_eq] using
      ThinPartFermiQuotient.shift_zero ell (NeZero.ne ell) u
  have hni : (1 : ℤ) ≤ |n| := by
    have hh := abs_pos.mpr hn0
    omega
  have hnR : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast hni
  rw [hn]
  change ell ≤ dist z (ThinPartFermiQuotient.shift ell n z)
  have hd := UpperHalfPlane.dist_log_im_le z (ThinPartFermiQuotient.shift ell n z)
  rw [ThinPartFermiQuotient.shift_im,Real.log_mul (Real.exp_ne_zero _) z.im_ne_zero,
    Real.log_exp,Real.dist_eq] at hd
  have he : Real.log z.im-(ell*(n : ℝ)+Real.log z.im) = -(ell*(n : ℝ)) := by ring
  rw [he,abs_neg,abs_mul,abs_of_pos hell] at hd
  have hb : ell ≤ ell*|(n : ℝ)| := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hnR hell.le
  exact hb.trans hd

/-- A genuine cyclic model has actual noncontractible C1 length infimum exactly one. -/
theorem genuine_cyclic_systole : c1Systole (periodGroup 1) (cyclic_localDisjoint 1) (cyclic_analytic 1) = 1 := by
  simpa only [ENNReal.ofReal_one] using c1Systole_eq_period (periodGroup 1) 1 le_rfl
    (cyclic_localDisjoint 1) (cyclic_analytic 1) zero_lt_one (cyclic_motion_lower 1 zero_lt_one)


/-- Null homotopy of a based loop is reflected and preserved by an actual homeomorphism. -/
theorem null_map_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {x : X} (gamma : Path x x) :
    (gamma.map e.continuous).Homotopic (Path.refl (e x)) ↔ gamma.Homotopic (Path.refl x) := by
  constructor
  · intro hn
    have hh := (hn.map (⟨e.symm,e.symm.continuous⟩ : C(Y,X))).pathCast
      (e.symm_apply_apply x).symm (e.symm_apply_apply x).symm
    have he : (((gamma.map e.continuous).map e.symm.continuous).cast
        (e.symm_apply_apply x).symm (e.symm_apply_apply x).symm) = gamma := by
      ext t
      exact e.symm_apply_apply (gamma t)
    have hr : (((Path.refl (e x)).map e.symm.continuous).cast
        (e.symm_apply_apply x).symm (e.symm_apply_apply x).symm) = Path.refl x := by
      ext t
      exact e.symm_apply_apply x
    rw [he,hr] at hh
    exact hh
  · intro hn
    exact hn.map (⟨e,e.continuous⟩ : C(X,Y))

/-- Actual analytic metric conjugation identifies all lengths in the specified C1 loop domain. -/
theorem loopLengths_conjugation (p : SL(2,ℝ)) (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) :
    loopLengths (conjugated Γ (nativeSL2 p)) (localDisjoint Γ (nativeSL2 p) h)
      (ThinPartConjugatedGeometry.analyticAction Γ p ha) = loopLengths Γ h ha := by
  let Δ := conjugated Γ (nativeSL2 p)
  let hd := localDisjoint Γ (nativeSL2 p) h
  let had := ThinPartConjugatedGeometry.analyticAction Γ p ha
  let F := quotientHomeomorph Γ (nativeSL2 p)
  letI := chartedSpace Γ h
  letI := chartedSpace Δ hd
  letI := analytic_manifold Γ h ha
  letI := analytic_manifold Δ hd had
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  letI : RiemannianBundle (fun q : Ambient Δ => TangentSpace P q) := ThinPartAmbientMetric.bundle Δ hd had
  apply Set.Subset.antisymm
  · rintro L ⟨gamma,hg,hcl,hn,hlen⟩
    refine ⟨F ∘ gamma,((ThinPartConjugatedGeometry.forward_analytic Γ p h ha).of_le (by simp)).comp hg,
      congrArg F hcl,?_,?_⟩
    · intro hnull
      exact hn ((null_map_iff F (loopPath Δ gamma hg.continuous hcl)).mp hnull)
    · exact (ThinPartConjugatedGeometry.forward_pathELength Γ p h ha gamma hg).trans hlen
  · rintro L ⟨gamma,hg,hcl,hn,hlen⟩
    refine ⟨F.symm ∘ gamma,((ThinPartConjugatedGeometry.backward_analytic Γ p h ha).of_le (by simp)).comp hg,
      congrArg F.symm hcl,?_,?_⟩
    · intro hnull
      exact hn ((null_map_iff F.symm (loopPath Γ gamma hg.continuous hcl)).mp hnull)
    · exact (ThinPartConjugatedGeometry.backward_pathELength Γ p h ha gamma hg).trans hlen

/-- The actual noncontractible C1 length infimum is unchanged by analytic conjugation. -/
theorem c1Systole_conjugation (p : SL(2,ℝ)) (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) :
    c1Systole (conjugated Γ (nativeSL2 p)) (localDisjoint Γ (nativeSL2 p) h)
      (ThinPartConjugatedGeometry.analyticAction Γ p ha) = c1Systole Γ h ha := by
  unfold c1Systole
  rw [loopLengths_conjugation Γ p h ha]

/-- The same minimizing source element attains the actual source quotient's noncontractible C1
length infimum. This does not identify an external physical surface or its area. -/
theorem source_systolic_period (Λ : Subgroup SL(2,ℝ))
    [DiscreteTopology Λ] [IsMulTorsionFree Λ]
    [CompactSpace (Ambient (nativeGroup Λ))] :
    ∃ ell > 0, ∃ g : Λ, g ≠ 1 ∧ ∃ p : SL(2,ℝ),
      (∀ k : Λ, ∀ n : ℕ, 2 ≤ n → k^n ≠ g) ∧
      (nativeSL2 p)⁻¹*nativeSL2 (g : SL(2,ℝ))*nativeSL2 p = nativeSL2 (periodMatrix ell) ∧
      c1Systole (nativeGroup Λ) (nativeGroup_localDisjoint Λ) (nativeGroup_analytic Λ) = ENNReal.ofReal ell ∧
      ENNReal.ofReal ell ∈ loopLengths (nativeGroup Λ) (nativeGroup_localDisjoint Λ) (nativeGroup_analytic Λ) := by
  obtain ⟨ell,hell,g,hg,p,hroot,hp,hΓ,hmin,hd,hvol⟩ := ThinPartAttainedDisplacement.attained_primitive_period Λ
  letI : NeZero ell := ⟨ne_of_gt hell⟩
  let Γ := nativeGroup Λ
  let Δ := conjugated Γ (nativeSL2 p)
  let h := nativeGroup_localDisjoint Λ
  let ha := nativeGroup_analytic Λ
  have hΓ' : periodGroup ell ≤ Δ := by
    change periodGroup ell ≤ conjugated (nativeGroup Λ) (nativeSL2 p)
    rw [← nativeGroup_normalized Λ p]
    exact hΓ
  have hm : ∀ k : Δ, k ≠ 1 → ∀ z : ℍ, ell ≤ dist z ((k : ℍ ≃ᵢ ℍ) z) := by
    change ∀ k : conjugated (nativeGroup Λ) (nativeSL2 p), k ≠ 1 → ∀ z : ℍ, ell ≤ dist z ((k : ℍ ≃ᵢ ℍ) z)
    rw [← nativeGroup_normalized Λ p]
    exact normalized_minimum Λ p ell hmin
  have he := c1Systole_eq_period Δ ell hΓ' (localDisjoint Γ (nativeSL2 p) h)
    (ThinPartConjugatedGeometry.analyticAction Γ p ha) hell hm
  have hmem := period_mem_loopLengths Δ ell hΓ' (localDisjoint Γ (nativeSL2 p) h)
    (ThinPartConjugatedGeometry.analyticAction Γ p ha) hell
  rw [loopLengths_conjugation Γ p h ha] at hmem
  exact ⟨ell,hell,g,hg,p,hroot,hp,(c1Systole_conjugation Γ p h ha).symm.trans he,hmem⟩

end Bolza.ThinPartClosedLoops
