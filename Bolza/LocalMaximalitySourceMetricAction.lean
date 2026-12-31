/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.LocalMaximalitySourceDensityRegularity
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
namespace Bolza.LocalMaximalitySourceMetricAction
open Topology Filter Bundle
open scoped Manifold ContDiff UpperHalfPlane
open ThinPartFermi
local notation "P" => 𝓘(ℝ,Plane)
variable {M : Type*} [PseudoEMetricSpace M] [ChartedSpace Plane M] [IsManifold P ω M]

/-- Continuity descends along the actual differential of a surjective local diffeomorphism. -/
theorem tangent_descent {N : Type*} [TopologicalSpace N]
    (f : Plane → M) (sm : IsLocalDiffeomorph P P ω f) (sf : Function.Surjective f)
    (H : TangentBundle P M → N)
    (hH : Continuous (H ∘ tangentMap P P f)) : Continuous H := by
  rw [continuous_iff_continuousAt]
  intro u
  obtain ⟨p,hp⟩ := sf u.proj
  let g := (sm p).localInverse
  have hg : ContMDiffAt P P ω g u.proj := hp ▸ (sm p).contMDiffAt_localInverse
  have htg : ContinuousAt (tangentMap P P g) u := hg.continuousAt_tangentMap (by simp)
  have he : f ∘ g =ᶠ[𝓝 u.proj] id := hp ▸ (sm p).localInverse_eventuallyEq_right
  have hc : ContinuousAt ((H ∘ tangentMap P P f) ∘ tangentMap P P g) u :=
    hH.continuousAt.comp htg
  apply hc.congr_of_eventuallyEq
  have he' := he.eventuallyEq_nhds
  have hproj : Tendsto (fun v : TangentBundle P M => v.proj) (𝓝 u) (𝓝 u.proj) :=
    (FiberBundle.continuous_proj Plane (TangentSpace P : M → Type _)).continuousAt
  have hgs : u.proj ∈ g.source := hp ▸ (sm p).localInverse_mem_source
  filter_upwards [hproj.eventually he', hproj.eventually (g.open_source.mem_nhds hgs)] with v hv hgv
  symm
  apply congrArg H
  rw [← tangentMap_comp_at v (sm.mdifferentiable (by simp) _)
    ((g.isLocalDiffeomorphAt P P ω hgv).mdifferentiableAt (by simp))]
  apply TotalSpace.ext hv.self_of_nhds
  have hd := hv.mfderiv_eq (I := P) (I' := P)
  simp only [mfderiv_id] at hd
  simp [tangentMap,hd,tangentSpaceCast]

omit [IsManifold P ω M] in
/-- The target Fermi pairing solves both ordered components of the transformed vector. -/
theorem fermi_action (g0 gh : RiemannianBundle (fun q : M => TangentSpace P q))
    (f : Plane → M) (sm : IsLocalDiffeomorph P P ω f)
    (hF : ∀ p u v,gh.g.inner (f p) (mfderiv P P f p u) (mfderiv P P f p v) =
      ThinPartFermiCurvature.metric p u v)
    (J : M → Plane →ₗ[ℝ] Plane)
    (hJ : ∀ q v w,gh.g.inner q (J q v) w = g0.g.inner q v w) (p v : Plane) :
    J (f p) (mfderiv P P f p v) = mfderiv P P f p
      (g0.g.inner (f p) (mfderiv P P f p v) (mfderiv P P f p (1,0)),
       g0.g.inner (f p) (mfderiv P P f p v) (mfderiv P P f p (0,1)) / (Real.cosh p.1)^2) := by
  let L := sm.mfderivToContinuousLinearEquiv (by simp : (ω : WithTop ℕ∞) ≠ 0) p
  obtain ⟨u,hu⟩ := L.surjective (J (f p) (mfderiv P P f p v))
  change L.toContinuousLinearMap u = J (f p) (mfderiv P P f p v) at hu
  have hL : L.toContinuousLinearMap = mfderiv P P f p :=
    sm.mfderivToContinuousLinearEquiv_coe (by simp) p
  rw [hL] at hu
  have h0 := hF p u (1,0)
  have h1 := hF p u (0,1)
  rw [hu,hJ] at h0 h1
  simp only [ThinPartFermiCurvature.metric,ThinPartCollarCylinder.metric,
    one_mul,mul_one,mul_zero,add_zero,zero_add] at h0 h1
  have hh : (Real.cosh p.1)^2 ≠ 0 := pow_ne_zero _ (Real.cosh_pos _).ne'
  have h2 : u.2 = g0.g.inner (f p) (mfderiv P P f p v)
      (mfderiv P P f p (0,1)) / (Real.cosh p.1)^2 :=
    (eq_div_iff hh).2 (by linarith)
  rw [← hu]
  congr 1
  exact Prod.ext h0.symm h2


/-- On the model tangent bundle the literal coordinate pair has the product topology. -/
theorem model_total_continuous {X : Type*} [TopologicalSpace X]
    (b v : X → Plane) (hb : Continuous b) (hv : Continuous v) :
    Continuous (fun x => (⟨b x,v x⟩ : TangentBundle P Plane)) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [FiberBundle.continuousAt_totalSpace]
  simpa only [trivializationAt_model_space_apply] using
    And.intro hb.continuousAt hv.continuousAt

variable (g0 gh : RiemannianBundle (fun q : M => TangentSpace P q))
  (pr0 : ℍ → M) (sm0 : IsLocalDiffeomorph 𝓘(ℝ,ℂ) P ω pr0)
  (hg0 : letI := g0; ∀ (z : ℍ) (u v : TangentSpace 𝓘(ℝ,ℂ) z),
    inner ℝ (mfderiv 𝓘(ℝ,ℂ) P pr0 z u) (mfderiv 𝓘(ℝ,ℂ) P pr0 z v) =
      upperMetric z (ThinPartFermiCovering.realTangent z u)
        (ThinPartFermiCovering.realTangent z v))
  (prh : ℍ → M) (smh : IsLocalDiffeomorph 𝓘(ℝ,ℂ) P ω prh)
  (hgh : letI := gh; ∀ (z : ℍ) (u v : TangentSpace 𝓘(ℝ,ℂ) z),
    inner ℝ (mfderiv 𝓘(ℝ,ℂ) P prh z u) (mfderiv 𝓘(ℝ,ℂ) P prh z v) =
      upperMetric z (ThinPartFermiCovering.realTangent z u)
        (ThinPartFermiCovering.realTangent z v))

include sm0 hg0 smh hgh in
/-- Actual cover geometry and the metric pairing derive continuous action on the TOTAL bundle. -/
theorem source_action_continuous (sp0 : Function.Surjective pr0) (sph : Function.Surjective prh)
    (J : M → Plane →ₗ[ℝ] Plane)
    (hJ : ∀ q v w,gh.g.inner q (J q v) w = g0.g.inner q v w) :
    Continuous (fun u : TangentBundle P M =>
      (⟨u.proj,J u.proj u.2⟩ : TangentBundle P M)) := by
  let f := prh ∘ lift 1
  have sm : IsLocalDiffeomorph P P ω f := ThinPartSourceMetricRegularity.cover_local prh smh
  have sf : Function.Surjective f := sph.comp (ThinPartFermi.homeomorph 1 one_ne_zero).surjective
  have hF : ∀ p u v,gh.g.inner (f p) (mfderiv P P f p u) (mfderiv P P f p v) =
      ThinPartFermiCurvature.metric p u v := by
    let := gh
    exact ThinPartSourceMetricRegularity.cover_pairing prh smh hgh
  let := g0
  let := ThinPartSourceMetricRegularity.source_analytic_bundle pr0 sm0 hg0 sp0
  obtain ⟨G,hG,hGe⟩ := IsContMDiffRiemannianBundle.exists_contMDiff (IB := P)
    (n := ω) (F := Plane) (E := fun q : M => TangentSpace P q)
  let : IsContinuousRiemannianBundle Plane (fun q : M => TangentSpace P q) :=
    ⟨G,hG.continuous,hGe⟩
  have ht : Continuous (tangentMap P P f) := sm.contMDiff.continuous_tangentMap (by simp)
  have hp : Continuous (fun u : TangentBundle P Plane => u.proj) :=
    FiberBundle.continuous_proj Plane (TangentSpace P : Plane → Type _)
  have hs (v : Plane) : Continuous (fun u : TangentBundle P Plane =>
      (⟨u.proj,v⟩ : TangentBundle P Plane)) :=
    model_total_continuous _ _ hp continuous_const
  have he (v : Plane) : Continuous (fun u : TangentBundle P Plane =>
      g0.g.inner (f u.proj) (mfderiv P P f u.proj u.2) (mfderiv P P f u.proj v)) := by
    exact ht.inner_bundle (ht.comp (hs v))
  have hd : Continuous (fun u : TangentBundle P Plane => (Real.cosh u.proj.1)^2) :=
    (Real.continuous_cosh.comp (continuous_fst.comp hp)).pow 2
  have hn (u : TangentBundle P Plane) : (Real.cosh u.proj.1)^2 ≠ 0 :=
    pow_ne_zero _ (Real.cosh_pos _).ne'
  let K := fun u : TangentBundle P Plane =>
    (⟨u.proj,
      (g0.g.inner (f u.proj) (mfderiv P P f u.proj u.2) (mfderiv P P f u.proj (1,0)),
       g0.g.inner (f u.proj) (mfderiv P P f u.proj u.2) (mfderiv P P f u.proj (0,1)) /
         (Real.cosh u.proj.1)^2)⟩ : TangentBundle P Plane)
  have hK : Continuous K :=
    model_total_continuous _ _ hp ((he (1,0)).prodMk ((he (0,1)).div hd hn))
  apply tangent_descent f sm sf
  convert ht.comp hK using 1
  funext u
  change (⟨f u.proj,J (f u.proj) (mfderiv P P f u.proj u.2)⟩ : TangentBundle P M) = _
  dsimp only [Function.comp_def,K,tangentMap]
  congr 1
  exact fermi_action g0 gh f sm hF J hJ u.proj u.2


include sm0 hg0 smh hgh in
/-- The same proof with the actual metrics exchanged gives inverse total-bundle continuity. -/
theorem source_inverse_continuous (sp0 : Function.Surjective pr0) (sph : Function.Surjective prh)
    (J : M → Plane ≃ₗ[ℝ] Plane)
    (hJ : ∀ q v w,gh.g.inner q (J q v) w = g0.g.inner q v w) :
    Continuous (fun u : TangentBundle P M =>
      (⟨u.proj,(J u.proj).symm u.2⟩ : TangentBundle P M)) := by
  apply source_action_continuous gh g0 prh smh hgh pr0 sm0 hg0 sph sp0
    (fun p => (J p).symm.toLinearMap)
  intro p v w
  change g0.g.inner p ((J p).symm v) w = gh.g.inner p v w
  simpa only [LinearEquiv.apply_symm_apply] using (hJ p ((J p).symm v) w).symm

include sm0 hg0 smh hgh in
/-- Every actual Borel section stays Borel under the metric-pairing action. -/
theorem source_action_borel [MeasurableSpace M]
    (sp0 : Function.Surjective pr0) (sph : Function.Surjective prh)
    (J : M → Plane →ₗ[ℝ] Plane)
    (hJ : ∀ q v w,gh.g.inner q (J q v) w = g0.g.inner q v w)
    (V : M → Plane)
    (hV : @Measurable M (TangentBundle P M) inferInstance (borel _)
      (fun p => (⟨p,V p⟩ : TangentBundle P M))) :
    @Measurable M (TangentBundle P M) inferInstance (borel _)
      (fun p => (⟨p,J p (V p)⟩ : TangentBundle P M)) :=
  (source_action_continuous g0 gh pr0 sm0 hg0 prh smh hgh sp0 sph J hJ).borel_measurable.comp hV

include sm0 hg0 smh hgh in
/-- Every actual Borel section stays Borel under the inverse metric-pairing action. -/
theorem source_inverse_borel [MeasurableSpace M]
    (sp0 : Function.Surjective pr0) (sph : Function.Surjective prh)
    (J : M → Plane ≃ₗ[ℝ] Plane)
    (hJ : ∀ q v w,gh.g.inner q (J q v) w = g0.g.inner q v w)
    (V : M → Plane)
    (hV : @Measurable M (TangentBundle P M) inferInstance (borel _)
      (fun p => (⟨p,V p⟩ : TangentBundle P M))) :
    @Measurable M (TangentBundle P M) inferInstance (borel _)
      (fun p => (⟨p,(J p).symm (V p)⟩ : TangentBundle P M)) :=
  (source_inverse_continuous g0 gh pr0 sm0 hg0 prh smh hgh sp0 sph J hJ).borel_measurable.comp hV
end Bolza.LocalMaximalitySourceMetricAction

run_cmd do
  for name in [``Bolza.LocalMaximalitySourceMetricAction.tangent_descent,
      ``Bolza.LocalMaximalitySourceMetricAction.fermi_action,
      ``Bolza.LocalMaximalitySourceMetricAction.model_total_continuous,
      ``Bolza.LocalMaximalitySourceMetricAction.source_action_continuous,
      ``Bolza.LocalMaximalitySourceMetricAction.source_inverse_continuous,
      ``Bolza.LocalMaximalitySourceMetricAction.source_action_borel,
      ``Bolza.LocalMaximalitySourceMetricAction.source_inverse_borel] do
    let info ← Lean.getConstInfo name
    if info.type.hasSorry then Lean.throwError m!"{name}: recovery in type"
    match info with
    | .thmInfo thm => if thm.value.hasSorry then Lean.throwError m!"{name}: recovery in proof"
    | _ => Lean.throwError m!"{name}: expected theorem"
