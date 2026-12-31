/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartRealModel

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartSourceLiftSymmetry
open Topology Set Filter MeasureTheory Bundle
open scoped ContDiff Manifold Bundle UpperHalfPlane ENNReal
open ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts
local notation "P" => 𝓘(ℝ,Plane)
local notation "C" => 𝓘(ℝ,ℂ)

variable {M : Type*} [PseudoEMetricSpace M] [ChartedSpace Plane M] [IsManifold P ω M]
variable (pr : ℍ → M) (sm : IsLocalDiffeomorph C P ω pr)
    (surj : Function.Surjective pr) (F : M ≃ₜ M) (g : ℍ ≃ᵢ ℍ)
    (hl : ∀ z,F (pr z)=pr (g z))

include hl in
/-- An actual commuting hyperbolic lift also supplies the inverse lift equation. -/
theorem inverse_lift (z : ℍ) : F.symm (pr z)=pr (g.symm z) := by
  apply F.injective
  rw [F.apply_symm_apply,hl,g.apply_symm_apply]

include hl in
/-- The commuting equation identifies the literal source map with an analytic
covering branch, rather than assuming analytic regularity of that source map. -/
theorem local_expression (z : ℍ) :
    (F : M → M) =ᶠ[𝓝 (pr z)] pr ∘ g ∘ (sm z).localInverse := by
  have hu := (sm z).localInverse.open_source.mem_nhds (sm z).localInverse_mem_source
  filter_upwards [hu] with y hy
  have he := (sm z).localInverse_right_inv hy
  change F y=pr (g ((sm z).localInverse y))
  exact (congrArg F he).symm.trans (hl _)

include sm surj hl in
/-- A source homeomorphism with an actual hyperbolic lift is real analytic. -/
theorem analytic : ContMDiff P P ω F := by
  intro y
  obtain ⟨z,rfl⟩ := surj y
  have hi := (sm z).contMDiffAt_localInverse
  have hh := ((sm.contMDiff.comp (ThinPartIsometryAnalytic.isometry_analytic g)) _).comp (pr z) hi
  exact hh.congr_of_eventuallyEq (local_expression pr sm F g hl z)

/-- The diffeomorphism is constructed on the same actual point map and inverse. -/
def diffeomorph : Diffeomorph P P M M ω where
  toEquiv := F.toEquiv
  contMDiff_toFun := analytic pr sm surj F g hl
  contMDiff_invFun := analytic pr sm surj F.symm g.symm (inverse_lift pr F g hl)

theorem diffeomorph_apply (y : M) : diffeomorph pr sm surj F g hl y=F y := rfl

theorem diffeomorph_symm_apply (y : M) : (diffeomorph pr sm surj F g hl).symm y=F.symm y := rfl

include sm surj hl in
/-- Differentiate the actual commuting square at every lift, including all
original tangent vectors; the derivative regularity was derived above. -/
theorem tangent_lift (z : ℍ) (v : TangentSpace C z) :
    mfderiv P P F (pr z) (mfderiv C P pr z v)=
      mfderiv C P pr (g z) (mfderiv C C g z v) := by
  have he : (F : M → M) ∘ pr=pr ∘ g := funext hl
  have hd := congrArg (fun f : ℍ → M => mfderiv C P f z v) he
  rw [mfderiv_comp z ((analytic pr sm surj F g hl).mdifferentiable (by simp) _)
    (sm.mdifferentiable (by simp) z),
    mfderiv_comp z (sm.mdifferentiable (by simp) _)
      ((ThinPartIsometryAnalytic.isometry_analytic g).mdifferentiable (by simp) z)] at hd
  exact hd

section Metric
variable [RiemannianBundle (fun y : M => TangentSpace P y)]
variable (hg : ∀ (z : ℍ) (u v : TangentSpace C z),
    inner ℝ (mfderiv C P pr z u) (mfderiv C P pr z v)=
      upperMetric z (ThinPartFermiCovering.realTangent z u) (ThinPartFermiCovering.realTangent z v))

include sm surj hl hg in
/-- The original metric law of the source homeomorphism follows from the actual
hyperbolic lift and the covering metric. No source isometry premise is supplied. -/
theorem metric (y : M) (u v : TangentSpace P y) :
    inner ℝ (mfderiv P P F y u) (mfderiv P P F y v)=inner ℝ u v := by
  obtain ⟨z,rfl⟩ := surj y
  let a := (mfderiv C P pr z).inverse u
  let b := (mfderiv C P pr z).inverse v
  have hi := sm.isInvertible_mfderiv (by simp) z
  have ha : mfderiv C P pr z a=u := hi.self_apply_inverse u
  have hb : mfderiv C P pr z b=v := hi.self_apply_inverse v
  rw [← ha,← hb,tangent_lift pr sm surj F g hl,tangent_lift pr sm surj F g hl,
    hg z]
  have hh := hg (g z) (mfderiv C C g z a) (mfderiv C C g z b)
  rw [← hl z] at hh
  exact hh.trans (ThinPartIsometryAnalytic.tangent_metric g z a b)

end Metric

section Spectral
variable [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun y : M => TangentSpace P y)]
variable (hg : ∀ (z : ℍ) (u v : TangentSpace C z),
    inner ℝ (mfderiv C P pr z u) (mfderiv C P pr z v)=
      upperMetric z (ThinPartFermiCovering.realTangent z u) (ThinPartFermiCovering.realTangent z v))
    (cov : IsCoveringMap pr)

include sm surj hl hg cov in
/-- The independently installed metric/atlas volume is preserved by the actual
lifted source homeomorphism, with its analytic and metric laws derived. -/
theorem measurePreserving : MeasurePreserving F
    (ThinPartSourceAtlasVolume.atlasVolume (M := M))
    (ThinPartSourceAtlasVolume.atlasVolume (M := M)) :=
  ThinPartSourceSymmetry.supplied_atlas_measurePreserving pr sm hg
    (diffeomorph pr sm surj F g hl) (metric pr sm surj F g hl hg) cov surj

include sm surj hl hg cov in
/-- Literal odd functions have zero metric-volume integral under a genuine lift;
no involution, source metric symmetry or measure-preservation premise occurs. -/
theorem odd_integral_zero (f : M → ℝ) (ho : ∀ y,f (F y) = -f y) :
    (∫ y,f y ∂ThinPartSourceAtlasVolume.atlasVolume (M := M))=0 := by
  have hp : MeasurePreserving F.toMeasurableEquiv
      (ThinPartSourceAtlasVolume.atlasVolume (M := M))
      (ThinPartSourceAtlasVolume.atlasVolume (M := M)) :=
    measurePreserving pr sm surj F g hl hg cov
  have hi := hp.integral_comp' f
  change (∫ y,f (F y) ∂ThinPartSourceAtlasVolume.atlasVolume (M := M))=
    ∫ y,f y ∂ThinPartSourceAtlasVolume.atlasVolume (M := M) at hi
  have he : (fun y => f (F y))=fun y => -f y := funext ho
  rw [he,integral_neg] at hi
  linarith

include sm surj hl hg cov in
/-- All independent metric weak-form graph tests transport. Metric regularity is
derived from the actual cover; no smooth core,H2 or operator-correctness input occurs. -/
theorem atlas_graph :
    letI := ThinPartSourceMetricRegularity.source_analytic_bundle pr sm hg surj
    letI : IsContMDiffRiemannianBundle P 1 Plane (fun y : M => TangentSpace P y) :=
      IsContMDiffRiemannianBundle.of_le (show (1 : ℕ∞ω) ≤ ω by simp)
    ∀ x f : Lp ℝ 2 (ThinPartSourceAtlasVolume.atlasVolume (M := M)),
      ThinPartIntrinsicSpectrum.Represents (ThinPartSourceAtlasVolume.atlasVolume (M := M))
        (Lp.compMeasurePreserving F (measurePreserving pr sm surj F g hl hg cov) x)
        (Lp.compMeasurePreserving F (measurePreserving pr sm surj F g hl hg cov) f) ↔
      ThinPartIntrinsicSpectrum.Represents (ThinPartSourceAtlasVolume.atlasVolume (M := M)) x f := by
  letI := ThinPartSourceMetricRegularity.source_analytic_bundle pr sm hg surj
  letI : IsContMDiffRiemannianBundle P 1 Plane (fun y : M => TangentSpace P y) :=
    IsContMDiffRiemannianBundle.of_le (show (1 : ℕ∞ω) ≤ ω by simp)
  exact ThinPartSourceEquivariance.supplied_atlas_graph pr sm hg
    (diffeomorph pr sm surj F g hl) (metric pr sm surj F g hl hg) cov surj

end Spectral

/-- A concrete source-cover model used to test actual lift descent. -/
def fermiDiffeomorph : Diffeomorph P C Plane ℍ ω where
  toEquiv := (homeomorph 1 one_ne_zero).toEquiv
  contMDiff_toFun := ThinPartFermiCovering.lift_analytic 1
  contMDiff_invFun := ThinPartFermiCovering.inverse_analytic 1

def fermiMap (a : ℍ ≃ᵢ ℍ) : Plane ≃ₜ Plane :=
  ((homeomorph 1 one_ne_zero).trans a.toHomeomorph).trans (homeomorph 1 one_ne_zero).symm

theorem fermi_lift (a : ℍ ≃ᵢ ℍ) (z : ℍ) :
    fermiMap a (inverse 1 z)=inverse 1 (a z) := by
  change inverse 1 (a (lift 1 (inverse 1 z)))=inverse 1 (a z)
  rw [inverse_right 1 one_ne_zero]

theorem fermi_inverse_tangent (p v : Plane) :
    mfderiv C P (inverse 1) (lift 1 p) (ThinPartFermiCovering.liftTangent 1 p v)=v := by
  have hc := mfderiv_comp_apply_of_eq p
    ((ThinPartFermiCovering.inverse_analytic 1).mdifferentiable (by simp) _)
    ((ThinPartFermiCovering.lift_analytic 1).mdifferentiable (by simp) p) rfl v
  have he : inverse 1 ∘ lift 1=(id : Plane → Plane) := funext (inverse_left 1 one_ne_zero)
  rw [he,mfderiv_id] at hc
  change @Eq Plane _ _ at hc ⊢
  change v=mfderiv C P (inverse 1) (lift 1 p) (ThinPartFermiCovering.liftTangent 1 p v) at hc
  exact hc.symm

/-- The actual Fermi-plane metric is exactly the metric of its inverse H-cover. -/
theorem fermi_cover_metric :
    letI : RiemannianBundle (fun y : Plane => TangentSpace P y) := ThinPartFermiCurvature.bundle
    ∀ (z : ℍ) (u v : TangentSpace C z),
      inner ℝ (mfderiv C P (inverse 1) z u) (mfderiv C P (inverse 1) z v)=
        upperMetric z (ThinPartFermiCovering.realTangent z u) (ThinPartFermiCovering.realTangent z v) := by
  letI : RiemannianBundle (fun y : Plane => TangentSpace P y) := ThinPartFermiCurvature.bundle
  intro z u v
  obtain ⟨p,rfl⟩ := (homeomorph 1 one_ne_zero).surjective z
  change inner ℝ (mfderiv C P (inverse 1) (lift 1 p) u) (mfderiv C P (inverse 1) (lift 1 p) v)=
    upperMetric (lift 1 p) (ThinPartFermiCovering.realTangent (lift 1 p) u)
      (ThinPartFermiCovering.realTangent (lift 1 p) v)
  obtain ⟨a,rfl⟩ := (ThinPartFermiCovering.liftTangent 1 p).surjective u
  obtain ⟨b,rfl⟩ := (ThinPartFermiCovering.liftTangent 1 p).surjective v
  rw [fermi_inverse_tangent,fermi_inverse_tangent]
  change @inner ℝ (TangentSpace P (inverse 1 (lift 1 p))) _ a b = _
  rw [inverse_left 1 one_ne_zero,ThinPartFermiCurvature.installed_inner,
    ThinPartFermiCovering.lift_realTangent,ThinPartFermiCovering.lift_realTangent,
    ← ThinPartFermi.actual_fderiv]
  exact ThinPartFermiCurvature.metric_native p a b

/-- Every actual native motion, including reflected motions, descends in this
noncompact model with its original metric law derived from the cover. -/
theorem fermi_metric (a : ℍ ≃ᵢ ℍ) :
    letI : RiemannianBundle (fun y : Plane => TangentSpace P y) := ThinPartFermiCurvature.bundle
    ∀ (y : Plane) (u v : TangentSpace P y),
      inner ℝ (mfderiv P P (fermiMap a) y u) (mfderiv P P (fermiMap a) y v)=inner ℝ u v := by
  letI : RiemannianBundle (fun y : Plane => TangentSpace P y) := ThinPartFermiCurvature.bundle
  exact metric (inverse 1) fermiDiffeomorph.symm.isLocalDiffeomorph
    (homeomorph 1 one_ne_zero).symm.surjective (fermiMap a) a (fermi_lift a) fermi_cover_metric

/-- A genuine unit-displacement motion remains nonidentity on the actual source. -/
theorem nonidentity_fermi_model : ∃ a : ℍ ≃ᵢ ℍ,
    dist UpperHalfPlane.I (a UpperHalfPlane.I)=1 ∧
    fermiMap a (inverse 1 UpperHalfPlane.I)≠inverse 1 UpperHalfPlane.I ∧
    ContMDiff P P ω (fermiMap a) := by
  obtain ⟨a,ha,hd,hlen,hm⟩ := ThinPartIsometryAnalytic.genuine_unit_dilation
  refine ⟨a,hlen,?_,analytic (inverse 1) fermiDiffeomorph.symm.isLocalDiffeomorph
    (homeomorph 1 one_ne_zero).symm.surjective (fermiMap a) a (fermi_lift a)⟩
  intro he
  rw [fermi_lift] at he
  have hh := (homeomorph 1 one_ne_zero).symm.injective he
  rw [hh,dist_self] at hlen
  norm_num at hlen

end Bolza.ThinPartSourceLiftSymmetry
