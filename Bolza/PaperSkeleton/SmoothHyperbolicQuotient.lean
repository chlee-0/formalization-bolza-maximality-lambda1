/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.HyperbolicUniversalCover
import Bolza.PaperSkeleton.SmoothHyperbolicOrientation
import Bolza.ThetaFamily.OrbitSurface.SurfaceOfOrbits

open Bundle CovariantDerivative Filter Manifold Topology
open scoped ContDiff Manifold UpperHalfPlane MatrixGroups

namespace Bolza.PaperSkeleton.SmoothHyperbolicQuotient

noncomputable section

open ThinPartFermi (Plane upperMetric)
open ThinPartFermiCovering (realTangent realTangent_apply realCoordinates_analytic)
open ThinPartEmbeddedCollar (Ambient ambientProjection)
open ThinPartAmbientCharts (chartedSpace analytic_manifold projection_tangent_bijective)
open ThinPartIsometryAnalytic (groups_analytic)
open SmoothHyperbolicDeck (nativeGroup localDisjoint quotientHomeomorph)
open ThetaFamily.OrbitSurface.SurfaceOfOrbits (surfaceOfCompactOrbits)

local notation "P" => 𝓘(ℝ, Plane)
local notation "C" => 𝓘(ℝ, ℂ)

/-- The Poincaré tensor and the quotient's half-plane tensor agree in real coordinates. -/
theorem poincare_inner (z : ℍ) (v w : TangentSpace C z) :
    inner ℝ v w = upperMetric z (realTangent z v) (realTangent z w) := by
  have hcoord (u : TangentSpace C z) : realTangent z u =
      Complex.equivRealProdCLM (tangentSpaceCastModel C z u) := by
    rw [realTangent_apply]
    have hd := z.tangentSpaceCastModel_mfderiv_apply
      (realCoordinates_analytic.mdifferentiable (by simp) z) u
    change mfderiv C P ThinPartFermiVolume.realCoordinates z u =
      fderiv ℝ (extChartAt P (ThinPartFermiVolume.realCoordinates z) ∘
        ThinPartFermiVolume.realCoordinates ∘ UpperHalfPlane.ofComplex) (z : ℂ)
        (tangentSpaceCastModel C z u) at hd
    have he : (extChartAt P (ThinPartFermiVolume.realCoordinates z) ∘
        ThinPartFermiVolume.realCoordinates ∘ UpperHalfPlane.ofComplex) =ᶠ[𝓝 (z : ℂ)]
        Complex.equivRealProdCLM := by
      filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with a ha
      simp [ThinPartFermiVolume.realCoordinates,
        UpperHalfPlane.ofComplex_apply_of_im_pos ha]
    rw [he.fderiv_eq, Complex.equivRealProdCLM.hasFDerivAt.fderiv] at hd
    exact hd
  rw [z.inner_tangentSpace, hcoord, hcoord, real_inner_eq_re_inner ℂ]
  change ((tangentSpaceCastModel C z w) * star (tangentSpaceCastModel C z v)).re / z.im ^ 2 = _
  simp [upperMetric, Complex.mul_re]
  ring

variable {M : Type} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold P ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace P x)]
    (pr : ℍ → M) (cov : IsCoveringMap pr) (surj : Function.Surjective pr)
    (hpr : TauCeti.IsLocalRiemannianIsometry C P pr)

local notation "Γ" => nativeGroup pr cov surj hpr
local notation "hΓ" => localDisjoint pr cov surj hpr
local notation "e" => quotientHomeomorph pr cov surj hpr

/-- The comparison map commutes with the two projections. -/
theorem quotientHomeomorph_projection (z : ℍ) : e (ambientProjection Γ z) = pr z := rfl

/-- The literal quotient comparison is smooth in both directions. -/
def quotientDiffeomorph :
    letI := chartedSpace Γ hΓ
    Diffeomorph P P (Ambient Γ) M ∞ := by
  letI := chartedSpace Γ hΓ
  let hq := ThinPartSmoothSource.projection_local_diffeomorph Γ hΓ
  let hp : IsLocalDiffeomorph C P ∞ pr := hpr.isLocalDiffeomorph (by simp) le_rfl
  refine { toEquiv := (e).toEquiv, contMDiff_toFun := ?_, contMDiff_invFun := ?_ }
  · intro q
    obtain ⟨z, rfl⟩ := Quotient.mk_surjective q
    change ContMDiffAt P P ∞ e (ambientProjection Γ z)
    let k := hq z
    have hk : ContMDiffAt P C ∞ k.localInverse (ambientProjection Γ z) :=
      k.contMDiffAt_localInverse.of_le (by simp)
    apply ((hpr.contMDiff _).comp _ hk).congr_of_eventuallyEq
    filter_upwards [k.localInverse_open_source.mem_nhds k.localInverse_mem_source] with y hy
    exact (congrArg e (k.localInverse_right_inv hy)).symm.trans
      (quotientHomeomorph_projection pr cov surj hpr _)
  · intro x
    obtain ⟨z, rfl⟩ := surj x
    change ContMDiffAt P P ∞ (e).symm (pr z)
    let k := hp z
    have ha : ContMDiff C P ∞ (ambientProjection Γ) := hq.contMDiff.of_le (by simp)
    apply ((ha _).comp _ k.contMDiffAt_localInverse).congr_of_eventuallyEq
    filter_upwards [k.localInverse_open_source.mem_nhds k.localInverse_mem_source] with y hy
    apply (e).injective
    rw [(e).apply_symm_apply, Function.comp_apply, quotientHomeomorph_projection,
      k.localInverse_right_inv hy]

/-- The quotient diffeomorphism identifies the two native tangent metrics. -/
def quotientIsometry :
    letI := chartedSpace Γ hΓ
    letI := analytic_manifold Γ hΓ (groups_analytic Γ)
    letI := ThinPartAmbientMetric.bundle Γ hΓ (groups_analytic Γ)
    TauCeti.RiemannianIsometry P P (Ambient Γ) M := by
  letI := chartedSpace Γ hΓ
  letI := analytic_manifold Γ hΓ (groups_analytic Γ)
  letI := ThinPartAmbientMetric.bundle Γ hΓ (groups_analytic Γ)
  let d := quotientDiffeomorph pr cov surj hpr
  have hde : (d : Ambient Γ → M) = e := rfl
  refine { toDiffeomorph := d, inner_mfderiv' := ?_ }
  intro q v w
  change @inner ℝ (TangentSpace P (d q)) _ (mfderiv P P (d : Ambient Γ → M) q v)
    (mfderiv P P (d : Ambient Γ → M) q w) = @inner ℝ (TangentSpace P q) _ v w
  rw [hde]
  obtain ⟨z, rfl⟩ := Quotient.mk_surjective q
  change @inner ℝ (TangentSpace P (e (ambientProjection Γ z))) _
    (mfderiv P P e (ambientProjection Γ z) v) (mfderiv P P e (ambientProjection Γ z) w) =
    @inner ℝ (TangentSpace P (ambientProjection Γ z)) _ v w
  have hs := (projection_tangent_bijective Γ hΓ (groups_analytic Γ) z).surjective
  obtain ⟨v₀, rfl⟩ := hs v
  obtain ⟨w₀, rfl⟩ := hs w
  have he : e ∘ ambientProjection Γ = pr := funext
    (quotientHomeomorph_projection pr cov surj hpr)
  have heDiff : ContMDiff P P ∞ e := hde ▸ d.contMDiff
  have ht (u : TangentSpace C z) :
      mfderiv P P e (ambientProjection Γ z) (mfderiv C P (ambientProjection Γ) z u) =
        mfderiv C P pr z u := by
    have hd := congrArg (fun f : ℍ → M => (mfderiv C P f z u : Plane)) he
    rw [mfderiv_comp z (heDiff.mdifferentiable (by simp) _)
      ((ThinPartSmoothSource.projection_local_diffeomorph Γ hΓ).contMDiff.mdifferentiable
        (by simp) z)] at hd
    exact hd
  rw [ht v₀, ht w₀, quotientHomeomorph_projection, hpr.inner_mfderiv]
  exact (poincare_inner z v₀ w₀).trans
    (ThinPartAmbientMetric.installed_projection_inner Γ hΓ (groups_analytic Γ) z v₀ w₀).symm

variable [CompactSpace M]

/-- Package the analytic quotient of a compact oriented surface with its given metric. -/
def surface
    (Ω : ∀ x : M, TangentSpace P x →ₗ[ℝ] TangentSpace P x →ₗ[ℝ] ℝ)
    (hc : Continuous (ThinPartSourceOrientation.formEvaluation Ω))
    (ha : ∀ x v, Ω x v v = 0) (hn : ∀ x, Ω x ≠ 0) : Model.Surface := by
  letI := (e).symm.compactSpace
  exact surfaceOfCompactOrbits Γ hΓ
    (SmoothHyperbolicOrientation.nativeGroup_orientation pr cov surj hpr Ω hc ha hn)

/-- A compact oriented curvature −1 metric is smoothly isometric to an analytic half-plane quotient. -/
theorem exists_surface
    {N : Type} [TopologicalSpace N] [ChartedSpace Plane N] [IsManifold P ∞ N]
    [T2Space N] [CompactSpace N] [ConnectedSpace N]
    (g : ContMDiffRiemannianMetric P ∞ Plane (fun x : N => TangentSpace P x))
    (x₀ : N)
    (hg : letI : RiemannianBundle (fun x : N => TangentSpace P x) := ⟨g.toRiemannianMetric⟩
      (leviCivitaConnection P N).HasConstantSectionalCurvature
        (isMetricCompatible_leviCivitaConnection P) (-1))
    (Ω : ∀ x : N, TangentSpace P x →ₗ[ℝ] TangentSpace P x →ₗ[ℝ] ℝ)
    (hc : Continuous (ThinPartSourceOrientation.formEvaluation Ω))
    (ha : ∀ x v, Ω x v v = 0) (hn : ∀ x, Ω x ≠ 0) :
    letI : RiemannianBundle (fun x : N => TangentSpace P x) := ⟨g.toRiemannianMetric⟩
    ∃ X : Model.Surface, Nonempty (TauCeti.RiemannianIsometry P P X.carrier N) := by
  letI : RiemannianBundle (fun x : N => TangentSpace P x) := ⟨g.toRiemannianMetric⟩
  obtain ⟨p, hp, hs, hi⟩ := HyperbolicUniversalCover.exists_covering_of_compact_surface g x₀ hg
  exact ⟨surface p hp hs hi Ω hc ha hn, ⟨quotientIsometry p hp hs hi⟩⟩

end
end Bolza.PaperSkeleton.SmoothHyperbolicQuotient

#print axioms Bolza.PaperSkeleton.SmoothHyperbolicQuotient.poincare_inner
#print axioms Bolza.PaperSkeleton.SmoothHyperbolicQuotient.quotientHomeomorph_projection
#print axioms Bolza.PaperSkeleton.SmoothHyperbolicQuotient.quotientDiffeomorph
#print axioms Bolza.PaperSkeleton.SmoothHyperbolicQuotient.quotientIsometry
#print axioms Bolza.PaperSkeleton.SmoothHyperbolicQuotient.surface
#print axioms Bolza.PaperSkeleton.SmoothHyperbolicQuotient.exists_surface
