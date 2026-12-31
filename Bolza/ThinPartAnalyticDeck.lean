/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartSmoothSource

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartAnalyticDeck
open Topology Set Filter MeasureTheory Bundle
open scoped UpperHalfPlane ContDiff Manifold ENNReal Bundle
open ThinPartFermi ThinPartFermiCovering ThinPartEmbeddedCollar ThinPartAmbientCharts
local notation "C" => 𝓘(ℝ, ℂ)
local notation "P" => 𝓘(ℝ, Plane)
local notation "R" => 𝓘(ℝ, ℝ)

section
variable {M : Type*} [PseudoEMetricSpace M] [ChartedSpace Plane M] [IsManifold P ω M]
variable (pr : ℍ → M) (sm : IsLocalDiffeomorph C P ω pr)
include sm

/-- A deck homeomorphism is locally the original analytic covering followed by its inverse branch. -/
theorem deck_germ (g : deck pr) (z : ℍ) :
    (fun w : ℍ => g • w) =ᶠ[𝓝 z] (sm (g • z)).localInverse ∘ pr := by
  have hu := (sm (g • z)).localInverse.open_target.mem_nhds
    (sm (g • z)).localInverse_mem_target
  filter_upwards [(g : ℍ ≃ₜ ℍ).continuous.continuousAt.tendsto.eventually hu] with w hw
  have hh := (sm (g • z)).localInverse_left_inv hw
  change (sm (g • z)).localInverse (pr (g • w)) = g • w at hh
  rw [deck.proj_smul g w] at hh
  exact hh.symm

/-- This analyticity uses original local covering branches, before any native isometry is constructed. -/
theorem deck_analytic (g : deck pr) : ContMDiff C C ω (fun z : ℍ => g • z) := by
  intro z
  have hi := (sm (g • z)).contMDiffAt_localInverse
  rw [deck.proj_smul g z] at hi
  exact (hi.comp z (sm.contMDiff z)).congr_of_eventuallyEq (deck_germ pr sm g z)

/-- Differentiate the literal deck projection identity in the supplied source atlas. -/
theorem projection_tangent (g : deck pr) (z : ℍ) (v : TangentSpace C z) :
    mfderiv C P pr (g • z) (mfderiv C C (fun w : ℍ => g • w) z v) = mfderiv C P pr z v := by
  have he : pr ∘ (fun w : ℍ => g • w) = pr := funext (deck.proj_smul g)
  have hd := congrArg (fun f : ℍ → M => mfderiv C P f z v) he
  rw [mfderiv_comp z (sm.contMDiff.mdifferentiable (by simp) _)
    ((deck_analytic pr sm g).mdifferentiable (by simp) z)] at hd
  exact hd

section Metric
variable [RiemannianBundle (fun x : M => TangentSpace P x)]
variable (hm : ∀ (z : ℍ) (v u : TangentSpace C z),
  @inner ℝ (TangentSpace P (pr z)) _ (mfderiv C P pr z v) (mfderiv C P pr z u) =
    upperMetric z (realTangent z v) (realTangent z u))
include hm

/-- Projection cancellation gives the full hyperbolic tangent pairing, without a source distance premise. -/
theorem deck_inner (g : deck pr) (z : ℍ) (v u : TangentSpace C z) :
    upperMetric (g • z) (realTangent (g • z) (mfderiv C C (fun w : ℍ => g • w) z v))
      (realTangent (g • z) (mfderiv C C (fun w : ℍ => g • w) z u)) =
      upperMetric z (realTangent z v) (realTangent z u) := by
  have hh := hm (g • z) (mfderiv C C (fun w : ℍ => g • w) z v)
    (mfderiv C C (fun w : ℍ => g • w) z u)
  rw [projection_tangent pr sm g z v,projection_tangent pr sm g z u,
    deck.proj_smul g z,hm z v u] at hh
  exact hh.symm

/-- Actual conformal speed follows from the differentiated covering metric law. -/
theorem deck_speed (g : deck pr) (G : ℝ → ℍ) (hG : ContMDiff R C 1 G) (t : ℝ) :
    ThinPartFermiPaths.hyperbolicSpeed ((fun z : ℍ => g • z) ∘ G) t =
      ThinPartFermiPaths.hyperbolicSpeed G t := by
  unfold ThinPartFermiPaths.hyperbolicSpeed
  rw [mfderiv_comp_apply_of_eq t ((deck_analytic pr sm g).mdifferentiable (by simp) _)
    (hG.mdifferentiable (by simp) t) rfl]
  exact congrArg Real.sqrt (deck_inner pr sm hm g (G t) _ _)

/-- All global C1 lift lengths are preserved, with the original speed integral. -/
theorem deck_length (g : deck pr) (G : ℝ → ℍ) (hG : ContMDiff R C 1 G) :
    ThinPartFermiPaths.conformalPathLength ((fun z : ℍ => g • z) ∘ G) =
      ThinPartFermiPaths.conformalPathLength G := by
  unfold ThinPartFermiPaths.conformalPathLength
  apply lintegral_congr
  intro t
  rw [deck_speed pr sm hm g G hG t]

/-- Genuine minimizing hyperbolic paths give global nonexpansion. -/
theorem deck_edist_le (g : deck pr) (z w : ℍ) : edist (g • z) (g • w) ≤ edist z w := by
  obtain ⟨G,hG,h0,h1,hL⟩ := ThinPartHyperbolicDistance.exists_minimizing_path z w
  have hG1 : ContMDiff R C 1 G := hG.of_le (by simp)
  have hh := ThinPartHyperbolicDistance.edist_le_conformalPathLength
    ((fun z : ℍ => g • z) ∘ G) (((deck_analytic pr sm g).of_le (by simp)).comp hG1)
  rw [deck_length pr sm hm g G hG1,hL] at hh
  simpa only [Function.comp_apply,h0,h1] using hh

/-- Applying the derived bound to both inverse deck maps proves an actual native isometry. -/
theorem deck_isometry (g : deck pr) : Isometry (fun z : ℍ => g • z) := by
  intro z w
  apply le_antisymm
  · exact deck_edist_le pr sm hm g z w
  · simpa only [inv_smul_smul] using deck_edist_le pr sm hm g⁻¹ (g • z) (g • w)

/-- A coherent faithful native representation is derived from the original differential metric law. -/
def representation : deck pr →* (ℍ ≃ᵢ ℍ) where
  toFun g := { (g : ℍ ≃ₜ ℍ).toEquiv with isometry_toFun := deck_isometry pr sm hm g }
  map_one' := by ext z; rfl
  map_mul' g k := by ext z; rfl

theorem representation_apply (g : deck pr) (z : ℍ) : representation pr sm hm g z = g • z := rfl

theorem representation_injective : Function.Injective (representation pr sm hm) := by
  intro g k he
  apply Subtype.ext
  apply Homeomorph.ext
  intro z
  exact congrArg (fun e : ℍ ≃ᵢ ℍ => e z) he

/-- The entire effective image; no orientation or SL2 choice is inferred. -/
def nativeGroup : Subgroup (ℍ ≃ᵢ ℍ) := (representation pr sm hm).range

theorem fiber_native (cov : IsCoveringMap pr) (a b : ℍ) :
    pr a = pr b ↔ ∃ g : nativeGroup pr sm hm, (g : ℍ ≃ᵢ ℍ) a = b := by
  constructor
  · intro hab
    let g := ThinPartUniversalCover.deckOf pr cov a b hab
    exact ⟨⟨representation pr sm hm g,⟨g,rfl⟩⟩,ThinPartUniversalCover.deckOf_base pr cov a b hab⟩
  · rintro ⟨⟨g,hg⟩,he⟩
    obtain ⟨k,rfl⟩ := hg
    exact (deck.proj_smul k a).symm.trans (congrArg pr he)

theorem native_localDisjoint (cov : IsCoveringMap pr) (surj : Function.Surjective pr) :
    LocalDisjoint (nativeGroup pr sm hm) := by
  intro z
  obtain ⟨U,hU,hh⟩ := ThinPartUniversalCover.deck_disjoint pr cov surj z
  refine ⟨U,hU,?_⟩
  rintro ⟨g,hg⟩ hi
  obtain ⟨k,rfl⟩ := hg
  have hk : k = 1 := hh k hi
  apply Subtype.ext
  exact (congrArg (representation pr sm hm) hk).trans (representation pr sm hm).map_one

/-- The full source, with no separate local-distance input. -/
def sourceHomeomorph (cov : IsCoveringMap pr) (surj : Function.Surjective pr) :
    Ambient (nativeGroup pr sm hm) ≃ₜ M := by
  let e : Ambient (nativeGroup pr sm hm) ≃ₜ Quotient (Setoid.ker pr) :=
    Homeomorph.Quotient.congrRight (fun a b => (fiber_native pr sm hm cov a b).symm)
  exact e.trans (Topology.IsQuotientMap.homeomorph (f := ⟨pr,cov.continuous⟩) (cov.isQuotientMap surj))

theorem sourceHomeomorph_projection (cov : IsCoveringMap pr) (surj : Function.Surjective pr) (z : ℍ) :
    sourceHomeomorph pr sm hm cov surj (ambientProjection (nativeGroup pr sm hm) z) = pr z := rfl

theorem native_compact (cov : IsCoveringMap pr) (surj : Function.Surjective pr) [CompactSpace M] :
    CompactSpace (Ambient (nativeGroup pr sm hm)) :=
  (sourceHomeomorph pr sm hm cov surj).symm.compactSpace

/-- Upgrade the identical whole source map in its original atlas. -/
def sourceDiffeomorph (cov : IsCoveringMap pr) (surj : Function.Surjective pr) :
    let Γ := nativeGroup pr sm hm
    let h := native_localDisjoint pr sm hm cov surj
    letI := chartedSpace Γ h
    Diffeomorph P P (Ambient Γ) M ω :=
  ThinPartSmoothSource.sourceDiffeomorph _ _ pr (sourceHomeomorph pr sm hm cov surj)
    (sourceHomeomorph_projection pr sm hm cov surj) sm

/-- The original path-infimum metric identifies the entire source map isometrically. -/
theorem source_isometry (cov : IsCoveringMap pr) (surj : Function.Surjective pr)
    [IsRiemannianManifold P M] :
    let Γ := nativeGroup pr sm hm
    let h := native_localDisjoint pr sm hm cov surj
    letI := ThinPartAmbientLengthMetric.emetric Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
    Isometry (sourceHomeomorph pr sm hm cov surj) :=
  ThinPartSmoothSource.source_isometry _ _ pr (sourceHomeomorph pr sm hm cov surj)
    (sourceHomeomorph_projection pr sm hm cov surj) sm hm

/-- The former local-distance input is now a consequence under the original Riemannian metric. -/
theorem projection_local_distance (cov : IsCoveringMap pr) (surj : Function.Surjective pr)
    [IsRiemannianManifold P M] :
    ∀ z, ∀ᶠ w in 𝓝 z, edist (pr z) (pr w) = edist z w := by
  let Γ := nativeGroup pr sm hm
  let h := native_localDisjoint pr sm hm cov surj
  let ha := ThinPartIsometryAnalytic.groups_analytic Γ
  letI := ThinPartAmbientLengthMetric.emetric Γ h ha
  have he := source_isometry pr sm hm cov surj
  intro z
  filter_upwards [ThinPartDeckMetric.ambient_metric_input Γ h ha z] with w hw
  rw [← sourceHomeomorph_projection pr sm hm cov surj z,
    ← sourceHomeomorph_projection pr sm hm cov surj w,he.edist_eq]
  exact hw

/-- The earlier distance-based representation is the identical homomorphism when fed the derived law. -/
theorem representation_eq_distance (cov : IsCoveringMap pr) (surj : Function.Surjective pr)
    [IsRiemannianManifold P M] :
    representation pr sm hm = ThinPartDeckMetric.representation pr
      (projection_local_distance pr sm hm cov surj) := by
  ext g z
  rfl

end Metric
end

/-- A nonidentity actual cyclic deck map realizes the differential-only construction. -/
theorem genuine_cyclic_deck :
    let Γ := periodGroup 1
    let pr := ambientProjection Γ
    let h := cyclic_localDisjoint 1
    let ha := ThinPartIsometryAnalytic.groups_analytic Γ
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    letI := ThinPartAmbientLengthMetric.emetric Γ h ha
    ∃ g : deck pr, g ≠ 1 ∧ dist (g • UpperHalfPlane.I) UpperHalfPlane.I = 1 ∧
      representation pr (ThinPartSmoothSource.projection_local_diffeomorph Γ h)
        (ThinPartAmbientMetric.installed_projection_inner Γ h ha) g UpperHalfPlane.I = g • UpperHalfPlane.I := by
  dsimp only
  let Γ := periodGroup 1
  let h := cyclic_localDisjoint 1
  let ha := ThinPartIsometryAnalytic.groups_analytic Γ
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  letI := ThinPartAmbientLengthMetric.emetric Γ h ha
  obtain ⟨g,hg,hd,_⟩ := ThinPartDeckMetric.genuine_cyclic_metric_deck
  exact ⟨g,hg,hd,rfl⟩

/-- The whole newly reconstructed source is compared with a genuine original cyclic quotient atlas. -/
theorem genuine_cyclic_source :
    let Γ := periodGroup 1
    let h := cyclic_localDisjoint 1
    let ha := ThinPartIsometryAnalytic.groups_analytic Γ
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    letI := ThinPartAmbientLengthMetric.emetric Γ h ha
    let pr := ambientProjection Γ
    let sm := ThinPartSmoothSource.projection_local_diffeomorph Γ h
    let hm := ThinPartAmbientMetric.installed_projection_inner Γ h ha
    let cov := projection_covering Γ h
    let surj : Function.Surjective pr := Quotient.mk_surjective
    let Δ := nativeGroup pr sm hm
    let hd := native_localDisjoint pr sm hm cov surj
    letI := chartedSpace Δ hd
    ∃ d : Diffeomorph P P (Ambient Δ) (Ambient Γ) ω,
      ∀ z, d (ambientProjection Δ z) = pr z := by
  dsimp only
  let Γ := periodGroup 1
  let h := cyclic_localDisjoint 1
  let ha := ThinPartIsometryAnalytic.groups_analytic Γ
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  letI := ThinPartAmbientLengthMetric.emetric Γ h ha
  let pr := ambientProjection Γ
  let sm := ThinPartSmoothSource.projection_local_diffeomorph Γ h
  let hm := ThinPartAmbientMetric.installed_projection_inner Γ h ha
  let cov := projection_covering Γ h
  let surj : Function.Surjective pr := Quotient.mk_surjective
  exact ⟨sourceDiffeomorph pr sm hm cov surj,fun _ => rfl⟩

end Bolza.ThinPartAnalyticDeck
