/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartIsometryAnalytic
public import Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartSmoothSource
open Topology Set Filter MeasureTheory Bundle
open scoped UpperHalfPlane ContDiff Manifold ENNReal Bundle
open ThinPartFermi ThinPartFermiCovering ThinPartEmbeddedCollar ThinPartAmbientCharts
local notation "C" => 𝓘(ℝ, ℂ)
local notation "P" => 𝓘(ℝ, Plane)
local notation "R" => 𝓘(ℝ, ℝ)

/-- Actual native projection branches give the library local-diffeomorphism property. -/
theorem projection_local_diffeomorph (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) :
    letI := chartedSpace Γ h
    IsLocalDiffeomorph C P ω (ambientProjection Γ) := by
  letI := chartedSpace Γ h
  let ha := ThinPartIsometryAnalytic.groups_analytic Γ
  intro z
  let e := (branch Γ h z).symm
  let phi : PartialDiffeomorph C P ℍ (Ambient Γ) ω :=
    { toPartialEquiv := e.toPartialEquiv
      open_source := e.open_source
      open_target := e.open_target
      contMDiffOn_toFun := by
        intro u hu
        change ContMDiffWithinAt C P ω ((branch Γ h z).symm : ℍ → Ambient Γ) e.source u
        rw [branch_symm Γ h z]
        exact (projection_analytic Γ h ha u).contMDiffWithinAt
      contMDiffOn_invFun := by
        intro q hq
        exact (branch_analytic Γ h ha z q hq).contMDiffWithinAt }
  have hz : z ∈ phi.source := (projection_localHomeomorph Γ h).self_mem_localInverseAt_target
  have hf := phi.isLocalDiffeomorphAt C P ω hz
  change IsLocalDiffeomorphAt C P ω ((branch Γ h z).symm : ℍ → Ambient Γ) z at hf
  rw [branch_symm Γ h z] at hf
  exact hf

section
variable (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
variable {M : Type*} [PseudoEMetricSpace M] [ChartedSpace Plane M] [IsManifold P ω M]
variable (pr : ℍ → M) (e : Ambient Γ ≃ₜ M)
variable (ep : ∀ z, e (ambientProjection Γ z) = pr z)
variable (sm : IsLocalDiffeomorph C P ω pr)
include h ep sm

/-- The original source map agrees locally with its actual native lift branch. -/
theorem forward_germ (q : Ambient Γ) :
    e =ᶠ[𝓝 q] pr ∘ branch Γ h q.out := by
  have hq := ThinPartAmbientMetric.preferred_source Γ h q
  filter_upwards [(branch Γ h q.out).open_source.mem_nhds hq] with u hu
  exact (congrArg e (branch_section Γ h q.out u hu)).symm.trans (ep _)

/-- The inverse is the native projection of the library's actual analytic local inverse. -/
theorem inverse_germ (z : ℍ) :
    e.symm =ᶠ[𝓝 (pr z)] ambientProjection Γ ∘ (sm z).localInverse := by
  filter_upwards [(sm z).localInverse_open_source.mem_nhds (sm z).localInverse_mem_source] with y hy
  apply e.injective
  calc
    e (e.symm y) = y := e.apply_symm_apply y
    _ = pr ((sm z).localInverse y) := ((sm z).localInverse_right_inv hy).symm
    _ = e (ambientProjection Γ ((sm z).localInverse y)) := (ep _).symm

/-- This is analyticity of the existing whole source homeomorphism, not a new atlas on M. -/
theorem forward_analytic :
    letI := chartedSpace Γ h
    ContMDiff P P ω e := by
  letI := chartedSpace Γ h
  let ha := ThinPartIsometryAnalytic.groups_analytic Γ
  letI := analytic_manifold Γ h ha
  intro q
  have hr := (sm.contMDiff (branch Γ h q.out q)).comp q
    (branch_analytic Γ h ha q.out q (ThinPartAmbientMetric.preferred_source Γ h q))
  exact hr.congr_of_eventuallyEq (forward_germ Γ h pr e ep sm q)

/-- Analyticity of the literal inverse map in the supplied original source charts. -/
theorem inverse_analytic :
    letI := chartedSpace Γ h
    ContMDiff P P ω e.symm := by
  letI := chartedSpace Γ h
  let ha := ThinPartIsometryAnalytic.groups_analytic Γ
  letI := analytic_manifold Γ h ha
  intro y
  have hs : Function.Surjective pr := by
    intro u
    obtain ⟨q,hq⟩ := e.surjective u
    refine ⟨q.out,?_⟩
    rw [← ep]
    simpa only [ambientProjection,Quotient.out_eq] using hq
  obtain ⟨z,hz⟩ := hs y
  subst y
  have hr := (projection_analytic Γ h ha ((sm z).localInverse (pr z))).comp (pr z)
    (sm z).contMDiffAt_localInverse
  exact hr.congr_of_eventuallyEq (inverse_germ Γ h pr e ep sm z)

/-- Bundle the identical forward/inverse homeomorphism as an actual analytic diffeomorphism. -/
def sourceDiffeomorph :
    letI := chartedSpace Γ h
    Diffeomorph P P (Ambient Γ) M ω := by
  letI := chartedSpace Γ h
  exact { toEquiv := e.toEquiv
          contMDiff_toFun := forward_analytic Γ h pr e ep sm
          contMDiff_invFun := inverse_analytic Γ h pr e ep sm }

theorem sourceDiffeomorph_apply (q : Ambient Γ) :
    sourceDiffeomorph Γ h pr e ep sm q = e q := rfl

theorem sourceDiffeomorph_symm_apply (y : M) :
    letI := chartedSpace Γ h
    (sourceDiffeomorph Γ h pr e ep sm).symm y = e.symm y := rfl

/-- Differentiate the actual projection identity in the original source atlas. -/
theorem projection_tangent (z : ℍ) (v : TangentSpace C z) :
    letI := chartedSpace Γ h
    mfderiv P P e (ambientProjection Γ z) (mfderiv C P (ambientProjection Γ) z v) =
      mfderiv C P pr z v := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
  have he : e ∘ ambientProjection Γ = pr := funext ep
  have hd := congrArg (fun f : ℍ → M => mfderiv C P f z v) he
  rw [mfderiv_comp z ((forward_analytic Γ h pr e ep sm).mdifferentiable (by simp) _)
    ((projection_analytic Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)).mdifferentiable (by simp) z)] at hd
  exact hd

section Metric
variable [RiemannianBundle (fun x : M => TangentSpace P x)]
variable (hm : ∀ (z : ℍ) (v u : TangentSpace C z),
  @inner ℝ (TangentSpace P (pr z)) _ (mfderiv C P pr z v) (mfderiv C P pr z u) =
    upperMetric z (realTangent z v) (realTangent z u))
include hm

/-- The original covering metric law determines the whole quotient-to-source tangent pairing. -/
theorem forward_inner (q : Ambient Γ) (v u : Plane) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) :=
      ThinPartAmbientMetric.bundle Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
    @inner ℝ (TangentSpace P (e q)) _ (mfderiv P P e q v) (mfderiv P P e q u) =
      @inner ℝ (TangentSpace P q) _ v u := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) :=
    ThinPartAmbientMetric.bundle Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
  obtain ⟨z,rfl⟩ := Quotient.mk_surjective q
  change @inner ℝ (TangentSpace P (e (ambientProjection Γ z))) _
    (mfderiv P P e (ambientProjection Γ z) v) (mfderiv P P e (ambientProjection Γ z) u) =
    @inner ℝ (TangentSpace P (ambientProjection Γ z)) _ v u
  obtain ⟨v0,rfl⟩ := (projection_tangent_bijective Γ h (ThinPartIsometryAnalytic.groups_analytic Γ) z).surjective v
  obtain ⟨u0,rfl⟩ := (projection_tangent_bijective Γ h (ThinPartIsometryAnalytic.groups_analytic Γ) z).surjective u
  rw [projection_tangent Γ h pr e ep sm z v0,projection_tangent Γ h pr e ep sm z u0,ep z,
    ThinPartAmbientMetric.installed_projection_inner Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)]
  exact hm z v0 u0

/-- Norm preservation uses the actually installed source and quotient tangent norms. -/
theorem forward_norm (q : Ambient Γ) (v : Plane) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) :=
      ThinPartAmbientMetric.bundle Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
    @norm (TangentSpace P (e q)) _ (mfderiv P P e q v) = @norm (TangentSpace P q) _ v := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) :=
    ThinPartAmbientMetric.bundle Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
  have hh := forward_inner Γ h pr e ep sm hm q v v
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at hh
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hh

/-- Every actual C1 quotient path retains its installed Riemannian length on the original source. -/
theorem forward_pathELength (G : ℝ → Ambient Γ)
    (hG : letI := chartedSpace Γ h; ContMDiff R P 1 G) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) :=
      ThinPartAmbientMetric.bundle Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
    Manifold.pathELength P (e ∘ G) 0 1 = Manifold.pathELength P G 0 1 := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) :=
    ThinPartAmbientMetric.bundle Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
  rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc,Manifold.pathELength_eq_lintegral_mfderiv_Icc]
  apply lintegral_congr
  intro t
  rw [mfderiv_comp t ((forward_analytic Γ h pr e ep sm).mdifferentiable (by simp) _) (hG.mdifferentiable (by simp) t)]
  rw [← ofReal_norm,← ofReal_norm]
  congr 1
  exact forward_norm Γ h pr e ep sm hm (G t) (mfderiv R P G t 1)

/-- Literal inverse paths retain length too, not merely the forward path image. -/
theorem inverse_pathELength (G : ℝ → M) (hG : ContMDiff R P 1 G) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) :=
      ThinPartAmbientMetric.bundle Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
    Manifold.pathELength P (e.symm ∘ G) 0 1 = Manifold.pathELength P G 0 1 := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) :=
    ThinPartAmbientMetric.bundle Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
  have hh := forward_pathELength Γ h pr e ep sm hm (e.symm ∘ G)
    (((inverse_analytic Γ h pr e ep sm).of_le (by simp)).comp hG)
  have he : e ∘ (e.symm ∘ G) = G := by funext t; exact e.apply_symm_apply (G t)
  rw [he] at hh
  exact hh.symm

/-- Actual global intrinsic distance, beyond local coordinate or tangent preservation. -/
theorem forward_distance_le (x y : Ambient Γ) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) :=
      ThinPartAmbientMetric.bundle Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
    Manifold.riemannianEDist P (e x) (e y) ≤ Manifold.riemannianEDist P x y := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) :=
    ThinPartAmbientMetric.bundle Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
  apply le_of_forall_gt
  intro r hr
  obtain ⟨G,h0,h1,hG,hL,_,_⟩ := Manifold.exists_lt_locally_constant_of_riemannianEDist_lt hr zero_lt_one
  have hb := Manifold.riemannianEDist_le_pathELength (I := P) (γ := e ∘ G)
    (((forward_analytic Γ h pr e ep sm).of_le (by simp)).comp hG).contMDiffOn
    (congrArg e h0) (congrArg e h1) zero_le_one
  rw [forward_pathELength Γ h pr e ep sm hm G hG] at hb
  exact hb.trans_lt hL

theorem forward_distance (x y : Ambient Γ) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) :=
      ThinPartAmbientMetric.bundle Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
    Manifold.riemannianEDist P (e x) (e y) = Manifold.riemannianEDist P x y := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) :=
    ThinPartAmbientMetric.bundle Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
  apply le_antisymm (forward_distance_le Γ h pr e ep sm hm x y)
  apply le_of_forall_gt
  intro r hr
  obtain ⟨G,h0,h1,hG,hL,_,_⟩ := Manifold.exists_lt_locally_constant_of_riemannianEDist_lt hr zero_lt_one
  have hx : (e.symm ∘ G) 0 = x := by change e.symm (G 0) = x; rw [h0,Homeomorph.symm_apply_apply]
  have hy : (e.symm ∘ G) 1 = y := by change e.symm (G 1) = y; rw [h1,Homeomorph.symm_apply_apply]
  have hb := Manifold.riemannianEDist_le_pathELength (I := P) (γ := e.symm ∘ G)
    (((inverse_analytic Γ h pr e ep sm).of_le (by simp)).comp hG).contMDiffOn hx hy zero_le_one
  rw [inverse_pathELength Γ h pr e ep sm hm G hG] at hb
  exact hb.trans_lt hL

/-- The original source's Riemannian distance field identifies its installed metric as well. -/
theorem source_isometry [IsRiemannianManifold P M] :
    letI := ThinPartAmbientLengthMetric.emetric Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
    Isometry e := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) :=
    ThinPartAmbientMetric.bundle Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
  letI := ThinPartAmbientLengthMetric.emetric Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
  intro x y
  change edist (e x) (e y) = Manifold.riemannianEDist P x y
  rw [IsRiemannianManifold.out (I := P) (M := M)]
  exact forward_distance Γ h pr e ep sm hm x y

end Metric
end

/-- The actual faithful deck-image homeomorphism is upgraded, with the original source atlas retained. -/
def constructed_source_diffeomorph {M : Type*} [PseudoEMetricSpace M] [ChartedSpace Plane M] [IsManifold P ω M]
    (pr : ℍ → M) (hp : ∀ z, ∀ᶠ w in 𝓝 z, edist (pr z) (pr w) = edist z w)
    (cov : IsCoveringMap pr) (surj : Function.Surjective pr) (sm : IsLocalDiffeomorph C P ω pr) :
    let Γ := ThinPartDeckMetric.nativeGroup pr hp
    let h := ThinPartDeckMetric.native_localDisjoint pr hp cov surj
    letI := chartedSpace Γ h
    Diffeomorph P P (Ambient Γ) M ω :=
  sourceDiffeomorph _ _ pr (ThinPartDeckMetric.nativeSourceHomeomorph pr hp cov surj)
    (ThinPartDeckMetric.nativeSourceHomeomorph_projection pr hp cov surj) sm

/-- The actual full deck-source homeomorphism preserves the supplied original metric. -/
theorem constructed_source_isometry {M : Type*} [PseudoEMetricSpace M] [ChartedSpace Plane M]
    [IsManifold P ω M] [RiemannianBundle (fun x : M => TangentSpace P x)] [IsRiemannianManifold P M]
    (pr : ℍ → M) (hp : ∀ z, ∀ᶠ w in 𝓝 z, edist (pr z) (pr w) = edist z w)
    (cov : IsCoveringMap pr) (surj : Function.Surjective pr) (sm : IsLocalDiffeomorph C P ω pr)
    (hm : ∀ (z : ℍ) (v u : TangentSpace C z),
      @inner ℝ (TangentSpace P (pr z)) _ (mfderiv C P pr z v) (mfderiv C P pr z u) =
        upperMetric z (realTangent z v) (realTangent z u)) :
    let Γ := ThinPartDeckMetric.nativeGroup pr hp
    let h := ThinPartDeckMetric.native_localDisjoint pr hp cov surj
    letI := ThinPartAmbientLengthMetric.emetric Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
    Isometry (ThinPartDeckMetric.nativeSourceHomeomorph pr hp cov surj) :=
  source_isometry _ _ pr (ThinPartDeckMetric.nativeSourceHomeomorph pr hp cov surj)
    (ThinPartDeckMetric.nativeSourceHomeomorph_projection pr hp cov surj) sm hm

/-- A genuine cyclic source, with nonzero tangent data, exercises the original-atlas comparison. -/
theorem genuine_cyclic_source :
    let Γ := periodGroup 1
    let h := cyclic_localDisjoint 1
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
    letI := ThinPartAmbientLengthMetric.emetric Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
    ∃ d : Diffeomorph P P (Ambient Γ) (Ambient Γ) ω,
      (∀ q, d q = q) ∧
      mfderiv C P (ambientProjection Γ) UpperHalfPlane.I
        ((complexTangent UpperHalfPlane.I).symm 1) ≠ 0 := by
  dsimp only
  let Γ := periodGroup 1
  let h := cyclic_localDisjoint 1
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
  letI := ThinPartAmbientLengthMetric.emetric Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
  let d := sourceDiffeomorph Γ h (ambientProjection Γ) (Homeomorph.refl _) (fun _ => rfl)
    (projection_local_diffeomorph Γ h)
  refine ⟨d,fun _ => rfl,?_⟩
  exact genuine_cyclic_tangent 1

/-- A positive-length literal cyclic path exercises the original metric source comparison. -/
theorem genuine_cyclic_path :
    let Γ := periodGroup 1
    let h := cyclic_localDisjoint 1
    let ha := ThinPartIsometryAnalytic.groups_analytic Γ
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    letI := ThinPartAmbientLengthMetric.emetric Γ h ha
    ∃ G : ℝ → Ambient Γ, ContMDiff R P 1 G ∧
      Manifold.pathELength P G 0 1 = ENNReal.ofReal 1 ∧
      Manifold.pathELength P ((sourceDiffeomorph Γ h (ambientProjection Γ) (Homeomorph.refl _)
        (fun _ => rfl) (projection_local_diffeomorph Γ h)) ∘ G) 0 1 = ENNReal.ofReal 1 := by
  dsimp only
  let Γ := periodGroup 1
  let h := cyclic_localDisjoint 1
  let ha := ThinPartIsometryAnalytic.groups_analytic Γ
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  letI := ThinPartAmbientLengthMetric.emetric Γ h ha
  let F := ThinPartHyperbolicDistance.fermiPath 0 (0,0) (0,1)
  have hF : ContMDiff R C 1 F := (ThinPartHyperbolicDistance.fermiPath_analytic 0 (0,0) (0,1)).of_le (by simp)
  let G := ambientProjection Γ ∘ F
  have hG : ContMDiff R P 1 G := ((projection_analytic Γ h ha).of_le (by simp)).comp hF
  have hL : Manifold.pathELength P G 0 1 = ENNReal.ofReal 1 :=
    (ThinPartMinimizingAxis.ambient_projection_length Γ h ha F hF).trans
      ThinPartHyperbolicDistance.genuine_vertical_distance.1
  refine ⟨G,hG,hL,?_⟩
  have ht := forward_pathELength Γ h (ambientProjection Γ) (Homeomorph.refl _) (fun _ => rfl)
    (projection_local_diffeomorph Γ h)
    (fun z v u => ThinPartAmbientMetric.installed_projection_inner Γ h ha z v u) G hG
  exact ht.trans hL

end Bolza.ThinPartSmoothSource
