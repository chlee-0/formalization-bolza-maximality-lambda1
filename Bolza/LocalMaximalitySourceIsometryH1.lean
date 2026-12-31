/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.LocalMaximalitySourceIsometryPush
public import Bolza.LocalMaximalitySourceRayleigh

/-! The H1 action of a source isometry (step 3 of the H1 action R).

Context of `LocalMaximalitySourceRayleigh`: the actual source manifold M, metric volume μ,
the actual source H1 space `ThinPartSourceH1.ScalarH1` with value `sv` and selected
gradient `sg`, and the actual forms D0n (`energyForm`) and M0n (`massForm`).
φ : M ≃ₜ M is smooth with smooth inverse, preserves μ (`hmp`) and the metric (`hiso`).

* `tfield φ V p = dφ⁻¹_{φ p} (V (φ p))`: the transported field.
* `tfield_measurable`: a Borel tangent-bundle section stays Borel (it is
  `tangentMap φ⁻¹ ∘ (V ∘ φ)`, and the tangent map of a smooth map is continuous).
* `tfield_inner`: `⟪tfield V p, tfield W p⟫ = ⟪V (φ p), W (φ p)⟫` (from `hiso`, `fwd_chain`).
* `transport_gradient`: `IsWeakGradient u V` gives
  `IsWeakGradient (u ∘ φ) (tfield φ V)` with all three parts: Borel section, square energy
  (change of variables) and the full weak identity (`weak_transport_iso`).
* `action`: the linear map `u ↦ u ∘ φ` on the actual source H1 (`Lp.compMeasurePreservingₗ`
  with the domain proof from `transport_gradient`). `action_value`, `action_gradient`
  (`sg (action u) = tfield φ (sg u)` μ-a.e., by `field_unique`).
* `action_mass`, `action_energy`: M0n and D0n invariance.
* `action_right_inverse`, `action_surjective`: with an inverse ψ of the same kind
  (`ψ (φ p) = p`), `action φ (action ψ u) = u`, so `action φ` is surjective.

Conditional on the four hypotheses on φ (smooth, smooth inverse, μ-preserving, metric
preserving). The actual generators, the covector law in the `FormPullback.Change` form and
the Beltrami actions are not treated. No character frame, family, WP or radius follows. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Bolza.LocalMaximalitySourceIsometryH1
open Topology Set Filter MeasureTheory Bundle
open scoped UpperHalfPlane ContDiff Manifold ENNReal InnerProductSpace
open ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts
local notation "P" => 𝓘(ℝ, Plane)
variable {M : Type*} [PseudoEMetricSpace M] [ChartedSpace Plane M] [IsManifold P ω M]
    [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    [RiemannianBundle (fun y : M => TangentSpace P y)]

section Field

/-- The transported field `dφ⁻¹_{φ p} (V (φ p))`. -/
def tfield (φ : M ≃ₜ M) (V : M → Plane) : M → Plane :=
  fun p => mfderiv P P φ.symm (φ p) (V (φ p))

/-- A Borel tangent-bundle section stays Borel under transport. -/
theorem tfield_measurable (φ : M ≃ₜ M) (hφs : ContMDiff P P ∞ φ.symm) (V : M → Plane) :
    @Measurable M (TangentBundle P M) inferInstance (borel _)
      (fun y => (⟨y, V y⟩ : TangentBundle P M)) →
    @Measurable M (TangentBundle P M) inferInstance (borel _)
      (fun p => (⟨p, tfield φ V p⟩ : TangentBundle P M)) := by
  letI : MeasurableSpace (TangentBundle P M) := borel _
  letI : BorelSpace (TangentBundle P M) := ⟨rfl⟩
  intro hV
  have hm := (hφs.continuous_tangentMap (by simp)).measurable.comp
    (hV.comp φ.continuous.measurable)
  have he : (fun p => (⟨p, tfield φ V p⟩ : TangentBundle P M)) =
      fun p => tangentMap P P φ.symm (⟨φ p, V (φ p)⟩ : TangentBundle P M) := by
    funext p
    change (⟨p, tfield φ V p⟩ : TangentBundle P M) =
      ⟨φ.symm (φ p), mfderiv P P φ.symm (φ p) (V (φ p))⟩
    rw [φ.symm_apply_apply]
    rfl
  rw [he]
  exact hm

/-- The metric pairing of transported fields. -/
theorem tfield_inner (φ : M ≃ₜ M) (hφ : ContMDiff P P ∞ φ) (hφs : ContMDiff P P ∞ φ.symm)
    (hiso : ∀ p (v w : TangentSpace P p),
      @inner ℝ (TangentSpace P (φ p)) _ (mfderiv P P φ p v) (mfderiv P P φ p w) =
        @inner ℝ (TangentSpace P p) _ v w)
    (V W : M → Plane) (p : M) :
    @inner ℝ (TangentSpace P p) _ (tfield φ V p) (tfield φ W p) =
      @inner ℝ (TangentSpace P (φ p)) _ (V (φ p)) (W (φ p)) := by
  have h := hiso p (tfield φ V p) (tfield φ W p)
  have hV : mfderiv P P φ p (tfield φ V p) = V (φ p) :=
    LocalMaximalitySourceIsometryAction.fwd_chain φ hφ hφs p (V (φ p))
  have hW : mfderiv P P φ p (tfield φ W p) = W (φ p) :=
    LocalMaximalitySourceIsometryAction.fwd_chain φ hφ hφs p (W (φ p))
  rw [hV, hW] at h
  exact h.symm

theorem tfield_sq (φ : M ≃ₜ M) (hφ : ContMDiff P P ∞ φ) (hφs : ContMDiff P P ∞ φ.symm)
    (hiso : ∀ p (v w : TangentSpace P p),
      @inner ℝ (TangentSpace P (φ p)) _ (mfderiv P P φ p v) (mfderiv P P φ p w) =
        @inner ℝ (TangentSpace P p) _ v w)
    (V : M → Plane) (p : M) :
    @norm (TangentSpace P p) _ (tfield φ V p) ^ 2 =
      @norm (TangentSpace P (φ p)) _ (V (φ p)) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  exact tfield_inner φ hφ hφs hiso V V p

end Field

variable [IsContMDiffRiemannianBundle P 1 Plane (fun y : M => TangentSpace P y)]
variable (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (pr : ℍ → M) (e : Ambient Γ ≃ₜ M)
    (ep : ∀ z, e (ambientProjection Γ z) = pr z)
    (sm : IsLocalDiffeomorph 𝓘(ℝ,ℂ) P ω pr)
    (hg : ∀ (z : ℍ) (v u : TangentSpace 𝓘(ℝ,ℂ) z),
      @inner ℝ (TangentSpace P (pr z)) _ (mfderiv 𝓘(ℝ,ℂ) P pr z v) (mfderiv 𝓘(ℝ,ℂ) P pr z u) =
        upperMetric z (ThinPartFermiCovering.realTangent z v) (ThinPartFermiCovering.realTangent z u))
    (A : ThinPartAmbientL2.Cover Γ h)
local notation "μ" => ThinPartSourceVolume.metricVolume Γ h e
local notation "H" => ThinPartSourceH1.ScalarH1 Γ h pr e ep sm hg A
local notation "sv" => ThinPartSourceH1.value Γ h pr e ep sm hg A
local notation "sg" => ThinPartSourceH1.gradient Γ h pr e ep sm hg A
local notation "D0n" => LocalMaximalitySourceRayleigh.energyForm Γ h pr e ep sm hg A
local notation "M0n" => LocalMaximalitySourceRayleigh.massForm Γ h pr e ep sm hg A

include ep sm hg in
/-- Weak gradients transport along a smooth measure- and metric-preserving source map. -/
theorem transport_gradient (φ : M ≃ₜ M) (hφ : ContMDiff P P ∞ φ)
    (hφs : ContMDiff P P ∞ φ.symm) (hmp : MeasurePreserving (φ : M → M) μ μ)
    (hiso : ∀ p (v w : TangentSpace P p),
      @inner ℝ (TangentSpace P (φ p)) _ (mfderiv P P φ p v) (mfderiv P P φ p w) =
        @inner ℝ (TangentSpace P p) _ v w)
    (u : Lp ℝ 2 μ) (V : M → Plane) (hV : ThinPartSourceH1.IsWeakGradient Γ h pr e u V) :
    ThinPartSourceH1.IsWeakGradient Γ h pr e (Lp.compMeasurePreserving (φ : M → M) hmp u)
      (tfield φ V) := by
  refine ⟨tfield_measurable φ hφs V hV.1, ?_, ?_⟩
  · have hfun : (fun p => @norm (TangentSpace P p) _ (tfield φ V p) ^ 2) =
        (fun y => @norm (TangentSpace P y) _ (V y) ^ 2) ∘ φ := by
      funext p
      exact tfield_sq φ hφ hφs hiso V p
    rw [hfun]
    exact (hmp.integrable_comp_emb φ.measurableEmbedding).mpr hV.2.1
  · exact LocalMaximalitySourceIsometryPush.weak_transport_iso Γ h pr e ep sm hg φ hφ hφs hmp
      hiso u _ (Lp.coeFn_compMeasurePreserving u hmp) V hV.2.2

/-- The H1 action `u ↦ u ∘ φ` on the actual source H1 space. -/
def action (φ : M ≃ₜ M) (hφ : ContMDiff P P ∞ φ) (hφs : ContMDiff P P ∞ φ.symm)
    (hmp : MeasurePreserving (φ : M → M) μ μ)
    (hiso : ∀ p (v w : TangentSpace P p),
      @inner ℝ (TangentSpace P (φ p)) _ (mfderiv P P φ p v) (mfderiv P P φ p w) =
        @inner ℝ (TangentSpace P p) _ v w) : H →ₗ[ℝ] H :=
  LinearMap.codRestrict (ThinPartSourceH1.valueDomain Γ h pr e ep sm hg A)
    ((Lp.compMeasurePreservingₗ ℝ (φ : M → M) hmp).comp
      (ThinPartSourceH1.valueDomain Γ h pr e ep sm hg A).subtype)
    (fun u => (ThinPartSourceH1.mem_valueDomain_iff Γ h pr e ep sm hg A _).mpr
      ⟨_, transport_gradient Γ h pr e ep sm hg φ hφ hφs hmp hiso _ _
        (ThinPartSourceH1.gradient_spec Γ h pr e ep sm hg A u)⟩)

section Action

theorem action_value (φ : M ≃ₜ M) (hφ : ContMDiff P P ∞ φ)
    (hφs : ContMDiff P P ∞ φ.symm) (hmp : MeasurePreserving (φ : M → M) μ μ)
    (hiso : ∀ p (v w : TangentSpace P p),
      @inner ℝ (TangentSpace P (φ p)) _ (mfderiv P P φ p v) (mfderiv P P φ p w) =
        @inner ℝ (TangentSpace P p) _ v w) (u : H) :
    sv (action Γ h pr e ep sm hg A φ hφ hφs hmp hiso u) = Lp.compMeasurePreserving (φ : M → M) hmp (sv u) := by
  unfold ThinPartSourceH1.value action
  erw [LinearMap.codRestrict_apply, LinearMap.comp_apply, Submodule.coe_subtype,
    Lp.compMeasurePreservingₗ_apply]

theorem action_gradient (φ : M ≃ₜ M) (hφ : ContMDiff P P ∞ φ)
    (hφs : ContMDiff P P ∞ φ.symm) (hmp : MeasurePreserving (φ : M → M) μ μ)
    (hiso : ∀ p (v w : TangentSpace P p),
      @inner ℝ (TangentSpace P (φ p)) _ (mfderiv P P φ p v) (mfderiv P P φ p w) =
        @inner ℝ (TangentSpace P p) _ v w) (u : H) :
    ∀ᵐ y ∂μ, sg (action Γ h pr e ep sm hg A φ hφ hφs hmp hiso u) y = tfield φ (sg u) y := by
  have hV := transport_gradient Γ h pr e ep sm hg φ hφ hφs hmp hiso _ _
    (ThinPartSourceH1.gradient_spec Γ h pr e ep sm hg A u)
  rw [← action_value Γ h pr e ep sm hg A φ hφ hφs hmp hiso u] at hV
  exact ThinPartSourceH1.field_unique Γ h pr e ep sm hg A _ _ hV

theorem action_mass (φ : M ≃ₜ M) (hφ : ContMDiff P P ∞ φ)
    (hφs : ContMDiff P P ∞ φ.symm) (hmp : MeasurePreserving (φ : M → M) μ μ)
    (hiso : ∀ p (v w : TangentSpace P p),
      @inner ℝ (TangentSpace P (φ p)) _ (mfderiv P P φ p v) (mfderiv P P φ p w) =
        @inner ℝ (TangentSpace P p) _ v w) (u v : H) :
    M0n (action Γ h pr e ep sm hg A φ hφ hφs hmp hiso u) (action Γ h pr e ep sm hg A φ hφ hφs hmp hiso v) = M0n u v := by
  show inner ℝ (sv (action Γ h pr e ep sm hg A φ hφ hφs hmp hiso u)) (sv (action Γ h pr e ep sm hg A φ hφ hφs hmp hiso v)) = inner ℝ (sv u) (sv v)
  rw [action_value Γ h pr e ep sm hg A φ hφ hφs hmp hiso u,
    action_value Γ h pr e ep sm hg A φ hφ hφs hmp hiso v]
  have key := (Lp.compMeasurePreservingₗᵢ ℝ (φ : M → M) hmp).inner_map_map (sv u) (sv v)
  first
    | exact key
    | (simp only [Lp.compMeasurePreservingₗᵢ_apply, Lp.compMeasurePreservingₗ_apply] at key
       exact key)
    | simpa using key

theorem action_energy (φ : M ≃ₜ M) (hφ : ContMDiff P P ∞ φ)
    (hφs : ContMDiff P P ∞ φ.symm) (hmp : MeasurePreserving (φ : M → M) μ μ)
    (hiso : ∀ p (v w : TangentSpace P p),
      @inner ℝ (TangentSpace P (φ p)) _ (mfderiv P P φ p v) (mfderiv P P φ p w) =
        @inner ℝ (TangentSpace P p) _ v w) (u v : H) :
    D0n (action Γ h pr e ep sm hg A φ hφ hφs hmp hiso u) (action Γ h pr e ep sm hg A φ hφ hφs hmp hiso v) = D0n u v := by
  rw [LocalMaximalitySourceRayleigh.energy_apply, LocalMaximalitySourceRayleigh.energy_apply]
  unfold ThinPartSourceOperator.dirichlet
  have hu := action_gradient Γ h pr e ep sm hg A φ hφ hφs hmp hiso u
  have hv := action_gradient Γ h pr e ep sm hg A φ hφ hφs hmp hiso v
  calc (∫ y, @inner ℝ (TangentSpace P y) _ (sg (action Γ h pr e ep sm hg A φ hφ hφs hmp hiso u) y) (sg (action Γ h pr e ep sm hg A φ hφ hφs hmp hiso v) y) ∂μ)
      = ∫ y, @inner ℝ (TangentSpace P y) _ (tfield φ (sg u) y) (tfield φ (sg v) y) ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [hu, hv] with y h1 h2
        rw [h1, h2]
    _ = ∫ y, (fun q => @inner ℝ (TangentSpace P q) _ (sg u q) (sg v q)) (φ y) ∂μ := by
        congr 1
        funext y
        exact tfield_inner φ hφ hφs hiso (sg u) (sg v) y
    _ = ∫ q, @inner ℝ (TangentSpace P q) _ (sg u q) (sg v q) ∂μ :=
        hmp.integral_comp φ.measurableEmbedding
          (fun q => @inner ℝ (TangentSpace P q) _ (sg u q) (sg v q))

/-- An inverse map of the same kind is a right inverse of the action. -/
theorem action_right_inverse (φ : M ≃ₜ M) (hφ : ContMDiff P P ∞ φ)
    (hφs : ContMDiff P P ∞ φ.symm) (hmp : MeasurePreserving (φ : M → M) μ μ)
    (hiso : ∀ p (v w : TangentSpace P p),
      @inner ℝ (TangentSpace P (φ p)) _ (mfderiv P P φ p v) (mfderiv P P φ p w) =
        @inner ℝ (TangentSpace P p) _ v w) (ψ : M ≃ₜ M) (hψ : ContMDiff P P ∞ ψ)
    (hψs : ContMDiff P P ∞ ψ.symm) (hmpψ : MeasurePreserving (ψ : M → M) μ μ)
    (hisoψ : ∀ p (v w : TangentSpace P p),
      @inner ℝ (TangentSpace P (ψ p)) _ (mfderiv P P ψ p v) (mfderiv P P ψ p w) =
        @inner ℝ (TangentSpace P p) _ v w)
    (hinv : ∀ p, ψ (φ p) = p) (u : H) :
    action Γ h pr e ep sm hg A φ hφ hφs hmp hiso (action Γ h pr e ep sm hg A ψ hψ hψs hmpψ hisoψ u) = u := by
  have hval : sv (action Γ h pr e ep sm hg A φ hφ hφs hmp hiso (action Γ h pr e ep sm hg A ψ hψ hψs hmpψ hisoψ u)) = sv u := by
    rw [action_value Γ h pr e ep sm hg A φ hφ hφs hmp hiso,
      action_value Γ h pr e ep sm hg A ψ hψ hψs hmpψ hisoψ]
    apply Lp.ext
    have h1 := Lp.coeFn_compMeasurePreserving
      (Lp.compMeasurePreserving (ψ : M → M) hmpψ (sv u)) hmp
    have h2 := (Lp.coeFn_compMeasurePreserving (sv u) hmpψ).comp_tendsto
      hmp.quasiMeasurePreserving.tendsto_ae
    refine h1.trans (h2.trans (Filter.Eventually.of_forall fun y => ?_))
    simp [Function.comp, hinv]
  apply Subtype.ext
  first
    | exact hval
    | simpa [ThinPartSourceH1.value] using hval

theorem action_surjective (φ : M ≃ₜ M) (hφ : ContMDiff P P ∞ φ)
    (hφs : ContMDiff P P ∞ φ.symm) (hmp : MeasurePreserving (φ : M → M) μ μ)
    (hiso : ∀ p (v w : TangentSpace P p),
      @inner ℝ (TangentSpace P (φ p)) _ (mfderiv P P φ p v) (mfderiv P P φ p w) =
        @inner ℝ (TangentSpace P p) _ v w) (ψ : M ≃ₜ M) (hψ : ContMDiff P P ∞ ψ)
    (hψs : ContMDiff P P ∞ ψ.symm) (hmpψ : MeasurePreserving (ψ : M → M) μ μ)
    (hisoψ : ∀ p (v w : TangentSpace P p),
      @inner ℝ (TangentSpace P (ψ p)) _ (mfderiv P P ψ p v) (mfderiv P P ψ p w) =
        @inner ℝ (TangentSpace P p) _ v w)
    (hinv : ∀ p, ψ (φ p) = p) :
    Function.Surjective (action Γ h pr e ep sm hg A φ hφ hφs hmp hiso) := fun u =>
  ⟨action Γ h pr e ep sm hg A ψ hψ hψs hmpψ hisoψ u,
    action_right_inverse Γ h pr e ep sm hg A φ hφ hφs hmp hiso ψ hψ hψs hmpψ hisoψ hinv u⟩

end Action

end Bolza.LocalMaximalitySourceIsometryH1

run_cmd do
  for n in [``Bolza.LocalMaximalitySourceIsometryH1.tfield_measurable,
      ``Bolza.LocalMaximalitySourceIsometryH1.tfield_inner,
      ``Bolza.LocalMaximalitySourceIsometryH1.tfield_sq,
      ``Bolza.LocalMaximalitySourceIsometryH1.transport_gradient,
      ``Bolza.LocalMaximalitySourceIsometryH1.action,
      ``Bolza.LocalMaximalitySourceIsometryH1.action_value,
      ``Bolza.LocalMaximalitySourceIsometryH1.action_gradient,
      ``Bolza.LocalMaximalitySourceIsometryH1.action_mass,
      ``Bolza.LocalMaximalitySourceIsometryH1.action_energy,
      ``Bolza.LocalMaximalitySourceIsometryH1.action_right_inverse,
      ``Bolza.LocalMaximalitySourceIsometryH1.action_surjective] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

#print axioms Bolza.LocalMaximalitySourceIsometryH1.tfield_measurable
#print axioms Bolza.LocalMaximalitySourceIsometryH1.tfield_inner
#print axioms Bolza.LocalMaximalitySourceIsometryH1.tfield_sq
#print axioms Bolza.LocalMaximalitySourceIsometryH1.transport_gradient
#print axioms Bolza.LocalMaximalitySourceIsometryH1.action
#print axioms Bolza.LocalMaximalitySourceIsometryH1.action_value
#print axioms Bolza.LocalMaximalitySourceIsometryH1.action_gradient
#print axioms Bolza.LocalMaximalitySourceIsometryH1.action_mass
#print axioms Bolza.LocalMaximalitySourceIsometryH1.action_energy
#print axioms Bolza.LocalMaximalitySourceIsometryH1.action_right_inverse
#print axioms Bolza.LocalMaximalitySourceIsometryH1.action_surjective
