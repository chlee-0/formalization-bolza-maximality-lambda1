/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.HOddPullback
import Bolza.KYBall.Reference
import Bolza.SpectralTrace.EigenRegularityNative

/-! Form invariance and the full weak eigen-equation under antipodal pullback. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.HOddForms

open Bundle GluedCurve MeasureTheory
open scoped ContDiff ENNReal InnerProductSpace Manifold UpperHalfPlane
open BolzaSpectralInput (eigenspace lambdaB)
open HOddPullback (L2 pullback pullback_ae)
open SpectralTrace.EigenRegularityNative (eigenspaceAt eigenspace_weak)

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

variable (G : WPNativeBolzaEvaluation.Geometry)
  (A : ThinPartAmbientL2.Cover G.group G.disjoint)

local notation "gR" => LocalMaximalityModelMetric.bundle (gC := G.metric)
local notation "HG" => LocalMaximalityCurveDensityRegularity.cover_isometry
  G.metric G.projection G.localDiffeo G.pullback

theorem form_action :
    ∃ R : Reference.H1 G A →ₗ[ℝ] Reference.H1 G A,
      Function.Surjective R ∧
      (∀ u, Reference.value G A (R u) = pullback G A (Reference.value G A u)) ∧
      (∀ u v, Reference.energy G A (R u) (R v) = Reference.energy G A u v) ∧
      (∀ u v, Reference.mass G A (R u) (R v) = Reference.mass G A u v) := by
  letI := gR
  obtain ⟨R, _, hv, hD, hM, _, _, _, _, _, _, hsurj, _⟩ :=
    AntipodalFrame.antipodal_frame G A
  refine ⟨R, hsurj, fun u => ?_, hD, hM⟩
  exact Lp.ext ((hv u).trans (pullback_ae G A (Reference.value G A u)).symm)

private theorem energy_eq_dirichlet (u w : Reference.H1 G A) :
    letI := gR
    Reference.energy G A u w =
      ThinPartSourceOperator.dirichlet G.group G.disjoint G.projection G.quotient
        G.projection_eq G.localDiffeo HG A u w := by
  letI := gR
  letI := ThinPartSourceMetricRegularity.source_analytic_bundle G.projection G.localDiffeo HG
    (T3NativeWPCover.surjective G)
  letI : IsContMDiffRiemannianBundle 𝓘(ℝ, ThinPartFermi.Plane) 1 ThinPartFermi.Plane
      (fun p : Space => TangentSpace 𝓘(ℝ, ThinPartFermi.Plane) p) :=
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  rw [Reference.energy, LocalMaximalitySourceRayleigh.energy_apply]

private theorem weak_iff (x : L2 G) (e : ℝ) :
    x ∈ eigenspaceAt G A e ↔ ∃ u : Reference.H1 G A, Reference.value G A u = x ∧
      ∀ w : Reference.H1 G A,
        Reference.energy G A u w = e * inner ℝ x (Reference.value G A w) := by
  letI := gR
  constructor
  · intro hx
    obtain ⟨u, hu, hw⟩ := eigenspace_weak G A hx
    refine ⟨u, hu, fun w => ?_⟩
    rw [energy_eq_dirichlet]
    exact hw w
  · rintro ⟨u, hu, hw⟩
    apply (ThinPartSourceOperator.eigenspace_iff G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo HG A e x).mpr
    apply (ThinPartSourceOperator.operator_graph_iff G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo HG A x (e • x)).mpr
    refine ⟨u, hu, fun w => ?_⟩
    rw [← energy_eq_dirichlet G A u w, real_inner_smul_left]
    exact hw w

theorem pullback_mem_eigenspace {e : ℝ} {x : L2 G} (hx : x ∈ eigenspaceAt G A e) :
    pullback G A x ∈ eigenspaceAt G A e := by
  obtain ⟨R, hsurj, hv, hD, _⟩ := form_action G A
  obtain ⟨u, hu, hweak⟩ := (weak_iff G A x e).mp hx
  refine (weak_iff G A _ e).mpr ⟨R u, (hv u).trans (congrArg (pullback G A) hu), ?_⟩
  intro w
  obtain ⟨v, rfl⟩ := hsurj w
  rw [hD, hv, HOddPullback.pullback_inner, hweak]

theorem pullback_first_onto :
    Set.MapsTo (pullback G A) (eigenspace G A : Set (L2 G)) (eigenspace G A) ∧
    Set.SurjOn (pullback G A) (eigenspace G A : Set (L2 G)) (eigenspace G A) := by
  have hmem {v : L2 G} (hv : v ∈ eigenspace G A) : pullback G A v ∈ eigenspace G A :=
    pullback_mem_eigenspace G A (e := lambdaB G A) hv
  constructor
  · intro v hv
    exact hmem hv
  intro v hv
  let P := pullback G A
  refine ⟨P (P (P v)), hmem (hmem (hmem hv)), ?_⟩
  apply Lp.ext
  have hA := HOddPullback.preserving G A
  have e₁ := pullback_ae G A (P (P (P v)))
  have e₂ := hA.quasiMeasurePreserving.ae_eq_comp (pullback_ae G A (P (P v)))
  have e₃ := (hA.comp hA).quasiMeasurePreserving.ae_eq_comp (pullback_ae G A (P v))
  have e₄ := (hA.comp (hA.comp hA)).quasiMeasurePreserving.ae_eq_comp (pullback_ae G A v)
  filter_upwards [e₁, e₂, e₃, e₄] with p h₁ h₂ h₃ h₄
  simp only [Function.comp_apply] at h₂ h₃ h₄
  exact h₁.trans (h₂.trans (h₃.trans (h₄.trans
    (congrArg (fun q : Space => v q) (Antipodal.fourth p)))))

end Bolza.KYBall.HOddForms
