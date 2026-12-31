/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartMetricDivergence

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartMetricWeakForm
open Topology Bundle MeasureTheory
open scoped ContDiff Manifold Bundle UpperHalfPlane ENNReal
open ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts
local notation "P" => 𝓘(ℝ, Plane)
variable {M : Type*} [PseudoEMetricSpace M] [ChartedSpace Plane M] [IsManifold P ω M]
    [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun y : M => TangentSpace P y)]
    [IsContMDiffRiemannianBundle P 1 Plane (fun y : M => TangentSpace P y)]
variable (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (e : Ambient Γ ≃ₜ M)
local notation "μ" => ThinPartSourceVolume.metricVolume Γ h e

/-- Intrinsic metric weak gradient: every actual compact C1 field is tested against
its library Levi-Civita trace. The measure here remains the independently defined source Gram measure. -/
def IsWeakGradient (u : Lp ℝ 2 μ) (V : M → Plane) : Prop :=
  (@Measurable M (TangentBundle P M) inferInstance (borel _)
    (fun y => (⟨y,V y⟩ : TangentBundle P M))) ∧
  Integrable (fun y => @norm (TangentSpace P y) _ (V y)^2) μ ∧
  ∀ X : ThinPartSourceTests.TestField M,
    Integrable (fun y => u y * ThinPartMetricDivergence.divergence X.field y) μ ∧
    Integrable (fun y => @inner ℝ (TangentSpace P y) _ (V y) (X.field y)) μ ∧
    (∫ y, u y * ThinPartMetricDivergence.divergence X.field y ∂μ) =
      -(∫ y, @inner ℝ (TangentSpace P y) _ (V y) (X.field y) ∂μ)

/-- Entire intrinsic weak-form graph, quantified over all admissible scalar values and
all their actual weak gradients. No chosen H1 representation or operator occurs in this definition. -/
def Represents (x f : Lp ℝ 2 μ) : Prop := ∃ V, IsWeakGradient Γ h e x V ∧
  ∀ (v : Lp ℝ 2 μ) (W : M → Plane), IsWeakGradient Γ h e v W →
    (∫ y, @inner ℝ (TangentSpace P y) _ (V y) (W y) ∂μ) = inner ℝ f v

variable (pr : ℍ → M) (ep : ∀ z, e (ambientProjection Γ z) = pr z)
    (sm : IsLocalDiffeomorph 𝓘(ℝ,ℂ) P ω pr)
    (hg : ∀ (z : ℍ) (u v : TangentSpace 𝓘(ℝ,ℂ) z),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) P pr z u) (mfderiv 𝓘(ℝ,ℂ) P pr z v) =
        upperMetric z (ThinPartFermiCovering.realTangent z u) (ThinPartFermiCovering.realTangent z v))
include ep sm hg

/-- The two full weak-gradient definitions agree, by the derived metric divergence law. -/
theorem weakGradient_iff (u : Lp ℝ 2 μ) (V : M → Plane) :
    IsWeakGradient Γ h e u V ↔ ThinPartSourceH1.IsWeakGradient Γ h pr e u V := by
  constructor <;> rintro ⟨hm,hE,hw⟩ <;> refine ⟨hm,hE,?_⟩ <;> intro X
  · simpa only [ThinPartMetricDivergence.source_divergence Γ h pr e ep sm hg X.field X.regular] using hw X
  · simpa only [ThinPartMetricDivergence.source_divergence Γ h pr e ep sm hg X.field X.regular] using hw X

variable (A : ThinPartAmbientL2.Cover Γ h)
local notation "H" => ThinPartSourceH1.ScalarH1 Γ h pr e ep sm hg A
local notation "sv" => ThinPartSourceH1.value Γ h pr e ep sm hg A
local notation "sg" => ThinPartSourceH1.gradient Γ h pr e ep sm hg A

/-- Admission to the whole complete source H1 is exactly existence of an intrinsic metric weak gradient. -/
theorem domain_iff (u : Lp ℝ 2 μ) :
    u ∈ ThinPartSourceH1.valueDomain Γ h pr e ep sm hg A ↔ ∃ V, IsWeakGradient Γ h e u V := by
  rw [ThinPartSourceH1.mem_valueDomain_iff Γ h pr e ep sm hg A]
  exact exists_congr (fun V => (weakGradient_iff Γ h e pr ep sm hg u V).symm)

/-- Any actual intrinsic weak gradients give the original full Dirichlet pairing. -/
theorem pairing_eq (u v : H) (V W : M → Plane)
    (hV : IsWeakGradient Γ h e (sv u) V) (hW : IsWeakGradient Γ h e (sv v) W) :
    (∫ y, @inner ℝ (TangentSpace P y) _ (V y) (W y) ∂μ) =
      ThinPartSourceOperator.dirichlet Γ h pr e ep sm hg A u v := by
  apply integral_congr_ae
  filter_upwards [ThinPartSourceH1.field_unique Γ h pr e ep sm hg A u V
    ((weakGradient_iff Γ h e pr ep sm hg _ _).mp hV),
    ThinPartSourceH1.field_unique Γ h pr e ep sm hg A v W
    ((weakGradient_iff Γ h e pr ep sm hg _ _).mp hW)] with y hy hz
  rw [← hy,← hz]

/-- The entire intrinsic metric form graph equals the independently proved complete source form graph. -/
theorem represents_iff (x f : Lp ℝ 2 μ) :
    Represents Γ h e x f ↔ ThinPartSourceOperator.Represents Γ h pr e ep sm hg A x f := by
  constructor
  · rintro ⟨V,hV,hw⟩
    let u : H := ⟨x,(domain_iff Γ h e pr ep sm hg A x).mpr ⟨V,hV⟩⟩
    refine ⟨u,rfl,?_⟩
    intro v
    have hv : IsWeakGradient Γ h e (sv v) (sg v) :=
      (weakGradient_iff Γ h e pr ep sm hg _ _).mpr (ThinPartSourceH1.gradient_spec Γ h pr e ep sm hg A v)
    exact (pairing_eq Γ h e pr ep sm hg A u v V (sg v) hV hv).symm.trans (hw (sv v) (sg v) hv)
  · rintro ⟨u,hu,hw⟩
    have hU : IsWeakGradient Γ h e (sv u) (sg u) :=
      (weakGradient_iff Γ h e pr ep sm hg _ _).mpr (ThinPartSourceH1.gradient_spec Γ h pr e ep sm hg A u)
    refine ⟨sg u,hu ▸ hU,?_⟩
    intro v W hW
    let w : H := ⟨v,(domain_iff Γ h e pr ep sm hg A v).mpr ⟨W,hW⟩⟩
    exact (pairing_eq Γ h e pr ep sm hg A u w (sg u) W hU hW).trans (hw w)

/-- Full operator-domain and value identification with the connection-trace weak form.
This includes every H1 test and every weak-gradient representative, not merely smooth tests. -/
theorem operator_graph_iff (x f : Lp ℝ 2 μ) :
    (∃ hx : x ∈ ThinPartSourceOperator.operatorDomain Γ h pr e ep sm hg A,
      ThinPartSourceOperator.laplace Γ h pr e ep sm hg A ⟨x,hx⟩ = f) ↔
        Represents Γ h e x f := by
  rw [ThinPartSourceOperator.operator_graph_iff Γ h pr e ep sm hg A]
  exact (represents_iff Γ h e pr ep sm hg A x f).symm
end Bolza.ThinPartMetricWeakForm
