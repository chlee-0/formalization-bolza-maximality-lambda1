/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartVertexParity

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartNativeAreaThin
open Topology Set MeasureTheory Bundle
open scoped UpperHalfPlane MatrixGroups ContDiff Manifold Bundle
open ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts ThinPartIsometryAnalytic
open ThinPartUniformizingAction
local notation "P" => 𝓘(ℝ, Plane)
local notation "C" => 𝓘(ℝ, ℂ)

/-- The actual compact oriented native quotient supplies the four-pi Gram-area input. -/
theorem native_area_ge_four_pi (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)]
    (rep : ∀ g : Γ,∃ a : SL(2,ℝ),nativeSL2 a=(g : ℍ ≃ᵢ ℍ)) :
    4*Real.pi≤(ThinPartAmbientVolume.metricVolume Γ h).real univ :=
  ThinPartVertexParity.quotient_area_ge_four_pi Γ h rep UpperHalfPlane.I

/-- The canonical native thin bound now derives its actual area hypothesis from the supplied action. -/
theorem firstValue_thin (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)]
    (rep : ∀ g : Γ,∃ a : SL(2,ℝ),nativeSL2 a=(g : ℍ ≃ᵢ ℍ))
    (A : ThinPartAmbientL2.Cover Γ h)
    (hsys : ThinPartAmbientLengthMetric.rectifiableSystole Γ h (groups_analytic Γ)≤ENNReal.ofReal (31/20)) :
    letI := finite_volume Γ h (groups_analytic Γ)
    ThinPartAmbientEigenspaces.firstValue A (groups_analytic Γ)<3823719/1000000 :=
  ThinPartProjectiveThin.firstValue_thin_area_lower Γ h rep A hsys (native_area_ge_four_pi Γ h rep)

/-- The established canonical chart cover removes chart-admission choices from the native endpoint. -/
theorem canonical_firstValue_thin (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)]
    (rep : ∀ g : Γ,∃ a : SL(2,ℝ),nativeSL2 a=(g : ℍ ≃ᵢ ℍ))
    (hsys : ThinPartAmbientLengthMetric.rectifiableSystole Γ h (groups_analytic Γ)≤ENNReal.ofReal (31/20)) :
    letI := finite_volume Γ h (groups_analytic Γ)
    ThinPartAmbientEigenspaces.firstValue (ThinPartAmbientL2.canonicalCover Γ h)
      (groups_analytic Γ)<3823719/1000000 :=
  firstValue_thin Γ h rep _ hsys

section Original
variable {M : Type*} [PseudoEMetricSpace M] [ChartedSpace Plane M]
variable [IsManifold P ω M] [MeasurableSpace M] [BorelSpace M]
variable [RiemannianBundle (fun y : M => TangentSpace P y)] [IsRiemannianManifold P M] [CompactSpace M]

/-- The actual installed source Gram measure inherits the derived native area, without a genus-area premise. -/
theorem original_area_ge_four_pi (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    (rep : ∀ g : Γ,∃ a : SL(2,ℝ),nativeSL2 a=(g : ℍ ≃ᵢ ℍ))
    (pr : ℍ → M) (e : Ambient Γ ≃ₜ M) (ep : ∀ z,e (ambientProjection Γ z)=pr z)
    (sm : IsLocalDiffeomorph C P ω pr)
    (hg : ∀ (z : ℍ) (v u : TangentSpace C z),
      @inner ℝ (TangentSpace P (pr z)) _ (mfderiv C P pr z v) (mfderiv C P pr z u)=
        upperMetric z (ThinPartFermiCovering.realTangent z v) (ThinPartFermiCovering.realTangent z u)) :
    4*Real.pi≤(ThinPartSourceVolume.metricVolume (M := M) Γ h e).real univ := by
  letI : CompactSpace (Ambient Γ) := e.symm.compactSpace
  change 4*Real.pi≤((ThinPartSourceVolume.metricVolume (M := M) Γ h e) univ).toReal
  rw [ThinPartSourceVolume.total_volume (M := M) Γ h pr e ep sm hg]
  exact native_area_ge_four_pi Γ h rep

/-- The original-source canonical thin value needs only its supplied geometry and actual short systole. -/
theorem original_firstValue_thin (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    (rep : ∀ g : Γ,∃ a : SL(2,ℝ),nativeSL2 a=(g : ℍ ≃ᵢ ℍ))
    (pr : ℍ → M) (e : Ambient Γ ≃ₜ M) (ep : ∀ z,e (ambientProjection Γ z)=pr z)
    (sm : IsLocalDiffeomorph C P ω pr)
    (hg : ∀ (z : ℍ) (v u : TangentSpace C z),
      @inner ℝ (TangentSpace P (pr z)) _ (mfderiv C P pr z v) (mfderiv C P pr z u)=
        upperMetric z (ThinPartFermiCovering.realTangent z v) (ThinPartFermiCovering.realTangent z u))
    (A : ThinPartAmbientL2.Cover Γ h)
    (hsys : ThinPartSourceThin.rectifiableSystole M≤ENNReal.ofReal (31/20)) :
    ThinPartSourceThin.firstValue (M := M) Γ h e A<3823719/1000000 :=
  ThinPartProjectiveThin.original_firstValue_thin_area_lower Γ h rep pr e ep sm hg A hsys
    (original_area_ge_four_pi Γ h rep pr e ep sm hg)

/-- Actual original orientation and an analytic-isometric surjective H-cover derive both
representatives and area, then the canonical whole-source thin bound. -/
theorem oriented_source_firstValue_thin (pr : ℍ → M) (sm : IsLocalDiffeomorph C P ω pr)
    (hg : ∀ (z : ℍ) (v u : TangentSpace C z),
      @inner ℝ (TangentSpace P (pr z)) _ (mfderiv C P pr z v) (mfderiv C P pr z u)=
        upperMetric z (ThinPartFermiCovering.realTangent z v) (ThinPartFermiCovering.realTangent z u))
    (cov : IsCoveringMap pr) (surj : Function.Surjective pr)
    (Ω : ∀ x : M,TangentSpace P x →ₗ[ℝ] TangentSpace P x →ₗ[ℝ] ℝ)
    (hc : Continuous (ThinPartSourceOrientation.formEvaluation Ω))
    (halt : ∀ x v,Ω x v v=0) (hn : ∀ x,Ω x≠0)
    (A : ThinPartAmbientL2.Cover (ThinPartAnalyticDeck.nativeGroup pr sm hg)
      (ThinPartAnalyticDeck.native_localDisjoint pr sm hg cov surj))
    (hsys : ThinPartSourceThin.rectifiableSystole M≤ENNReal.ofReal (31/20)) :
    ThinPartSourceThin.firstValue (M := M) (ThinPartAnalyticDeck.nativeGroup pr sm hg)
      (ThinPartAnalyticDeck.native_localDisjoint pr sm hg cov surj)
      (ThinPartAnalyticDeck.sourceHomeomorph pr sm hg cov surj) A<3823719/1000000 :=
  original_firstValue_thin (ThinPartAnalyticDeck.nativeGroup pr sm hg)
    (ThinPartAnalyticDeck.native_localDisjoint pr sm hg cov surj)
    (ThinPartNativeClassification.source_elementwise_SL2 pr sm hg Ω hc halt hn)
    pr (ThinPartAnalyticDeck.sourceHomeomorph pr sm hg cov surj)
    (ThinPartAnalyticDeck.sourceHomeomorph_projection pr sm hg cov surj) sm hg A hsys

end Original
end Bolza.ThinPartNativeAreaThin
