/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.LocalMaximalityNegativeFlux
public import Bolza.LocalMaximalitySourceNegativeCandidate
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace Bolza.LocalMaximalitySourceNegativeH1
open Topology Set Filter MeasureTheory Bundle
open scoped UpperHalfPlane ContDiff Manifold ENNReal
open ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts
local notation "P" => 𝓘(ℝ,Plane)
local notation "C" => 𝓘(ℝ,ℂ)
variable {M : Type*} [PseudoEMetricSpace M] [ChartedSpace Plane M] [IsManifold P ω M]
  [MeasurableSpace M] [BorelSpace M] [RiemannianBundle (fun y : M => TangentSpace P y)]
  (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (pr : ℍ → M) (e : Ambient Γ ≃ₜ M)
  (ep : ∀ z,e (ambientProjection Γ z)=pr z) (sm : IsLocalDiffeomorph C P ω pr)
  (hg : ∀ (z : ℍ) (u v : TangentSpace C z),inner ℝ (mfderiv C P pr z u) (mfderiv C P pr z v)=
    upperMetric z (ThinPartFermiCovering.realTangent z u) (ThinPartFermiCovering.realTangent z v))
  (A : ThinPartAmbientL2.Cover Γ h)
local notation "ha" => ThinPartIsometryAnalytic.groups_analytic Γ
local notation "H" => ThinPartSourceH1.ScalarH1 Γ h pr e ep sm hg A


local notation "μ" => ThinPartSourceVolume.metricVolume Γ h e


local notation "U" => ThinPartSourceH1.h1Equiv Γ h pr e ep sm hg A
local notation "L" => ThinPartSourceVolume.scalarL2Equiv Γ h pr e ep sm hg
local notation "sv" => ThinPartSourceH1.value Γ h pr e ep sm hg A
local notation "G" => ThinPartSourceH1.gradient Γ h pr e ep sm hg A
local notation "ν" => ThinPartAmbientVolume.metricVolume Γ h

/-- The actual negative part belongs to the SAME full source H1 graph, and its
chosen gradient has the own-measure indicator law. No negative weak identity,
gradient correctness, core or operator-domain premise is supplied. -/
theorem negative_admission (u : H) :
    ∃ v : H,(sv v : M → ℝ)=ᵐ[μ] (fun y => min (sv u y) 0) ∧
      ∀ᵐ y ∂μ,G v y=(if sv u y<0 then G u y else 0) := by
  classical
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  obtain ⟨f,hf,hfu,n,hn,V,hB,hE,hV⟩ :=
    LocalMaximalitySourceNegativeCandidate.negative_candidate Γ h pr e ep sm hg A u
  let fN : Ambient Γ → ℝ := fun q => f (e q)
  have hfN : Measurable fN := hf.comp e.continuous.measurable
  have hfuN : fN=ᵐ[ν] ThinPartAmbientScalarH1.value A ha (U u) := by
    have he := (ThinPartSourceVolume.measurePreserving Γ h pr e ep sm hg).quasiMeasurePreserving.ae hfu
    filter_upwards [he,ThinPartSourceVolume.scalarPull_ae Γ h pr e ep sm hg (sv u)] with q hq hL
    change f (e q)=L (sv u) q
    change L (sv u) q=sv u (e q) at hL
    exact hq.trans hL.symm
  have hnN : ((L n : ThinPartAmbientWeakGraph.Scalar Γ h) : Ambient Γ → ℝ)=ᵐ[ν]
      (fun q => min (fN q) 0) := by
    have he := (ThinPartSourceVolume.measurePreserving Γ h pr e ep sm hg).quasiMeasurePreserving.ae hn
    filter_upwards [he,ThinPartSourceVolume.scalarPull_ae Γ h pr e ep sm hg n] with q hq hL
    change L n q=n (e q) at hL
    exact hL.trans hq
  let VN : Ambient Γ → Plane := fun q => if fN q<0 then
    ThinPartAmbientScalarH1.gradient A ha (U u) q else 0
  have hwN := LocalMaximalityNegativeFlux.native_negative_weak Γ h ha A (U u) fN hfN hfuN (L n) hnN
  have hw := ThinPartSourceH1.weak_push Γ h pr e ep sm hg (L n) VN hwN
  have hpush : ThinPartSourceTests.pushforward Γ h e VN=V := by
    funext y
    rw [hV]
    rw [ThinPartSourceTests.pushforward_formula Γ h pr e ep sm]
    dsimp only [VN,fN]
    simp only [e.apply_symm_apply]
    by_cases hy : f y<0
    · simp only [if_pos hy]
      change mfderiv P P e (e.symm y) (ThinPartAmbientScalarH1.gradient A ha (U u) (e.symm y))=G u y
      exact (ThinPartSourceTests.pushforward_formula Γ h pr e ep sm
        (ThinPartAmbientScalarH1.gradient A ha (U u)) y).symm
    · simp only [if_neg hy,map_zero]
  rw [hpush,LinearIsometryEquiv.symm_apply_apply] at hw
  have hwG : ThinPartSourceH1.IsWeakGradient Γ h pr e n V := ⟨hB,hE,hw⟩
  have hm := (ThinPartSourceH1.mem_valueDomain_iff Γ h pr e ep sm hg A n).mpr ⟨V,hwG⟩
  let v : H := ⟨n,hm⟩
  have hgV := ThinPartSourceH1.field_unique Γ h pr e ep sm hg A v V hwG
  refine ⟨v,?_,?_⟩
  · filter_upwards [hn,hfu] with y hy hu
    change n y=min (sv u y) 0
    rw [hy,hu]
  · filter_upwards [hgV,hfu] with y hy hu
    rw [hy,hV]
    simp only [hu]
end Bolza.LocalMaximalitySourceNegativeH1
run_cmd do
  let i ← Lean.getConstInfo ``Bolza.LocalMaximalitySourceNegativeH1.negative_admission
  if i.type.hasSorry then Lean.throwError "recovery in type"
  if let some e := i.value? then
    if e.hasSorry then Lean.throwError "recovery in body"
