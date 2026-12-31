/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.ThinPartSourceH1
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
namespace Bolza.LocalMaximalitySourceNegativeCandidate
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

/-- Actual full-source H1 supplies the negative scalar L2 value and an actual Borel
indicator-gradient candidate with square energy. This does NOT yet assert its weak identity
or membership in the source H1 graph. -/
theorem negative_candidate (u : H) :
    ∃ f : M → ℝ, Measurable f ∧ f=ᵐ[μ] ThinPartSourceH1.value Γ h pr e ep sm hg A u ∧
    ∃ n : Lp ℝ 2 μ, (n : M → ℝ)=ᵐ[μ] (fun y => min (f y) 0) ∧
    ∃ V : M → Plane,
      (@Measurable M (TangentBundle P M) inferInstance (borel _)
        (fun y => (⟨y,V y⟩ : TangentBundle P M))) ∧
      Integrable (fun y => @norm (TangentSpace P y) _ (V y)^2) μ ∧
      V=(fun y => if f y<0 then ThinPartSourceH1.gradient Γ h pr e ep sm hg A u y else 0) := by
  classical
  let v := ThinPartSourceH1.value Γ h pr e ep sm hg A u
  have hv := Lp.aestronglyMeasurable v
  let f := hv.mk v
  have hf : Measurable f := hv.stronglyMeasurable_mk.measurable
  have hae : (v : M → ℝ)=ᵐ[μ] f := hv.ae_eq_mk
  have hmv : MemLp (v : M → ℝ) 2 μ := Lp.memLp v
  have hmf : MemLp f 2 μ := (memLp_congr_ae hae).mp hmv
  have hmn : MemLp (fun y => min (f y) 0) 2 μ :=
    ((LipschitzWith.id : LipschitzWith 1 (id : ℝ → ℝ)).min_const 0).comp_memLp (by simp) hmf
  let n := hmn.toLp (fun y => min (f y) 0)
  let G := ThinPartSourceH1.gradient Γ h pr e ep sm hg A u
  let V : M → Plane := fun y => if f y<0 then G y else 0
  have hset : MeasurableSet {y | f y<0} := measurableSet_lt hf measurable_const
  have hG := ThinPartSourceH1.gradient_spec Γ h pr e ep sm hg A u
  have hmV : @Measurable M (TangentBundle P M) inferInstance (borel _)
      (fun y => (⟨y,V y⟩ : TangentBundle P M)) := by
    letI : MeasurableSpace (TangentBundle P M) := borel _
    letI : BorelSpace (TangentBundle P M) := ⟨rfl⟩
    have hz : Measurable (fun y : M => (⟨y,0⟩ : TangentBundle P M)) :=
      (Bundle.Trivialization.continuous_zeroSection ℝ).measurable
    have hh : Measurable (fun y => if f y<0 then
        (⟨y,G y⟩ : TangentBundle P M) else (⟨y,0⟩ : TangentBundle P M)) :=
      hG.1.ite hset hz
    convert hh using 1
    funext y
    dsimp [V]
    split_ifs <;> rfl
  have hE : Integrable (fun y => @norm (TangentSpace P y) _ (V y)^2) μ := by
    have hi := hG.2.1.indicator hset
    convert hi using 1
    funext y
    dsimp [V]
    by_cases hy : f y<0
    · simp [hy,G]
    · simp [hy]
  exact ⟨f,hf,hae.symm,n,hmn.coeFn_toLp,V,hmV,hE,rfl⟩
end Bolza.LocalMaximalitySourceNegativeCandidate

run_cmd do
  for n in [``Bolza.LocalMaximalitySourceNegativeCandidate.negative_candidate] do
    let i ← Lean.getConstInfo n
    if i.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    if let some e := i.value? then
      if e.hasSorry then Lean.throwError m!"{n}: recovery in body"
