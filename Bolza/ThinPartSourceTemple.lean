/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartTemple

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartSourceTemple
open Topology Set MeasureTheory Bundle
open scoped ContDiff Manifold Bundle UpperHalfPlane ENNReal InnerProductSpace MatrixGroups
open ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts
local notation "P" => 𝓘(ℝ, Plane)
variable {M : Type*} [PseudoEMetricSpace M] [ChartedSpace Plane M] [IsManifold P ω M]
    [MeasurableSpace M] [BorelSpace M] [RiemannianBundle (fun y : M => TangentSpace P y)] [CompactSpace M]
variable (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (pr : ℍ → M) (e : Ambient Γ ≃ₜ M)
    (ep : ∀ z, e (ambientProjection Γ z) = pr z) (sm : IsLocalDiffeomorph 𝓘(ℝ,ℂ) P ω pr)
    (hg : ∀ (z : ℍ) (v u : TangentSpace 𝓘(ℝ,ℂ) z),
      @inner ℝ (TangentSpace P (pr z)) _ (mfderiv 𝓘(ℝ,ℂ) P pr z v) (mfderiv 𝓘(ℝ,ℂ) P pr z u) =
        upperMetric z (ThinPartFermiCovering.realTangent z v) (ThinPartFermiCovering.realTangent z u))
variable (A : ThinPartAmbientL2.Cover Γ h)
local notation "μ" => ThinPartSourceVolume.metricVolume Γ h e
local notation "T" => ThinPartSourceOperator.laplace Γ h pr e ep sm hg A
local notation "F" => ThinPartSourceThin.firstValue Γ h e A
local notation "E" => ThinPartSourceOperator.eigenspace Γ h pr e ep sm hg A F
include h ep sm hg

/-- The actual compact source firstValue bounds every mean-zero stronger-domain Rayleigh energy. -/
theorem firstValue_domain_bound (x : (T).domain) (hx : (∫ y,(x : Lp ℝ 2 μ) y ∂μ)=0) :
    F*‖(x : Lp ℝ 2 μ)‖^2 ≤ ⟪T x,(x : Lp ℝ 2 μ)⟫_ℝ := by
  have hh := ThinPartSourceThin.firstValue_bound Γ h pr e ep sm hg A
    (ThinPartSourceOperator.h1Lift Γ h pr e ep sm hg A x)
    (by rw [ThinPartSourceOperator.h1Lift_value]; exact hx)
  rwa [ThinPartSourceOperator.laplace_weak,ThinPartSourceOperator.h1Lift_value] at hh

/-- Actual source Temple bound. The genuine complementary mean-zero form gap and the actual
operator-domain trial family remain explicit; no scalar lower-bound or spectral-support predicate is supplied. -/
theorem lower_bound {ι : Type*} (nu sigma mu : ℝ) (hmu : mu<nu)
    (s : Finset ι) (x : ι → (T).domain)
    (hx : ∀ i ∈ s,(∫ y,(x i : Lp ℝ 2 μ) y ∂μ)=0)
    (hmass : 0<ThinPartTemple.mass T s x)
    (henergy : ThinPartTemple.energy T s x=mu*ThinPartTemple.mass T s x)
    (hgap : ∀ v : (T).domain,(∫ y,(v : Lp ℝ 2 μ) y ∂μ)=0 → (v : Lp ℝ 2 μ) ∈ Eᗮ →
      nu*‖(v : Lp ℝ 2 μ)‖^2 ≤ ⟪T v,(v : Lp ℝ 2 μ)⟫_ℝ) :
    mu-(ThinPartTemple.residual T s x sigma/ThinPartTemple.mass T s x-(mu-sigma)^2)/(nu-mu) ≤ F := by
  letI : CompactSpace (Ambient Γ) := e.symm.compactSpace
  letI := ThinPartUniformizingAction.finite_volume Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
  letI : FiniteDimensional ℝ E := ThinPartSourceOperator.compact_eigenspace_finite Γ h pr e ep sm hg A F
  let Z : Submodule ℝ (Lp ℝ 2 μ) :=
    (ThinPartAmbientFirstEigenvalue.meanZero (Γ := Γ) (h := h)).comap
      (ThinPartSourceVolume.scalarL2Equiv Γ h pr e ep sm hg).toLinearEquiv.toLinearMap
  have hZ (f : Lp ℝ 2 μ) : f∈Z ↔ (∫ y,f y ∂μ)=0 := by
    change ThinPartSourceVolume.scalarL2Equiv Γ h pr e ep sm hg f ∈
      ThinPartAmbientFirstEigenvalue.meanZero ↔ _
    rw [ThinPartAmbientFirstEigenvalue.meanZero_iff,ThinPartSourceThin.integral_pull Γ h pr e ep sm hg]
  have hED : E≤(T).domain := by
    intro f hf
    exact ((ThinPartSourceOperator.eigenspace_iff Γ h pr e ep sm hg A F f).mp hf).choose
  have hEZ : E≤Z := by
    intro f hf
    exact ThinPartAmbientEigenspaces.eigen_mean_zero A (ThinPartIsometryAnalytic.groups_analytic Γ) F
      (ne_of_gt (ThinPartSourceThin.firstValue_pos Γ h pr e ep sm hg A))
      (ThinPartSourceVolume.scalarL2Equiv Γ h pr e ep sm hg f) hf
  have hsum := Finset.sum_le_sum (fun i hi => firstValue_domain_bound Γ h pr e ep sm hg A (x i) (hx i hi))
  rw [← Finset.mul_sum] at hsum
  change F*ThinPartTemple.mass T s x ≤ ThinPartTemple.energy T s x at hsum
  rw [henergy] at hsum
  have hFm : F≤mu := by nlinarith [hsum]
  apply ThinPartTemple.lower_bound T (ThinPartSourceOperator.laplace_formalAdjoint Γ h pr e ep sm hg A)
    E Z hED hEZ F nu sigma mu (hFm.trans hmu.le) hmu
  · intro p hp
    exact ((ThinPartSourceOperator.eigenspace_iff Γ h pr e ep sm hg A F p.val).mp hp).choose_spec
  · intro v hv ho
    exact hgap v ((hZ v.val).mp hv) ho
  · exact fun i hi => (hZ (x i).val).mpr (hx i hi)
  · exact hmass
  · exact henergy

/-- The preceding lower bound refers to the independent installed metric/atlas lambda1 after
its already derived full measure/form identification. -/
theorem intrinsic_lower_bound [IsContMDiffRiemannianBundle P 1 Plane (fun y : M => TangentSpace P y)]
    {ι : Type*} (nu sigma mu : ℝ) (hmu : mu<nu) (s : Finset ι) (x : ι → (T).domain)
    (hx : ∀ i ∈ s,(∫ y,(x i : Lp ℝ 2 μ) y ∂μ)=0)
    (hmass : 0<ThinPartTemple.mass T s x)
    (henergy : ThinPartTemple.energy T s x=mu*ThinPartTemple.mass T s x)
    (hgap : ∀ v : (T).domain,(∫ y,(v : Lp ℝ 2 μ) y ∂μ)=0 → (v : Lp ℝ 2 μ) ∈ Eᗮ →
      nu*‖(v : Lp ℝ 2 μ)‖^2 ≤ ⟪T v,(v : Lp ℝ 2 μ)⟫_ℝ) :
    mu-(ThinPartTemple.residual T s x sigma/ThinPartTemple.mass T s x-(mu-sigma)^2)/(nu-mu) ≤
      ThinPartIntrinsicSpectrum.lambda1 (M := M) := by
  rw [ThinPartIntrinsicSpectrum.lambda1_eq_firstValue Γ h pr e ep sm hg A]
  exact lower_bound Γ h pr e ep sm hg A nu sigma mu hmu s x hx hmass henergy hgap
/-- The manuscript's rational bounds imply the quoted lower bound for this actual installed
metric lambda1, conditional on its genuine mean-zero complementary gap and domain trials.
No numerical certificate, multiplicity-counted gap or Bolza realization is constructed here. -/
theorem intrinsic_certified_lower_bound
    [IsContMDiffRiemannianBundle P 1 Plane (fun y : M => TangentSpace P y)]
    {ι : Type*} (sigma mu : ℝ) (s : Finset ι) (x : ι → (T).domain)
    (hx : ∀ i ∈ s,(∫ y,(x i : Lp ℝ 2 μ) y ∂μ)=0)
    (hmass : 0<ThinPartTemple.mass T s x)
    (henergy : ThinPartTemple.energy T s x=mu*ThinPartTemple.mass T s x)
    (hgap : ∀ v : (T).domain,(∫ y,(v : Lp ℝ 2 μ) y ∂μ)=0 → (v : Lp ℝ 2 μ) ∈ Eᗮ →
      5.31887*‖(v : Lp ℝ 2 μ)‖^2 ≤ ⟪T v,(v : Lp ℝ 2 μ)⟫_ℝ)
    (hlo : 3.8388872722 ≤ mu) (hhi : mu≤3.8388872818)
    (heta : ThinPartTemple.residual T s x sigma/ThinPartTemple.mass T s x-(mu-sigma)^2 ≤
      0.000007246951) : 3.838882375554 ≤ ThinPartIntrinsicSpectrum.lambda1 (M := M) := by
  apply ThinPartTemple.certified_arithmetic mu _ _ hlo hhi heta
  exact intrinsic_lower_bound Γ h pr e ep sm hg A 5.31887 sigma mu (by linarith)
    s x hx hmass henergy hgap

/-- The proved thin theorem gives strict comparison with an independently bounded reference
value. The reference lower bound remains an input, and must refer to actual Bolza lambda1
before this is used as the final Bolza exclusion. Lambda0 is not used. -/
theorem intrinsic_thin_lt_reference
    [IsContMDiffRiemannianBundle P 1 Plane (fun y : M => TangentSpace P y)]
    [IsRiemannianManifold P M] (reference : ℝ) (hb : 3.838882375554 ≤ reference)
    (rep : ∀ g : Γ,∃ a : SL(2,ℝ),ThinPartUniformizingAction.nativeSL2 a=(g : ℍ ≃ᵢ ℍ))
    (hsys : ThinPartSourceThin.rectifiableSystole M ≤ ENNReal.ofReal (31/20)) :
    ThinPartIntrinsicSpectrum.lambda1 (M := M) < reference := by
  have ht := ThinPartIntrinsicSpectrum.lambda1_thin Γ h pr e ep sm hg rep hsys
  have hn : (3823719/1000000 : ℝ)<3.838882375554 := by norm_num
  exact ht.trans_le (hn.le.trans hb)
end Bolza.ThinPartSourceTemple
