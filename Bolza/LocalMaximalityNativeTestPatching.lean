/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.ThinPartAmbientStokes
public import Bolza.ThinPartSourceH1
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
namespace Bolza.LocalMaximalityNativeTestPatching
open Topology MeasureTheory Set Filter Bundle
open scoped UpperHalfPlane ENNReal ContDiff Manifold
open ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts
open ThinPartAmbientDivergence ThinPartAmbientStokes
local notation "P" => 𝓘(ℝ,Plane)
variable (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)

/-- Faithful extraction of the finite compact-TEST-support partition used by actual Stokes.
The manifold itself need not be compact. -/
theorem exists_chart_partition (ha : AnalyticAction Γ)
    (X : ThinPartAmbientWeakTests.TestField Γ h ha) :
    ∃ t : Finset (Ambient Γ), ∃ Y : t → ThinPartAmbientWeakTests.TestField Γ h ha,
      (∀ i : t,tsupport (Y i).field ⊆ (localChart Γ h i.val.out).source) ∧
      (sumTest Γ h ha Finset.univ Y).field=X.field := by
  classical
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI := ThinPartAmbientLocalTests.ambient_t2 Γ h
  letI := ThinPartAmbientLocalTests.ambient_sigmaCompact Γ h
  letI := ThinPartAmbientVolume.metricVolume_locallyFinite Γ h ha
  have hc : tsupport X.field ⊆ ⋃ q : Ambient Γ, (localChart Γ h q.out).source := by
    intro q hq
    exact mem_iUnion.mpr ⟨q,by
      have hh := localChart_cover Γ h q.out
      change Quotient.mk'' q.out ∈ (localChart Γ h q.out).source at hh
      simpa only [Quotient.out_eq] using hh⟩
  obtain ⟨t,ht⟩ := X.compact.elim_finite_subcover
    (fun q : Ambient Γ => (localChart Γ h q.out).source) (fun q => (localChart Γ h q.out).open_source) hc
  let U : t → Set (Ambient Γ) := fun i => (localChart Γ h i.val.out).source
  have hcover : tsupport X.field ⊆ ⋃ i, U i := by
    intro q hq
    obtain ⟨i,hi⟩ := mem_iUnion.mp (ht hq)
    obtain ⟨hit,hqi⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨⟨i,hit⟩,hqi⟩
  obtain ⟨rho,hrho⟩ := SmoothPartitionOfUnity.exists_isSubordinate P (isClosed_tsupport X.field)
    U (fun i => (localChart Γ h i.val.out).open_source) hcover
  let Y : t → ThinPartAmbientWeakTests.TestField Γ h ha := fun i =>
    ThinPartAmbientLocalTests.scalarTest Γ h ha X (rho i) (rho i).contMDiff
  have hYs (i : t) : tsupport (Y i).field ⊆ (localChart Γ h i.val.out).source := by
    apply (closure_mono (show Function.support (Y i).field ⊆ Function.support (rho i) from ?_)).trans (hrho i)
    intro q hq
    by_contra hn
    apply hq
    change rho i q • X.field q = 0
    rw [show rho i q = 0 from not_ne_iff.mp hn,zero_smul]
  have hsum : (sumTest Γ h ha Finset.univ Y).field = X.field := by
    funext q
    change (∑ i : t, rho i q • X.field q) = X.field q
    rw [← Finset.sum_smul]
    by_cases hq : q ∈ tsupport X.field
    · have hr := rho.sum_eq_one hq
      rw [finsum_eq_sum_of_fintype] at hr
      rw [hr,one_smul]
    · rw [image_eq_zero_of_notMem_tsupport hq,smul_zero]
  exact ⟨t,Y,hYs,hsum⟩

local notation "ha" => ThinPartIsometryAnalytic.groups_analytic Γ
local notation "ν" => ThinPartAmbientVolume.metricVolume Γ h

/-- Chart-supported genuine compact tests determine the FULL native weak identity.
The candidate is only an L2 value and an arbitrary field, not an admitted H1 element.
Both integrability clauses are recovered from a finite partition of TEST fields. -/
theorem native_identity_of_chart (u : ThinPartAmbientWeakGraph.Scalar Γ h)
    (V : Ambient Γ → Plane) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) :=
      ThinPartAmbientMetric.bundle Γ h ha
    (∀ (z : ℍ) (X : ThinPartAmbientWeakTests.TestField Γ h ha),
      tsupport X.field ⊆ (localChart Γ h z).source →
      Integrable (fun q => u q*divergence Γ h X.field q) ν ∧
      Integrable (fun q => @inner ℝ (TangentSpace P q) _ (V q) (X.field q)) ν ∧
      (∫ q,u q*divergence Γ h X.field q ∂ν)=
        -(∫ q,@inner ℝ (TangentSpace P q) _ (V q) (X.field q) ∂ν)) →
    ThinPartSourceH1.NativeIdentity Γ h u V := by
  classical
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) :=
    ThinPartAmbientMetric.bundle Γ h ha
  intro hw X
  obtain ⟨t,Y,hs,he⟩ := exists_chart_partition Γ h ha X
  have hi (i : t) := hw i.val.out (Y i) (hs i)
  have hv (q : Ambient Γ) : X.field q=∑ i : t,(Y i).field q := by
    exact congrFun he.symm q
  have hd (q : Ambient Γ) : divergence Γ h X.field q=
      ∑ i : t,divergence Γ h (Y i).field q := by
    rw [← he,divergence_sum]
  have hp (q : Ambient Γ) : @inner ℝ (TangentSpace P q) _ (V q) (X.field q)=
      ∑ i : t,@inner ℝ (TangentSpace P q) _ (V q) ((Y i).field q) := by
    rw [hv,inner_sum]
  have hI : Integrable (fun q => u q*divergence Γ h X.field q) ν := by
    simp_rw [hd,Finset.mul_sum]
    exact integrable_finsetSum _ (fun i _ => (hi i).1)
  have hJ : Integrable (fun q => @inner ℝ (TangentSpace P q) _ (V q) (X.field q)) ν := by
    simp_rw [hp]
    exact integrable_finsetSum _ (fun i _ => (hi i).2.1)
  refine ⟨hI,hJ,?_⟩
  simp_rw [hd,Finset.mul_sum,hp]
  rw [integral_finsetSum _ (fun i _ => (hi i).1),
    integral_finsetSum _ (fun i _ => (hi i).2.1),← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun i _ => (hi i).2.2)

end Bolza.LocalMaximalityNativeTestPatching

run_cmd do
  for n in [``Bolza.LocalMaximalityNativeTestPatching.exists_chart_partition, ``Bolza.LocalMaximalityNativeTestPatching.native_identity_of_chart] do
    let i ← Lean.getConstInfo n
    if i.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    if let some e := i.value? then
      if e.hasSorry then Lean.throwError m!"{n}: recovery in body"
