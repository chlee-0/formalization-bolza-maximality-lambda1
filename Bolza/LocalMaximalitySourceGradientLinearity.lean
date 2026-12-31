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
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
namespace Bolza.LocalMaximalitySourceGradientLinearity
open Topology Set Filter MeasureTheory Bundle
open scoped UpperHalfPlane ContDiff Manifold ENNReal
open ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts
local notation "P" => 𝓘(ℝ,Plane)
section Native
variable (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
  (A : ThinPartAmbientL2.Cover Γ h) (ha : AnalyticAction Γ)
theorem field_add (f g : Ambient Γ → Plane) (q : Ambient Γ) :
    A.field ha (fun q => f q+g q) q=A.field ha f q+A.field ha g q := by
  obtain ⟨n,hn⟩ := A.mem_cell q
  rw [A.field_of_mem ha _ hn,A.field_of_mem ha _ hn,A.field_of_mem ha _ hn]
  simp only [ThinPartAmbientL2.localField]
  rw [show ThinPartAmbientL2.denormalize (localChart Γ h (A.point n).out q).1 (f q+g q)=
      ThinPartAmbientL2.denormalize (localChart Γ h (A.point n).out q).1 (f q)+ThinPartAmbientL2.denormalize (localChart Γ h (A.point n).out q).1 (g q) by
    ext <;> simp [ThinPartAmbientL2.denormalize,add_div]]
  exact map_add _ _ _
theorem field_smul (c : ℝ) (f : Ambient Γ → Plane) (q : Ambient Γ) :
    A.field ha (fun q => c • f q) q=c • A.field ha f q := by
  obtain ⟨n,hn⟩ := A.mem_cell q
  rw [A.field_of_mem ha _ hn,A.field_of_mem ha _ hn]
  simp only [ThinPartAmbientL2.localField]
  rw [show ThinPartAmbientL2.denormalize (localChart Γ h (A.point n).out q).1 (c • f q)=
      c • ThinPartAmbientL2.denormalize (localChart Γ h (A.point n).out q).1 (f q) by
    ext <;> simp [ThinPartAmbientL2.denormalize,smul_eq_mul,mul_div_assoc]]
  exact map_smul _ _ _

theorem native_add (s t : ThinPartAmbientWeakGraph.State Γ h) :
    ∀ᵐ q ∂ThinPartAmbientVolume.metricVolume Γ h,
      ThinPartAmbientWeakGraph.gradientField A ha (s+t) q=
      ThinPartAmbientWeakGraph.gradientField A ha s q+ThinPartAmbientWeakGraph.gradientField A ha t q := by
  filter_upwards [Lp.coeFn_add (s 1) (t 1),Lp.coeFn_add (s 2) (t 2)] with q h1 h2
  unfold ThinPartAmbientWeakGraph.gradientField ThinPartAmbientL2.Cover.realization
  obtain ⟨n,hn⟩ := A.mem_cell q
  rw [A.field_of_mem ha _ hn,A.field_of_mem ha _ hn,A.field_of_mem ha _ hn]
  change ThinPartAmbientL2.localField Γ h ha (A.point n) q ((s 1+t 1) q,(s 2+t 2) q)=_
  rw [h1,h2]
  simp only [Pi.add_apply]
  change ThinPartAmbientL2.localField Γ h ha (A.point n) q ((s 1 q,s 2 q)+(t 1 q,t 2 q))=_
  change ThinPartAmbientL2.localField Γ h ha (A.point n) q ((s 1 q,s 2 q)+(t 1 q,t 2 q))=
    ThinPartAmbientL2.localField Γ h ha (A.point n) q (s 1 q,s 2 q)+ThinPartAmbientL2.localField Γ h ha (A.point n) q (t 1 q,t 2 q)
  have H := field_add Γ h A ha (fun q => (s 1 q,s 2 q)) (fun q => (t 1 q,t 2 q)) q
  simpa only [A.field_of_mem ha _ hn] using H

theorem native_smul (c : ℝ) (s : ThinPartAmbientWeakGraph.State Γ h) :
    ∀ᵐ q ∂ThinPartAmbientVolume.metricVolume Γ h,
      ThinPartAmbientWeakGraph.gradientField A ha (c • s) q=c • ThinPartAmbientWeakGraph.gradientField A ha s q := by
  filter_upwards [Lp.coeFn_smul c (s 1),Lp.coeFn_smul c (s 2)] with q h1 h2
  unfold ThinPartAmbientWeakGraph.gradientField ThinPartAmbientL2.Cover.realization
  obtain ⟨n,hn⟩ := A.mem_cell q
  rw [A.field_of_mem ha _ hn,A.field_of_mem ha _ hn]
  change ThinPartAmbientL2.localField Γ h ha (A.point n) q ((c • s 1) q,(c • s 2) q)=_
  rw [h1,h2]
  simp only [Pi.smul_apply]
  change ThinPartAmbientL2.localField Γ h ha (A.point n) q (c • (s 1 q,s 2 q))=_
  change ThinPartAmbientL2.localField Γ h ha (A.point n) q (c • (s 1 q,s 2 q))=
    c • ThinPartAmbientL2.localField Γ h ha (A.point n) q (s 1 q,s 2 q)
  have H := field_smul Γ h A ha c (fun q => (s 1 q,s 2 q)) q
  simpa only [A.field_of_mem ha _ hn] using H
end Native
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
local notation "E" => ThinPartSourceH1.h1Equiv Γ h pr e ep sm hg A
local notation "G" => ThinPartSourceH1.gradient Γ h pr e ep sm hg A
local notation "μ" => ThinPartSourceVolume.metricVolume Γ h e

theorem gradient_add (u v : H) : ∀ᵐ p ∂μ,G (u+v) p=G u p+G v p := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  have hh := native_add Γ h A ha
    ((ThinPartAmbientScalarH1.scalarH1Equiv A ha).symm (E u))
    ((ThinPartAmbientScalarH1.scalarH1Equiv A ha).symm (E v))
  have hy := (ThinPartSourceVolume.inverse_measurePreserving Γ h pr e ep sm hg).quasiMeasurePreserving.ae hh
  filter_upwards [hy] with p hp
  simp only [ThinPartSourceH1.gradient,ThinPartAmbientScalarH1.gradient,map_add]
  rw [ThinPartSourceTests.pushforward_formula Γ h pr e ep sm,
    ThinPartSourceTests.pushforward_formula Γ h pr e ep sm,
    ThinPartSourceTests.pushforward_formula Γ h pr e ep sm]
  change mfderiv P P e (e.symm p) (ThinPartAmbientWeakGraph.gradientField A ha _ (e.symm p))=_
  have he := (ThinPartAmbientWeakGraph.weakGraph A ha).subtypeL.map_add
    ((ThinPartAmbientScalarH1.scalarH1Equiv A ha).symm (E u))
    ((ThinPartAmbientScalarH1.scalarH1Equiv A ha).symm (E v))
  change (((ThinPartAmbientScalarH1.scalarH1Equiv A ha).symm (E u)+
    (ThinPartAmbientScalarH1.scalarH1Equiv A ha).symm (E v) : ThinPartAmbientWeakGraph.weakGraph A ha) :
    ThinPartAmbientWeakGraph.State Γ h)=
    (((ThinPartAmbientScalarH1.scalarH1Equiv A ha).symm (E u) : ThinPartAmbientWeakGraph.weakGraph A ha) : ThinPartAmbientWeakGraph.State Γ h)+
    (((ThinPartAmbientScalarH1.scalarH1Equiv A ha).symm (E v) : ThinPartAmbientWeakGraph.weakGraph A ha) : ThinPartAmbientWeakGraph.State Γ h) at he
  simp only [he]
  simpa only [map_add] using congrArg (fun w : Plane => mfderiv P P e (e.symm p) w) hp

theorem gradient_smul (c : ℝ) (u : H) : ∀ᵐ p ∂μ,G (c • u) p=c • G u p := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  have hh := native_smul Γ h A ha c ((ThinPartAmbientScalarH1.scalarH1Equiv A ha).symm (E u))
  have hy := (ThinPartSourceVolume.inverse_measurePreserving Γ h pr e ep sm hg).quasiMeasurePreserving.ae hh
  filter_upwards [hy] with p hp
  simp only [ThinPartSourceH1.gradient,ThinPartAmbientScalarH1.gradient,map_smul]
  rw [ThinPartSourceTests.pushforward_formula Γ h pr e ep sm,
    ThinPartSourceTests.pushforward_formula Γ h pr e ep sm]
  change mfderiv P P e (e.symm p) (ThinPartAmbientWeakGraph.gradientField A ha _ (e.symm p))=_
  have he := (ThinPartAmbientWeakGraph.weakGraph A ha).subtypeL.map_smul c
    ((ThinPartAmbientScalarH1.scalarH1Equiv A ha).symm (E u))
  change ((c • (ThinPartAmbientScalarH1.scalarH1Equiv A ha).symm (E u) :
    ThinPartAmbientWeakGraph.weakGraph A ha) : ThinPartAmbientWeakGraph.State Γ h)=
    c • (((ThinPartAmbientScalarH1.scalarH1Equiv A ha).symm (E u) : ThinPartAmbientWeakGraph.weakGraph A ha) : ThinPartAmbientWeakGraph.State Γ h) at he
  simp only [he]
  simpa only [map_smul] using congrArg (fun w : Plane => mfderiv P P e (e.symm p) w) hp
end Bolza.LocalMaximalitySourceGradientLinearity

run_cmd do
  for n in [``Bolza.LocalMaximalitySourceGradientLinearity.field_add, ``Bolza.LocalMaximalitySourceGradientLinearity.field_smul, ``Bolza.LocalMaximalitySourceGradientLinearity.native_add, ``Bolza.LocalMaximalitySourceGradientLinearity.native_smul, ``Bolza.LocalMaximalitySourceGradientLinearity.gradient_add, ``Bolza.LocalMaximalitySourceGradientLinearity.gradient_smul] do
    let i ← Lean.getConstInfo n
    if i.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    if let some e := i.value? then
      if e.hasSorry then Lean.throwError m!"{n}: recovery in body"
