/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.LocalMaximalitySourceCoercive
public import Bolza.LocalMaximalitySourceGraph
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency false
namespace Bolza.LocalMaximalitySourceCoerciveTransport
attribute [local irreducible] ThinPartSourceH1.valueDomain
open Topology Set MeasureTheory Filter Bundle
open scoped Manifold ContDiff UpperHalfPlane ENNReal InnerProductSpace
open ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts
local notation "P" => 𝓘(ℝ,Plane)
local notation "C" => 𝓘(ℝ,ℂ)
local notation "IR" => 𝓘(ℝ,ℝ)
variable {M : Type*} [PseudoEMetricSpace M] [ChartedSpace Plane M] [IsManifold P ω M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M]

variable (g0 gh : RiemannianBundle (fun p : M => TangentSpace P p))
  (Γ0 : Subgroup (ℍ ≃ᵢ ℍ)) (h0 : LocalDisjoint Γ0) (pr0 : ℍ → M) (e0 : Ambient Γ0 ≃ₜ M)
  (ep0 : ∀ z,e0 (ambientProjection Γ0 z)=pr0 z) (sm0 : IsLocalDiffeomorph C P ω pr0)
  (hg0 : letI := g0
    ∀ (z : ℍ) (v w : TangentSpace C z),@inner ℝ (TangentSpace P (pr0 z)) _ (mfderiv C P pr0 z v) (mfderiv C P pr0 z w) =
      upperMetric z (ThinPartFermiCovering.realTangent z v) (ThinPartFermiCovering.realTangent z w))
  (Γh : Subgroup (ℍ ≃ᵢ ℍ)) (hh : LocalDisjoint Γh) (prh : ℍ → M) (eh : Ambient Γh ≃ₜ M)
  (eph : ∀ z,eh (ambientProjection Γh z)=prh z) (smh : IsLocalDiffeomorph C P ω prh)
  (hgh : letI := gh
    ∀ (z : ℍ) (v w : TangentSpace C z),@inner ℝ (TangentSpace P (prh z)) _ (mfderiv C P prh z v) (mfderiv C P prh z w) =
      upperMetric z (ThinPartFermiCovering.realTangent z v) (ThinPartFermiCovering.realTangent z w))
set_option quotPrecheck false in
local notation "μ0" => (letI := g0; ThinPartSourceVolume.metricVolume Γ0 h0 e0)
set_option quotPrecheck false in
local notation "μh" => (letI := gh; ThinPartSourceVolume.metricVolume Γh hh eh)




/-- Actual reverse energy comparison and actual graph bounds construct the target A form.
The concrete consumer derives its graph transport and field law from geometry. -/
theorem pullback (A0 : ThinPartAmbientL2.Cover Γ0 h0) (Ah : ThinPartAmbientL2.Cover Γh hh)
    {d : ℝ≥0∞} (hd : d≠(⊤ : ℝ≥0∞)) (hle : μ0≤d • μh)
    (J : M → Plane ≃ₗ[ℝ] Plane)
    (hJ : ∀ p v w,gh.g.inner p (J p v) w=g0.g.inner p v w) :
  let sp0 := ThinPartCurvatureIntegral.source_surjective Γ0 pr0 e0 ep0
  let sph := ThinPartCurvatureIntegral.source_surjective Γh prh eh eph
  letI := g0
  letI := ThinPartSourceMetricRegularity.source_analytic_bundle pr0 sm0 hg0 sp0
  letI : IsContMDiffRiemannianBundle P 1 Plane (fun y : M => TangentSpace P y) :=
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  let H0 := ThinPartSourceH1.ScalarH1 Γ0 h0 pr0 e0 ep0 sm0 hg0 A0
  letI : NormedAddCommGroup H0 := ThinPartSourceH1.scalarNormedGroup Γ0 h0 pr0 e0 ep0 sm0 hg0 A0
  letI : NormedSpace ℝ H0 := ThinPartSourceH1.scalarNormedSpace Γ0 h0 pr0 e0 ep0 sm0 hg0 A0
  letI : InnerProductSpace ℝ H0 := ThinPartSourceH1.scalarInnerProduct Γ0 h0 pr0 e0 ep0 sm0 hg0 A0
  let W := LocalMaximalitySourceMeanZero.meanZero Γ0 h0 pr0 e0 ep0 sm0 hg0 A0
  letI : CompleteSpace W := LocalMaximalitySourceMeanZero.meanZero_complete Γ0 h0 pr0 e0 ep0 sm0 hg0 A0
  let D0 := LocalMaximalitySourceRayleigh.energyForm Γ0 h0 pr0 e0 ep0 sm0 hg0 A0
  let V0 := fun (u : H0) p => ThinPartSourceH1.gradient Γ0 h0 pr0 e0 ep0 sm0 hg0 A0 u p
  let c0 := ThinPartIntrinsicSpectrum.lambda1 (M := M)/(1+ThinPartIntrinsicSpectrum.lambda1 (M := M))
  letI := gh
  letI := ThinPartSourceMetricRegularity.source_analytic_bundle prh smh hgh sph
  letI : IsContMDiffRiemannianBundle P 1 Plane (fun y : M => TangentSpace P y) :=
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  let Hh := ThinPartSourceH1.ScalarH1 Γh hh prh eh eph smh hgh Ah
  letI : NormedAddCommGroup Hh := ThinPartSourceH1.scalarNormedGroup Γh hh prh eh eph smh hgh Ah
  letI : NormedSpace ℝ Hh := ThinPartSourceH1.scalarNormedSpace Γh hh prh eh eph smh hgh Ah
  let Dh := LocalMaximalitySourceRayleigh.energyForm Γh hh prh eh eph smh hgh Ah
  let Vh := fun (w : Hh) p => ThinPartSourceH1.gradient Γh hh prh eh eph smh hgh Ah w p
  ∀ F : H0 ≃L[ℝ] Hh,
    (∀ w, ∀ᵐ p ∂μ0,V0 (F.symm w) p=(J p).symm (Vh w p)) →
    ∃ (b : ℝ) (Q : CoerciveForm W),0<b ∧ Q.c=c0/b ∧
      (∀ u : H0,D0 u u≤b*Dh (F u) (F u)) ∧
      (∀ u v : W,Q.form u v=Dh (F (u : H0)) (F (v : H0))) := by
  let sp0 := ThinPartCurvatureIntegral.source_surjective Γ0 pr0 e0 ep0
  let sph := ThinPartCurvatureIntegral.source_surjective Γh prh eh eph
  letI := g0
  letI := ThinPartSourceMetricRegularity.source_analytic_bundle pr0 sm0 hg0 sp0
  letI : IsContMDiffRiemannianBundle P 1 Plane (fun y : M => TangentSpace P y) :=
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  let H0 := ThinPartSourceH1.ScalarH1 Γ0 h0 pr0 e0 ep0 sm0 hg0 A0
  letI : NormedAddCommGroup H0 := ThinPartSourceH1.scalarNormedGroup Γ0 h0 pr0 e0 ep0 sm0 hg0 A0
  letI : NormedSpace ℝ H0 := ThinPartSourceH1.scalarNormedSpace Γ0 h0 pr0 e0 ep0 sm0 hg0 A0
  letI : InnerProductSpace ℝ H0 := ThinPartSourceH1.scalarInnerProduct Γ0 h0 pr0 e0 ep0 sm0 hg0 A0
  let W := LocalMaximalitySourceMeanZero.meanZero Γ0 h0 pr0 e0 ep0 sm0 hg0 A0
  letI : CompleteSpace W := LocalMaximalitySourceMeanZero.meanZero_complete Γ0 h0 pr0 e0 ep0 sm0 hg0 A0
  let D0 := LocalMaximalitySourceRayleigh.energyForm Γ0 h0 pr0 e0 ep0 sm0 hg0 A0
  let V0 := fun (u : H0) p => ThinPartSourceH1.gradient Γ0 h0 pr0 e0 ep0 sm0 hg0 A0 u p
  let c0 := ThinPartIntrinsicSpectrum.lambda1 (M := M)/(1+ThinPartIntrinsicSpectrum.lambda1 (M := M))
  letI := gh
  letI := ThinPartSourceMetricRegularity.source_analytic_bundle prh smh hgh sph
  letI : IsContMDiffRiemannianBundle P 1 Plane (fun y : M => TangentSpace P y) :=
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  let Hh := ThinPartSourceH1.ScalarH1 Γh hh prh eh eph smh hgh Ah
  letI : NormedAddCommGroup Hh := ThinPartSourceH1.scalarNormedGroup Γh hh prh eh eph smh hgh Ah
  letI : NormedSpace ℝ Hh := ThinPartSourceH1.scalarNormedSpace Γh hh prh eh eph smh hgh Ah
  let Dh := LocalMaximalitySourceRayleigh.energyForm Γh hh prh eh eph smh hgh Ah
  let Vh := fun (w : Hh) p => ThinPartSourceH1.gradient Γh hh prh eh eph smh hgh Ah w p
  change ∀ F : H0 ≃L[ℝ] Hh,
    (∀ w, ∀ᵐ p ∂μ0,V0 (F.symm w) p=(J p).symm (Vh w p)) →
    ∃ (b : ℝ) (Q : CoerciveForm W),0<b ∧ Q.c=c0/b ∧
      (∀ u : H0,D0 u u≤b*Dh (F u) (F u)) ∧
      (∀ u v : W,Q.form u v=Dh (F (u : H0)) (F (v : H0)))
  intro F hback
  have hreg0 := LocalMaximalitySourceEnergy.metric_continuous g0 pr0 sm0 hg0 sp0
  have hregh := LocalMaximalitySourceEnergy.metric_continuous gh prh smh hgh sph
  have hi : ∀ p v w,g0.g.inner p ((J p).symm v) w=gh.g.inner p v w := by
    intro p v w
    simpa only [LinearEquiv.apply_symm_apply] using (hJ p ((J p).symm v) w).symm
  obtain ⟨K,hK,HK⟩ := LocalMaximalitySourceGraph.integral_energy gh g0 hregh hreg0
    (fun p => (J p).symm.toLinearMap) hi hd hle
  have hD0 (u : H0) : D0 u u = ∫ p,g0.g.inner p (V0 u p) (V0 u p) ∂μ0 := by
    letI := g0
    letI := ThinPartSourceMetricRegularity.source_analytic_bundle pr0 sm0 hg0 sp0
    letI : IsContMDiffRiemannianBundle P 1 Plane (fun y : M => TangentSpace P y) :=
      IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
    change LocalMaximalitySourceRayleigh.energyForm Γ0 h0 pr0 e0 ep0 sm0 hg0 A0 u u = _
    rw [LocalMaximalitySourceRayleigh.energy_apply]
    rfl
  have hDh (w : Hh) : Dh w w = ∫ p,gh.g.inner p (Vh w p) (Vh w p) ∂μh := by
    change LocalMaximalitySourceRayleigh.energyForm Γh hh prh eh eph smh hgh Ah w w = _
    rw [LocalMaximalitySourceRayleigh.energy_apply]
    rfl
  have hcomp (u : H0) : D0 u u ≤ (d.toReal*K)*Dh (F u) (F u) := by
    have hs := ThinPartSourceH1.gradient_spec Γh hh prh eh eph smh hgh Ah (F u)
    have hB := LocalMaximalitySourceMetricAction.source_action_borel gh g0
      prh smh hgh pr0 sm0 hg0 sph sp0 (fun p => (J p).symm.toLinearMap) hi (Vh (F u)) hs.1
    have hE : Integrable (fun p => gh.g.inner p (Vh (F u) p) (Vh (F u) p)) μh := by
      change Integrable (fun p => @inner ℝ (TangentSpace P p) _ (Vh (F u) p) (Vh (F u) p)) μh
      simpa only [real_inner_self_eq_norm_sq] using hs.2.1
    have H := HK (Vh (F u)) hB hE
    have hg := hback (F u)
    rw [F.symm_apply_apply] at hg
    have he : (∫ p,g0.g.inner p (V0 u p) (V0 u p) ∂μ0) =
        ∫ p,g0.g.inner p ((J p).symm (Vh (F u) p)) ((J p).symm (Vh (F u) p)) ∂μ0 := by
      apply integral_congr_ae
      filter_upwards [hg] with p hp
      rw [hp]
    rw [hD0,hDh,he]
    exact H
  let b := 1+d.toReal*K
  have hb : 0<b := by dsimp [b]; positivity
  have hcompare (u : H0) : D0 u u≤b*Dh (F u) (F u) := by
    have hN : 0≤Dh (F u) (F u) := LocalMaximalitySourceRayleigh.energy_nonneg Γh hh prh eh eph smh hgh Ah (F u)
    have H := hcomp u
    dsimp [b]
    nlinarith
  have hc0 : 0<c0 := by
    letI := g0
    letI := ThinPartSourceMetricRegularity.source_analytic_bundle pr0 sm0 hg0 sp0
    letI : IsContMDiffRiemannianBundle P 1 Plane (fun y : M => TangentSpace P y) :=
      IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
    exact (LocalMaximalitySourceMeanZero.graph_coercivity Γ0 h0 pr0 e0 ep0 sm0 hg0 A0).1
  let L : W →ₗ[ℝ] Hh := F.toLinearMap.comp W.subtype
  have hbound (u v : W) : |Dh (L u) (L v)| ≤ (2*‖F.toContinuousLinearMap‖^2)*‖u‖*‖v‖ := by
    have Hb := LocalMaximalitySourceCoercive.energy_bound Γh hh prh eh eph smh hgh Ah (L u) (L v)
    have hu := F.toContinuousLinearMap.le_opNorm (u : H0)
    have hv := F.toContinuousLinearMap.le_opNorm (v : H0)
    change ‖L u‖ ≤ ‖F.toContinuousLinearMap‖*‖u‖ at hu
    change ‖L v‖ ≤ ‖F.toContinuousLinearMap‖*‖v‖ at hv
    calc
      _ ≤ 2*‖L u‖*‖L v‖ := Hb
      _ ≤ 2*(‖F.toContinuousLinearMap‖*‖u‖)*(‖F.toContinuousLinearMap‖*‖v‖) := by
        gcongr
      _ = _ := by ring
  let Q : CoerciveForm W := {
    form := (Dh.compl₁₂ L L).mkContinuous₂ (2*‖F.toContinuousLinearMap‖^2) (fun u v => by
      change |Dh (L u) (L v)| ≤ (2*‖F.toContinuousLinearMap‖^2)*‖u‖*‖v‖
      exact hbound u v)
    c := c0/b
    c_pos := div_pos hc0 hb
    coercive := by
      intro u
      have Hc : c0*‖u‖^2 ≤ D0 (u : H0) (u : H0) := by
        letI := g0
        letI := ThinPartSourceMetricRegularity.source_analytic_bundle pr0 sm0 hg0 sp0
        letI : IsContMDiffRiemannianBundle P 1 Plane (fun y : M => TangentSpace P y) :=
          IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
        exact (LocalMaximalitySourceMeanZero.graph_coercivity Γ0 h0 pr0 e0 ep0 sm0 hg0 A0).2 u
      have H := Hc.trans (hcompare (u : H0))
      change (c0/b)*‖u‖*‖u‖ ≤ Dh (F (u : H0)) (F (u : H0))
      rw [mul_assoc,← pow_two,div_mul_eq_mul_div]
      exact (div_le_iff₀ hb).mpr (by simpa only [mul_comm b] using H) }
  exact ⟨b,Q,hb,rfl,hcompare,fun _ _ => rfl⟩
end Bolza.LocalMaximalitySourceCoerciveTransport
run_cmd do
  let i ← Lean.getConstInfo ``Bolza.LocalMaximalitySourceCoerciveTransport.pullback
  if i.type.hasSorry then Lean.throwError "pullback: recovery in type"
  match i with
  | .thmInfo t => if t.value.hasSorry then Lean.throwError "pullback: recovery in proof"
  | _ => Lean.throwError "expected theorem"
