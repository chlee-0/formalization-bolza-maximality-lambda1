/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import RiemannDynamics.Analysis.Sobolev.WeakDeriv
import Mathlib.MeasureTheory.Function.LocallyIntegrable

noncomputable section
set_option autoImplicit false

namespace Bolza.NativeMemberWeylComplexTest

open Complex Filter MeasureTheory Set
open scoped ContDiff

set_option maxHeartbeats 1000000 in
/-- Apply the pinned real-test weak derivative to the real and imaginary
parts of a compactly supported complex test. -/
private theorem weakDirDeriv_complex_test {Ω : Set ℂ} {v : ℂ} {f g : ℂ → ℂ}
    (hWeak : RiemannDynamics.HasWeakDirDeriv v g f Ω)
    (hf : LocallyIntegrableOn f Ω) (hg : LocallyIntegrableOn g Ω)
    (T : ℂ → ℂ) (hT : ContDiff ℝ ∞ T) (hCompact : HasCompactSupport T)
    (hSupport : tsupport T ⊆ Ω) :
    (∫ z, f z * fderiv ℝ T z v) = -(∫ z, T z * g z) := by
  let R := fun z => (T z).re
  let S := fun z => (T z).im
  have hRs : ContDiff ℝ ∞ R := Complex.reCLM.contDiff.comp hT
  have hSs : ContDiff ℝ ∞ S := Complex.imCLM.contDiff.comp hT
  have hCompSupport (u : ℂ → ℝ) (hu : ∀ z, T z = 0 → u z = 0) :
      tsupport u ⊆ tsupport T := by
    apply closure_minimal _ (isClosed_tsupport T)
    intro z hz
    exact subset_tsupport T (fun h => hz (hu z h))
  have hR := hCompSupport R (fun z hz => by simp [R, hz])
  have hS := hCompSupport S (fun z hz => by simp [S, hz])
  have hTCompact : IsCompact (tsupport T) := hCompact
  have hIbpR := hWeak R hRs (hTCompact.of_isClosed_subset (isClosed_tsupport R) hR) (hR.trans hSupport)
  have hIbpS := hWeak S hSs (hTCompact.of_isClosed_subset (isClosed_tsupport S) hS) (hS.trans hSupport)
  have hInt (m : ℂ → ℝ) (hm : Continuous m) (hmS : Function.support m ⊆ tsupport T)
      {k : ℂ → ℂ} (hk : LocallyIntegrableOn k Ω) :
      Integrable (fun z => m z • k z) volume := by
    have hOn := (hk.integrableOn_compact_subset hSupport hTCompact).continuousOn_smul
      hm.continuousOn hTCompact
    apply (integrableOn_iff_integrable_of_support_subset ?_).mp hOn
    intro z hz
    exact hmS (fun hmz => hz (by simp [hmz]))
  have hDInt (u : ℂ → ℝ) (hu : ContDiff ℝ ∞ u) (hs : tsupport u ⊆ tsupport T) :
      Integrable (fun z => (fderiv ℝ u z v) • f z) volume := by
    apply hInt _ ((hu.fderiv_right (m := ∞) (by simp)).continuous.clm_apply continuous_const) _ hf
    intro z hz
    apply hs
    by_contra hOff
    exact hz (by
      change fderiv ℝ u z v = 0
      rw [fderiv_of_notMem_tsupport ℝ hOff, IsZeroApply.zero_apply])
  have hR' (z : ℂ) : fderiv ℝ R z v = (fderiv ℝ T z v).re := by
    have h := (Complex.reCLM.hasFDerivAt.comp z
      ((hT.differentiable (by simp) z).hasFDerivAt)).fderiv
    exact congrArg (fun L : ℂ →L[ℝ] ℝ => L v) h
  have hS' (z : ℂ) : fderiv ℝ S z v = (fderiv ℝ T z v).im := by
    have h := (Complex.imCLM.hasFDerivAt.comp z
      ((hT.differentiable (by simp) z).hasFDerivAt)).fderiv
    exact congrArg (fun L : ℂ →L[ℝ] ℝ => L v) h
  have hRhs : (∫ z, T z * g z) =
      (∫ z, R z • g z) + I * (∫ z, S z • g z) := by
    rw [← integral_const_mul, ← integral_add
      (hInt R hRs.continuous ((subset_tsupport R).trans hR) hg)
      ((hInt S hSs.continuous ((subset_tsupport S).trans hS) hg).const_mul I)]
    apply integral_congr_ae
    filter_upwards with z
    simp only [Complex.real_smul]
    rw [show T z = (R z : ℂ) + (S z : ℂ) * I from (Complex.re_add_im (T z)).symm]
    ring
  calc
    _ = ∫ z, (fderiv ℝ R z v) • f z + I * ((fderiv ℝ S z v) • f z) := by
      apply integral_congr_ae
      filter_upwards with z
      rw [hR' z, hS' z]
      simp only [Complex.real_smul]
      nth_rewrite 1 [← Complex.re_add_im (fderiv ℝ T z v)]
      ring
    _ = (∫ z, (fderiv ℝ R z v) • f z) + I * (∫ z, (fderiv ℝ S z v) • f z) := by
      rw [integral_add (hDInt R hRs hR) ((hDInt S hSs hS).const_mul I), integral_const_mul]
    _ = _ := by rw [hIbpR, hIbpS, hRhs]; ring

private theorem test_factor_integrable {Ω K : Set ℂ} {f m : ℂ → ℂ}
    (hf : LocallyIntegrableOn f Ω) (hK : IsCompact K) (hsub : K ⊆ Ω)
    (hm : Continuous m) (hSupport : Function.support m ⊆ K) :
    Integrable (fun z => m z * f z) volume := by
  have hOn := (hf.integrableOn_compact_subset hsub hK).continuousOn_smul hm.continuousOn hK
  have hProduct : Function.support (fun z => m z * f z) ⊆ K := by
    intro z hz
    exact hSupport (fun hmz => hz (by simp [hmz]))
  apply (integrableOn_iff_integrable_of_support_subset hProduct).mp
  simpa only [smul_eq_mul] using hOn

set_option maxHeartbeats 1000000 in
/-- The directional test identities combine into either weak Wirtinger
identity, with coefficients `I` and `-I` for the two cases. -/
theorem weakWirtinger_test {Ω : Set ℂ} {f gx gy : ℂ → ℂ}
    (hGrad : RiemannDynamics.HasWeakGradient gx gy f Ω)
    (hf : LocallyIntegrableOn f Ω) (hx : LocallyIntegrableOn gx Ω)
    (hy : LocallyIntegrableOn gy Ω) (T : ℂ → ℂ)
    (hT : ContDiff ℝ ∞ T) (hCompact : HasCompactSupport T) (hSupport : tsupport T ⊆ Ω)
    (c : ℂ) :
    let L := fun z => f z * ((fderiv ℝ T z 1 + c * fderiv ℝ T z I) / 2)
    let R := fun z => T z * ((gx z + c * gy z) / 2)
    Integrable L volume ∧ Integrable R volume ∧ (∫ z, L z) = -(∫ z, R z) := by
  let L₁ := fun z => f z * fderiv ℝ T z 1
  let L₂ := fun z => f z * fderiv ℝ T z I
  let R₁ := fun z => T z * gx z
  let R₂ := fun z => T z * gy z
  have hDiff : Continuous (fderiv ℝ T) :=
    (hT.fderiv_right (m := ∞) (by simp)).continuous
  have hLd (v : ℂ) : Integrable (fun z => f z * fderiv ℝ T z v) volume := by
    have hs : Function.support (fun z => fderiv ℝ T z v) ⊆ tsupport T := by
      intro z hz
      by_contra hOff
      exact hz (by
        change fderiv ℝ T z v = 0
        rw [fderiv_of_notMem_tsupport ℝ hOff, IsZeroApply.zero_apply])
    simpa only [mul_comm] using
      test_factor_integrable hf hCompact hSupport (hDiff.clm_apply continuous_const) hs
  have hL₁ : Integrable L₁ volume := hLd 1
  have hL₂ : Integrable L₂ volume := hLd I
  have hR₁ : Integrable R₁ volume :=
    test_factor_integrable hx hCompact hSupport hT.continuous (subset_tsupport T)
  have hR₂ : Integrable R₂ volume :=
    test_factor_integrable hy hCompact hSupport hT.continuous (subset_tsupport T)
  have hX : (∫ z, L₁ z) = -(∫ z, R₁ z) :=
    weakDirDeriv_complex_test hGrad.1 hf hx T hT hCompact hSupport
  have hY : (∫ z, L₂ z) = -(∫ z, R₂ z) :=
    weakDirDeriv_complex_test hGrad.2 hf hy T hT hCompact hSupport
  have hL (z : ℂ) : f z * ((fderiv ℝ T z 1 + c * fderiv ℝ T z I) / 2) =
      (L₁ z + c * L₂ z) / 2 := by dsimp [L₁, L₂]; ring
  have hR (z : ℂ) : T z * ((gx z + c * gy z) / 2) =
      (R₁ z + c * R₂ z) / 2 := by dsimp [R₁, R₂]; ring
  dsimp only
  simp_rw [hL, hR]
  refine ⟨(hL₁.add (hL₂.const_mul c)).div_const 2, (hR₁.add (hR₂.const_mul c)).div_const 2, ?_⟩
  rw [integral_div, integral_div, integral_add hL₁ (hL₂.const_mul c),
    integral_add hR₁ (hR₂.const_mul c), integral_const_mul, integral_const_mul, hX, hY]
  ring

end Bolza.NativeMemberWeylComplexTest
