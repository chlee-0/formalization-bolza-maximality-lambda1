/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.NativeMemberWeylChangeVariables
import Bolza.NativeMemberWeylComplexTest
import Mathlib.Analysis.Complex.CauchyIntegral
import RiemannDynamics.QC.Calculus.WeylLocalTest

noncomputable section
set_option autoImplicit false

namespace Bolza.NativeMemberWeyl

open Complex Filter MeasureTheory Set WPNativeBeltramiDifferential
open scoped ComplexConjugate ContDiff

/-- Extend a test product by zero off the source of the chart. -/
private def sourceTest (ψ : OpenPartialHomeomorph ℂ ℂ) (c φ : ℂ → ℂ) : ℂ → ℂ :=
  ψ.source.indicator (fun z => c z * φ (ψ z))

/-- The inverse image of the target test support is compact inside the
source. This gives a smooth extension for either chart multiplier. -/
private theorem sourceTest_valid (ψ : OpenPartialHomeomorph ℂ ℂ) (c φ : ℂ → ℂ)
    (hψ : ∀ z ∈ ψ.source, ContDiffAt ℝ ∞ ψ z)
    (hc : ∀ z ∈ ψ.source, ContDiffAt ℝ ∞ c z)
    (hφ : ContDiff ℝ ∞ φ) (hCompact : HasCompactSupport φ)
    (hSupport : tsupport φ ⊆ ψ.target) :
    ContDiff ℝ ∞ (sourceTest ψ c φ) ∧ HasCompactSupport (sourceTest ψ c φ) ∧
      tsupport (sourceTest ψ c φ) ⊆ ψ.source := by
  classical
  let K := ψ.symm '' tsupport φ
  have hK : IsCompact K := hCompact.image_of_continuousOn (ψ.symm.continuousOn.mono hSupport)
  have hKsource : K ⊆ ψ.source := by
    rintro z ⟨w, hw, rfl⟩
    exact ψ.symm.map_source (hSupport hw)
  have hKsupport : Function.support (sourceTest ψ c φ) ⊆ K := by
    intro z hz
    have hzSource : z ∈ ψ.source := by
      by_contra h
      exact hz (indicator_of_notMem h _)
    have hne : φ (ψ z) ≠ 0 := by
      intro h
      apply hz
      simp [sourceTest, hzSource, h]
    exact ⟨ψ z, subset_tsupport φ hne, ψ.left_inv hzSource⟩
  have ht : tsupport (sourceTest ψ c φ) ⊆ K := closure_minimal hKsupport hK.isClosed
  refine ⟨?_, hK.of_isClosed_subset (isClosed_tsupport _) ht, ht.trans hKsource⟩
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ ψ.source
  · apply ((hc z hz).mul (hφ.contDiffAt.comp z (hψ z hz))).congr_of_eventuallyEq
    filter_upwards [ψ.open_source.mem_nhds hz] with w hw
    exact indicator_of_mem hw _
  · have hzK : z ∉ K := fun h => hz (hKsource h)
    have hZero : ContDiffAt ℝ ∞ (fun _ : ℂ => (0 : ℂ)) z := contDiffAt_const
    apply hZero.congr_of_eventuallyEq
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hzK] with w hw
    by_contra h
    exact hw (hKsupport h)

/-- On the open source the derivative of the extended test is the derivative
of the original product, so the extension introduces no boundary term. -/
private theorem sourceTest_fderiv (ψ : OpenPartialHomeomorph ℂ ℂ) (c φ : ℂ → ℂ)
    {z : ℂ} (hz : z ∈ ψ.source) :
    fderiv ℝ (sourceTest ψ c φ) z = fderiv ℝ (c * (φ ∘ ψ)) z := by
  apply EventuallyEq.fderiv_eq
  filter_upwards [ψ.open_source.mem_nhds hz] with w hw
  exact indicator_of_mem hw _

/-- Both coefficients used as test multipliers are smooth on a smooth chart. -/
private theorem chart_multipliers_smooth (ψ : ℂ → ℂ) (z : ℂ) (hψ : ContDiffAt ℝ ∞ ψ z) :
    ContDiffAt ℝ ∞ (fun w => linearPart (fderiv ℝ ψ w)) z ∧
      ContDiffAt ℝ ∞ (fun w => antiPart (fderiv ℝ ψ w)) z := by
  have hD : ContDiffAt ℝ ∞ (fderiv ℝ ψ) z := hψ.fderiv_right (by simp)
  have hD₁ : ContDiffAt ℝ ∞ (fun w => fderiv ℝ ψ w 1) z :=
    hD.clm_apply contDiffAt_const
  have hDI : ContDiffAt ℝ ∞ (fun w => I * fderiv ℝ ψ w I) z :=
    contDiffAt_const.mul (hD.clm_apply contDiffAt_const)
  exact ⟨(hD₁.sub hDI).div_const 2, (hD₁.add hDI).div_const 2⟩

set_option maxHeartbeats 1000000 in
/-- The whole-plane weak identity restricts to the chart source after the
test product is extended by zero. -/
private theorem weakWirtinger_source_test (ψ : OpenPartialHomeomorph ℂ ℂ)
    (k φ f gx gy : ℂ → ℂ) (c : ℂ)
    (hψ : ∀ z ∈ ψ.source, ContDiffAt ℝ ∞ ψ z)
    (hk : ∀ z ∈ ψ.source, ContDiffAt ℝ ∞ k z)
    (hφ : ContDiff ℝ ∞ φ) (hCompact : HasCompactSupport φ)
    (hSupport : tsupport φ ⊆ ψ.target)
    (hGrad : RiemannDynamics.HasWeakGradient gx gy f ψ.source)
    (hf : LocallyIntegrableOn f ψ.source) (hx : LocallyIntegrableOn gx ψ.source)
    (hy : LocallyIntegrableOn gy ψ.source) :
    let d := fderiv ℝ (k * (φ ∘ ψ))
    let L := fun z => f z * ((d z 1 + c * d z I) / 2)
    let R := fun z => k z * φ (ψ z) * ((gx z + c * gy z) / 2)
    IntegrableOn L ψ.source ∧ IntegrableOn R ψ.source ∧
      (∫ z in ψ.source, L z) = -(∫ z in ψ.source, R z) := by
  let T := sourceTest ψ k φ
  obtain ⟨hT, hTC, hTS⟩ := sourceTest_valid ψ k φ hψ hk hφ hCompact hSupport
  let LT := fun z => f z * ((fderiv ℝ T z 1 + c * fderiv ℝ T z I) / 2)
  let RT := fun z => T z * ((gx z + c * gy z) / 2)
  have h : Integrable LT volume ∧ Integrable RT volume ∧
      (∫ z, LT z) = -(∫ z, RT z) :=
    NativeMemberWeylComplexTest.weakWirtinger_test hGrad hf hx hy T hT hTC hTS c
  have hLoff (z : ℂ) (hz : z ∉ ψ.source) : LT z = 0 := by
    have hOff : z ∉ tsupport T := fun h => hz (hTS h)
    have hd := fderiv_of_notMem_tsupport ℝ hOff
    simp [LT, hd]
  have hRoff (z : ℂ) (hz : z ∉ ψ.source) : RT z = 0 := by
    simp [RT, T, sourceTest, indicator_of_notMem hz]
  have hL (z : ℂ) (hz : z ∈ ψ.source) : LT z =
      f z * ((fderiv ℝ (k * (φ ∘ ψ)) z 1 + c * fderiv ℝ (k * (φ ∘ ψ)) z I) / 2) := by
    simp only [LT, T, sourceTest_fderiv ψ k φ hz]
  have hR (z : ℂ) (hz : z ∈ ψ.source) : RT z =
      k z * φ (ψ z) * ((gx z + c * gy z) / 2) := by
    simp only [RT, T, sourceTest, indicator_of_mem hz]
  have hMs := ψ.open_source.measurableSet
  refine ⟨(integrableOn_congr_fun hL hMs).mp h.1.integrableOn,
    (integrableOn_congr_fun hR hMs).mp h.2.1.integrableOn, ?_⟩
  rw [← setIntegral_congr_fun hMs hL, ← setIntegral_congr_fun hMs hR,
    setIntegral_eq_integral_of_forall_compl_eq_zero hLoff,
    setIntegral_eq_integral_of_forall_compl_eq_zero hRoff]
  exact h.2.2

set_option maxHeartbeats 1000000 in
/-- Apply integration by parts to the two chart test products using the
genuine source weak gradient. -/
private theorem source_weak_test_ibp (ψ : OpenPartialHomeomorph ℂ ℂ) (f φ gx gy : ℂ → ℂ)
    (hψ : ∀ z ∈ ψ.source, ContDiffAt ℝ ∞ ψ z)
    (hφ : ContDiff ℝ ∞ φ) (hCompact : HasCompactSupport φ)
    (hSupport : tsupport φ ⊆ ψ.target)
    (hGrad : RiemannDynamics.HasWeakGradient gx gy f ψ.source)
    (hf : LocallyIntegrableOn f ψ.source) (hx : LocallyIntegrableOn gx ψ.source)
    (hy : LocallyIntegrableOn gy ψ.source) :
    let a := fun z => linearPart (fderiv ℝ ψ z)
    let b := fun z => antiPart (fderiv ℝ ψ z)
    let χ := φ ∘ ψ
    let fz := fun z => (gx z - I * gy z) / 2
    let fbar := fun z => (gx z + I * gy z) / 2
    (∫ z in ψ.source, f z *
      (antiPart (fderiv ℝ (a * χ) z) - linearPart (fderiv ℝ (b * χ) z))) =
      -(∫ z in ψ.source, χ z * (a z * fbar z - b z * fz z)) := by
  let a := fun z => linearPart (fderiv ℝ ψ z)
  let b := fun z => antiPart (fderiv ℝ ψ z)
  let χ := φ ∘ ψ
  let fz := fun z => (gx z - I * gy z) / 2
  let fbar := fun z => (gx z + I * gy z) / 2
  have hA := weakWirtinger_source_test ψ a φ f gx gy I hψ
    (fun z hz => (chart_multipliers_smooth ψ z (hψ z hz)).1)
    hφ hCompact hSupport hGrad hf hx hy
  have hB := weakWirtinger_source_test ψ b φ f gx gy (-I) hψ
    (fun z hz => (chart_multipliers_smooth ψ z (hψ z hz)).2)
    hφ hCompact hSupport hGrad hf hx hy
  let LA := fun z => f z * antiPart (fderiv ℝ (a * χ) z)
  let LB := fun z => f z * linearPart (fderiv ℝ (b * χ) z)
  let RA := fun z => a z * χ z * fbar z
  let RB := fun z => b z * χ z * fz z
  change IntegrableOn LA ψ.source ∧ IntegrableOn RA ψ.source ∧
    (∫ z in ψ.source, LA z) = -(∫ z in ψ.source, RA z) at hA
  have hB' : IntegrableOn LB ψ.source ∧ IntegrableOn RB ψ.source ∧
      (∫ z in ψ.source, LB z) = -(∫ z in ψ.source, RB z) := by
    simpa only [LB, RB, fz, χ, linearPart, sub_eq_add_neg, neg_mul, Function.comp_apply] using hB
  have hSplit (z : ℂ) : f z *
      (antiPart (fderiv ℝ (a * χ) z) - linearPart (fderiv ℝ (b * χ) z)) =
      LA z - LB z := by dsimp [LA, LB]; ring
  have hCollect (z : ℂ) : χ z * (a z * fbar z - b z * fz z) = RA z - RB z := by
    dsimp [RA, RB]
    ring
  change (∫ z in ψ.source, f z *
    (antiPart (fderiv ℝ (a * χ) z) - linearPart (fderiv ℝ (b * χ) z))) =
      -(∫ z in ψ.source, χ z * (a z * fbar z - b z * fz z))
  simp_rw [hSplit, hCollect]
  rw [integral_sub hA.1 hB'.1, integral_sub hA.2.1 hB'.2.1, hA.2.2, hB'.2.2]
  ring

/-- A weak test integral on the chart target supplies the whole-plane test
required by local Weyl, since the derivative vanishes off the test support. -/
private theorem analyticOnNhd_of_chart_tests (ψ : OpenPartialHomeomorph ℂ ℂ) (f : ℂ → ℂ)
    (hf : ContinuousOn f ψ.source)
    (hTest : ∀ φ : ℂ → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ ψ.target →
      (∫ w in ψ.target, f (ψ.symm w) * antiPart (fderiv ℝ φ w)) = 0) :
    AnalyticOnNhd ℂ (f ∘ ψ.symm) ψ.target := by
  have hCont : ContinuousOn (f ∘ ψ.symm) ψ.target :=
    hf.comp ψ.symm.continuousOn (fun _ hw => ψ.symm.map_source hw)
  apply DifferentiableOn.analyticOnNhd _ ψ.open_target
  apply RiemannDynamics.weyl_lemma_on_of_test ψ.open_target hCont
  intro φ hφ hCompact hSupport
  have hOff (w : ℂ) (hw : w ∉ ψ.target) :
      RiemannDynamics.dzbar φ w * (f ∘ ψ.symm) w = 0 := by
    have hD : fderiv ℝ φ w = 0 := by
      by_contra h
      exact hw (hSupport (support_fderiv_subset ℝ (Function.mem_support.mpr h)))
    simp [RiemannDynamics.dzbar, hD]
  have hWirtinger (w : ℂ) : RiemannDynamics.dzbar φ w = antiPart (fderiv ℝ φ w) := by
    unfold RiemannDynamics.dzbar antiPart
    ring
  calc
    _ = ∫ w in ψ.target, RiemannDynamics.dzbar φ w * (f ∘ ψ.symm) w :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero (s := ψ.target) hOff).symm
    _ = 0 := by
      simpa only [hWirtinger, Function.comp_apply, mul_comm] using
        hTest φ hφ hCompact hSupport

/-- A continuous weak solution transfers to a holomorphic function through
a smooth positively oriented chart with the same pointwise coefficient. -/
theorem analyticOnNhd_transition_of_weak_beltrami (ψ : OpenPartialHomeomorph ℂ ℂ)
    (f μ gx gy : ℂ → ℂ)
    (hf : ContinuousOn f ψ.source)
    (hψ : ∀ z ∈ ψ.source, ContDiffAt ℝ ∞ ψ z)
    (hJ : ∀ z ∈ ψ.source, 0 < realDet (fderiv ℝ ψ z))
    (hChart : ∀ z ∈ ψ.source, antiPart (fderiv ℝ ψ z) = μ z * linearPart (fderiv ℝ ψ z))
    (hGrad : RiemannDynamics.HasWeakGradient gx gy f ψ.source)
    (hx : LocallyIntegrableOn gx ψ.source) (hy : LocallyIntegrableOn gy ψ.source)
    (hWeak : ∀ᵐ z ∂(volume.restrict ψ.source),
      (gx z + I * gy z) / 2 = μ z * ((gx z - I * gy z) / 2)) :
    AnalyticOnNhd ℂ (f ∘ ψ.symm) ψ.target := by
  apply analyticOnNhd_of_chart_tests ψ f hf
  intro φ hφ hCompact hSupport
  exact NativeMemberWeylChangeVariables.weak_test_zero ψ f φ μ
    (fun z => (gx z - I * gy z) / 2) (fun z => (gx z + I * gy z) / 2)
    (fun z hz => (hψ z hz).of_le (by simp))
    (fun w _ => hφ.differentiable (by simp) w) hJ hChart hWeak
    (source_weak_test_ibp ψ f φ gx gy hψ hφ hCompact hSupport hGrad
      (hf.locallyIntegrableOn ψ.open_source.measurableSet) hx hy)

end Bolza.NativeMemberWeyl
