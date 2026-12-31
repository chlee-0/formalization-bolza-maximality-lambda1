/-
Copyright (c) 2026 Will (Ziang) Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will (Ziang) Li
-/
import Bolza.PaperSkeleton.ThetaChart.QCConformalComposition
import Bolza.PaperSkeleton.ThetaChart.QCRemovablePoint
import RiemannDynamics.QC.LengthArea.CurveModulus
import RiemannDynamics.QC.LengthArea.Mollification

/-! The inversion transport from RiemannDynamics `afb723fcbf6c`. The proof
uses planar quasiconformality, conformal change of variables and point removal. -/

open MeasureTheory Filter Set RiemannDynamics
open scoped ENNReal NNReal Topology

namespace Bolza.PaperSkeleton.ThetaChart.QCInversionTransport

/-- Conjugation of a quasiconformal plane map `h` by the inversion `z ↦ -1/z`, renormalized
so that `0 ↦ 0`: the map `z ↦ (h(-1/z) - h(0))⁻¹` extended by `0 ↦ 0`. It is again a plane
homeomorphism, quasiconformal with the pulled-back coefficient. -/
noncomputable def inversionTransport (h : ℂ → ℂ) (z : ℂ) : ℂ :=
  if z = 0 then 0 else (h (-1 / z) - h 0)⁻¹

set_option maxHeartbeats 2500000 in
/-- The inversion transport of a quasiconformal map is quasiconformal, with a coefficient of
no larger essential supremum satisfying the pullback law
`μ_G(z) z̄² = μ_h(-1/z) z²` almost everywhere. -/
theorem exists_isQCAnalytic_inversionTransport {h : ℂ → ℂ} {bh : BeltramiCoeff}
    (hh : IsQCAnalytic h bh) :
    ∃ bG : BeltramiCoeff, bG.normInf ≤ bh.normInf ∧
      IsQCAnalytic (inversionTransport h) bG ∧
      ∀ᵐ z : ℂ, bG.μ z * (starRingEnd ℂ z) ^ 2 = bh.μ (-1 / z) * z ^ 2 := by
  classical
  -- ==== basic data of `h` ====
  have hhomeo : IsHomeomorph h := hh.1.1
  have hinj : Function.Injective h := hhomeo.injective
  have hcont : Continuous h := hhomeo.continuous
  have hdeth : ∀ᵐ ζ : ℂ, 0 < (fderiv ℝ h ζ).det := hh.1.2
  have hdiffh : ∀ᵐ ζ : ℂ, DifferentiableAt ℝ h ζ := hh.ae_differentiableAt
  -- ==== pointwise basics of the transported map ====
  have hG0 : inversionTransport h 0 = 0 := by simp [inversionTransport]
  have hGapp : ∀ z : ℂ, z ≠ 0 → inversionTransport h z = (h (-z⁻¹) - h 0)⁻¹ := by
    intro z hz
    simp only [inversionTransport, if_neg hz, neg_div, one_div]
  have hden : ∀ z : ℂ, z ≠ 0 → h (-z⁻¹) - h 0 ≠ 0 := by
    intro z hz
    have h1 : -z⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hz)
    exact sub_ne_zero.mpr fun hEq => h1 (hinj hEq)
  have hGne : ∀ z : ℂ, z ≠ 0 → inversionTransport h z ≠ 0 := by
    intro z hz
    rw [hGapp z hz]
    exact inv_ne_zero (hden z hz)
  -- ==== `inversionTransport h` is a homeomorphism of the plane ====
  have hGhomeo : IsHomeomorph (inversionTransport h) := by
    set W : ℂ ≃ₜ ℂ := hhomeo.homeomorph h
    have hWap : ∀ z, W z = h z := fun z => IsHomeomorph.homeomorph_apply h hhomeo z
    have hWs : ∀ u, h (W.symm u) = u := fun u => by
      rw [← hWap (W.symm u)]; exact W.apply_symm_apply u
    have hsW : ∀ z, W.symm (h z) = z := fun z => by
      rw [← hWap z]; exact W.symm_apply_apply z
    -- the inverse map
    set Ginv : ℂ → ℂ := fun v => if v = 0 then 0 else -(W.symm (v⁻¹ + h 0))⁻¹ with hGinv
    have hleft : ∀ z, Ginv (inversionTransport h z) = z := by
      intro z
      by_cases hz : z = 0
      · subst hz; rw [hG0]; simp [hGinv]
      · have hFne := hGne z hz
        rw [hGinv]
        simp only [if_neg hFne]
        rw [hGapp z hz, inv_inv, sub_add_cancel, hsW]
        rw [inv_neg, inv_inv, neg_neg]
    have hright : ∀ v, inversionTransport h (Ginv v) = v := by
      intro v
      by_cases hv : v = 0
      · subst hv; simp [hGinv, hG0]
      · have hvinv : v⁻¹ ≠ 0 := inv_ne_zero hv
        set u : ℂ := W.symm (v⁻¹ + h 0) with hu
        have hwu : h u = v⁻¹ + h 0 := hWs _
        have hu0 : u ≠ 0 := by
          intro hEq
          rw [hEq] at hwu
          exact hvinv (by linear_combination -hwu)
        have hGv : Ginv v = -u⁻¹ := by rw [hGinv]; simp only [if_neg hv]; rw [← hu]
        have hGvne : Ginv v ≠ 0 := by
          rw [hGv]; exact neg_ne_zero.mpr (inv_ne_zero hu0)
        rw [hGapp _ hGvne, hGv]
        rw [inv_neg, inv_inv, neg_neg, hwu]
        rw [add_sub_cancel_right, inv_inv]
    -- continuity of the transported map off the puncture
    have hcont_ne : ∀ z : ℂ, z ≠ 0 → ContinuousAt (inversionTransport h) z := by
      intro z hz
      have hev : (fun z' : ℂ => (h (-z'⁻¹) - h 0)⁻¹) =ᶠ[𝓝 z] inversionTransport h := by
        have hnb : ∀ᶠ z' in 𝓝 z, z' ≠ 0 := isOpen_compl_singleton.eventually_mem hz
        filter_upwards [hnb] with z' hz'
        rw [hGapp z' hz']
      have hbase : ContinuousAt (fun z' : ℂ => (h (-z'⁻¹) - h 0)⁻¹) z := by
        have h1 : ContinuousAt (fun z' : ℂ => -z'⁻¹) z := (continuousAt_inv₀ hz).neg
        have h2 : ContinuousAt (fun z' : ℂ => h (-z'⁻¹) - h 0) z :=
          ((hcont.continuousAt).comp h1).sub continuousAt_const
        exact h2.inv₀ (hden z hz)
      exact hbase.congr hev
    -- continuity at the puncture, via properness
    have hw_cobounded : Tendsto h (Bornology.cobounded ℂ) (Bornology.cobounded ℂ) := by
      rw [Metric.cobounded_eq_cocompact]
      have := W.toCocompactMap.cocompact_tendsto'
      exact this.congr hWap
    have hsub_cobounded :
        Tendsto (fun x : ℂ => x - h 0) (Bornology.cobounded ℂ) (Bornology.cobounded ℂ) := by
      rw [Metric.cobounded_eq_cocompact]
      exact (Homeomorph.subRight (h 0)).toCocompactMap.cocompact_tendsto'
    have hcont_zero : ContinuousAt (inversionTransport h) 0 := by
      have hpunct : Tendsto (inversionTransport h) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
        have h1 : Tendsto (fun z : ℂ => -z⁻¹) (𝓝[≠] (0 : ℂ)) (Bornology.cobounded ℂ) := by
          have := (tendsto_mul_left_cobounded (a := (-1 : ℂ)) (by norm_num)).comp
            tendsto_inv₀_nhdsNE_zero
          refine this.congr fun z => ?_
          simp [Function.comp]
        have h2 : Tendsto (fun z : ℂ => h (-z⁻¹) - h 0) (𝓝[≠] (0 : ℂ))
            (Bornology.cobounded ℂ) := hsub_cobounded.comp (hw_cobounded.comp h1)
        have h3 : Tendsto (fun z : ℂ => (h (-z⁻¹) - h 0)⁻¹) (𝓝[≠] (0 : ℂ)) (𝓝 0) :=
          tendsto_inv₀_cobounded.comp h2
        refine h3.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with z hz
        rw [hGapp z hz]
      have hpure : Tendsto (inversionTransport h) (pure (0 : ℂ)) (𝓝 0) := by
        have := tendsto_pure_nhds (inversionTransport h) 0
        rwa [hG0] at this
      have key : Tendsto (inversionTransport h) (𝓝[≠] (0 : ℂ) ⊔ pure 0) (𝓝 0) :=
        tendsto_sup.mpr ⟨hpunct, hpure⟩
      rw [nhdsNE_sup_pure] at key
      unfold ContinuousAt
      rwa [hG0]
    -- continuity of the inverse off the puncture
    have hGcont_ne : ∀ v : ℂ, v ≠ 0 → ContinuousAt Ginv v := by
      intro v hv
      have hvinv : v⁻¹ ≠ 0 := inv_ne_zero hv
      have hune : W.symm (v⁻¹ + h 0) ≠ 0 := by
        intro hEq
        have hwu : h (W.symm (v⁻¹ + h 0)) = v⁻¹ + h 0 := hWs _
        rw [hEq] at hwu
        exact hvinv (by linear_combination -hwu)
      have hev : (fun v' : ℂ => -(W.symm (v'⁻¹ + h 0))⁻¹) =ᶠ[𝓝 v] Ginv := by
        have hnb : ∀ᶠ v' in 𝓝 v, v' ≠ 0 := isOpen_compl_singleton.eventually_mem hv
        filter_upwards [hnb] with v' hv'
        rw [hGinv]; simp only [if_neg hv']
      have hbase : ContinuousAt (fun v' : ℂ => -(W.symm (v'⁻¹ + h 0))⁻¹) v := by
        have h1 : ContinuousAt (fun v' : ℂ => v'⁻¹ + h 0) v :=
          (continuousAt_inv₀ hv).add continuousAt_const
        have h2 : ContinuousAt (fun v' : ℂ => W.symm (v'⁻¹ + h 0)) v :=
          (W.continuous_symm.continuousAt).comp h1
        exact (h2.inv₀ hune).neg
      exact hbase.congr hev
    -- continuity of the inverse at the puncture
    have hWsymm_cobounded :
        Tendsto (⇑W.symm) (Bornology.cobounded ℂ) (Bornology.cobounded ℂ) := by
      rw [Metric.cobounded_eq_cocompact]
      exact W.symm.toCocompactMap.cocompact_tendsto'
    have hGcont_zero : ContinuousAt Ginv 0 := by
      have hGinv0 : Ginv 0 = 0 := by simp [hGinv]
      have hpunct : Tendsto Ginv (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
        have h1 : Tendsto (fun v : ℂ => v⁻¹ + h 0) (𝓝[≠] (0 : ℂ))
            (Bornology.cobounded ℂ) := by
          have hadd : Tendsto (fun x : ℂ => x + h 0) (Bornology.cobounded ℂ)
              (Bornology.cobounded ℂ) := by
            rw [Metric.cobounded_eq_cocompact]
            exact (Homeomorph.addRight (h 0)).toCocompactMap.cocompact_tendsto'
          exact hadd.comp tendsto_inv₀_nhdsNE_zero
        have h2 : Tendsto (fun v : ℂ => W.symm (v⁻¹ + h 0)) (𝓝[≠] (0 : ℂ))
            (Bornology.cobounded ℂ) := hWsymm_cobounded.comp h1
        have h3 : Tendsto (fun v : ℂ => -(W.symm (v⁻¹ + h 0))⁻¹) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
          have := (tendsto_inv₀_cobounded.comp h2).neg
          simpa using this
        refine h3.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with v hv
        rw [hGinv]; simp only [if_neg (show v ≠ 0 by simpa using hv)]
      have hpure : Tendsto Ginv (pure (0 : ℂ)) (𝓝 0) := by
        have := tendsto_pure_nhds Ginv 0
        rwa [hGinv0] at this
      have key : Tendsto Ginv (𝓝[≠] (0 : ℂ) ⊔ pure 0) (𝓝 0) :=
        tendsto_sup.mpr ⟨hpunct, hpure⟩
      rw [nhdsNE_sup_pure] at key
      unfold ContinuousAt
      rwa [hGinv0]
    have hFcont : Continuous (inversionTransport h) := by
      rw [continuous_iff_continuousAt]
      intro z
      by_cases hz : z = 0
      · subst hz; exact hcont_zero
      · exact hcont_ne z hz
    have hGicont : Continuous Ginv := by
      rw [continuous_iff_continuousAt]
      intro v
      by_cases hv : v = 0
      · subst hv; exact hGcont_zero
      · exact hGcont_ne v hv
    exact Homeomorph.isHomeomorph
      { toFun := inversionTransport h
        invFun := Ginv
        left_inv := hleft
        right_inv := hright
        continuous_toFun := hFcont
        continuous_invFun := hGicont }
  -- ==== canonical weak partial derivatives of `h` ====
  obtain ⟨hhL2, gx0, gy0, ⟨hwx0, hwy0⟩, hgx0L2, hgy0L2⟩ := hh.2.1
  have hgx0L2' : MemLpLocOn gx0 2 Set.univ := hgx0L2
  have hgy0L2' : MemLpLocOn gy0 2 Set.univ := hgy0L2
  have hL2toLoc : ∀ {g0 : ℂ → ℂ}, MemLpLocOn g0 2 Set.univ →
      LocallyIntegrableOn g0 Set.univ := by
    intro g0 hg0
    rw [locallyIntegrableOn_univ, locallyIntegrable_iff]
    intro k hk
    have : IsFiniteMeasure (volume.restrict k) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hk.measure_lt_top⟩
    exact memLp_one_iff_integrable.mp
      ((hg0 k (Set.subset_univ _) hk).mono_exponent (by norm_num))
  have hfloc : LocallyIntegrable h := hcont.locallyIntegrable
  have haex : ∀ᵐ ζ : ℂ, (fderiv ℝ h ζ) 1 = gx0 ζ :=
    fderiv_ae_eq_weakDirDeriv hwx0 (hL2toLoc hgx0L2') hdiffh (Or.inl rfl) hfloc
  have haey : ∀ᵐ ζ : ℂ, (fderiv ℝ h ζ) Complex.I = gy0 ζ :=
    fderiv_ae_eq_weakDirDeriv hwy0 (hL2toLoc hgy0L2') hdiffh (Or.inr rfl) hfloc
  set px : ℂ → ℂ := fun ζ => (fderiv ℝ h ζ) 1 with hpx
  set py : ℂ → ℂ := fun ζ => (fderiv ℝ h ζ) Complex.I with hpy
  have hwx : HasWeakDirDeriv 1 px h Set.univ := by
    intro φ hφ hφc hφs
    rw [hwx0 φ hφ hφc hφs]
    refine neg_inj.mpr (integral_congr_ae ?_)
    filter_upwards [haex] with ζ hζ
    simp only [hpx]
    rw [hζ]
  have hwy : HasWeakDirDeriv Complex.I py h Set.univ := by
    intro φ hφ hφc hφs
    rw [hwy0 φ hφ hφc hφs]
    refine neg_inj.mpr (integral_congr_ae ?_)
    filter_upwards [haey] with ζ hζ
    simp only [hpy]
    rw [hζ]
  have hpxL2 : MemLpLocOn px 2 Set.univ := by
    intro K hKu hKc
    refine (hgx0L2' K hKu hKc).ae_eq ?_
    refine ae_restrict_of_ae ?_
    filter_upwards [haex] with ζ hζ
    simp only [hpx]
    exact hζ.symm
  have hpyL2 : MemLpLocOn py 2 Set.univ := by
    intro K hKu hKc
    refine (hgy0L2' K hKu hKc).ae_eq ?_
    refine ae_restrict_of_ae ?_
    filter_upwards [haey] with ζ hζ
    simp only [hpy]
    exact hζ.symm
  have hpxmeas : Measurable px := by
    rw [hpx]
    exact measurable_fderiv_apply_const ℝ h 1
  have hpymeas : Measurable py := by
    rw [hpy]
    exact measurable_fderiv_apply_const ℝ h Complex.I
  -- ==== transport of null sets and a.e. facts through the inversion ====
  have himgnull : ∀ N : Set ℂ, volume N = 0 →
      volume ((fun z : ℂ => -z⁻¹) '' (N ∩ {(0 : ℂ)}ᶜ)) = 0 := by
    intro N hN
    have hsub : (fun z : ℂ => -z⁻¹) '' (N ∩ {(0 : ℂ)}ᶜ)
        ⊆ (fun z : ℂ => -z⁻¹) '' (toMeasurable volume N ∩ {(0 : ℂ)}ᶜ) :=
      Set.image_mono (Set.inter_subset_inter_left _ (subset_toMeasurable _ _))
    refine measure_mono_null hsub ?_
    have hSmeas : MeasurableSet (toMeasurable volume N ∩ {(0 : ℂ)}ᶜ) :=
      (measurableSet_toMeasurable _ _).inter isOpen_compl_singleton.measurableSet
    have hSnull : volume (toMeasurable volume N ∩ {(0 : ℂ)}ᶜ) = 0 := by
      refine le_antisymm (le_trans (measure_mono Set.inter_subset_left) ?_) (zero_le)
      rw [measure_toMeasurable]
      exact hN.le
    have hfd : ∀ z ∈ toMeasurable volume N ∩ {(0 : ℂ)}ᶜ,
        HasFDerivWithinAt (fun z' : ℂ => -z'⁻¹) (fderiv ℝ (fun z' : ℂ => -z'⁻¹) z)
          (toMeasurable volume N ∩ {(0 : ℂ)}ᶜ) z := by
      intro z hz
      have hz' : z ≠ 0 := by simpa using hz.2
      have hder : HasDerivAt (fun z' : ℂ => -z'⁻¹) ((z ^ 2)⁻¹) z := by
        simpa using! (hasDerivAt_inv hz').neg
      exact ((hder.complexToReal_fderiv).differentiableAt.hasFDerivAt).hasFDerivWithinAt
    have hinjOn : Set.InjOn (fun z' : ℂ => -z'⁻¹)
        (toMeasurable volume N ∩ {(0 : ℂ)}ᶜ) :=
      fun x _ y _ hxy => inv_injective (neg_injective hxy)
    have hcov := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hSmeas hfd hinjOn
      (fun _ => (1 : ℝ≥0∞))
    rw [setLIntegral_one, setLIntegral_measure_zero _ _ hSnull] at hcov
    exact hcov
  have haeInv : ∀ P : ℂ → Prop, (∀ᵐ ζ : ℂ, P ζ) → ∀ᵐ z : ℂ, z ≠ 0 → P (-z⁻¹) := by
    intro P hP
    rw [ae_iff] at hP ⊢
    refine measure_mono_null ?_ (himgnull _ hP)
    intro z hz
    simp only [Set.mem_ofPred_eq] at hz
    rw [Classical.not_imp] at hz
    refine ⟨-z⁻¹, ⟨hz.2, ?_⟩, ?_⟩
    · simpa using neg_ne_zero.mpr (inv_ne_zero hz.1)
    · change -(-z⁻¹)⁻¹ = z
      rw [inv_neg, inv_inv, neg_neg]
  have hμbound : ∀ᵐ ζ : ℂ, ‖bh.μ ζ‖ ≤ bh.normInf := by
    have htop : eLpNormEssSup bh.μ volume ≠ ⊤ := (lt_of_lt_of_le bh.bound le_top).ne
    filter_upwards [ae_le_eLpNormEssSup (f := bh.μ) (μ := volume)] with ζ hζ
    have hle : ENNReal.ofReal ‖bh.μ ζ‖ ≤ eLpNormEssSup bh.μ volume := by
      rw [ofReal_norm]
      exact hζ
    exact (ENNReal.ofReal_le_iff_le_toReal htop).mp hle
  have hne0 : ∀ᵐ z : ℂ, z ≠ 0 := by
    rw [ae_iff]
    simp only [not_not, Set.ofPred_eq_eq_singleton]
    exact measure_singleton 0
  -- ==== the transported Beltrami coefficient ====
  set μG : ℂ → ℂ :=
    fun z => if z = 0 then 0 else bh.μ (-z⁻¹) * z ^ 2 / (starRingEnd ℂ z) ^ 2 with hμG
  have hinvmeas : Measurable fun u : ℂ => u⁻¹ := by
    refine measurable_of_continuousOn_compl_singleton 0 ?_
    intro u hu
    exact (continuousAt_inv₀ (by simpa using hu)).continuousWithinAt
  have hφmeas : Measurable fun z : ℂ => -z⁻¹ := hinvmeas.neg
  have hμGmeas : Measurable μG := by
    rw [hμG]
    refine Measurable.ite measurableSet_eq measurable_const ?_
    exact ((bh.measurable.comp hφmeas).mul ((continuous_pow 2).measurable)).mul
      (hinvmeas.comp ((Complex.continuous_conj.pow 2).measurable))
  -- ==== the chain-rule derivative candidates ====
  set GF : ℂ → ℂ → ℂ := fun v z =>
    -(((h (-z⁻¹) - h 0) ^ 2)⁻¹) *
      (((v * (z ^ 2)⁻¹).re : ℂ) * px (-z⁻¹) + ((v * (z ^ 2)⁻¹).im : ℂ) * py (-z⁻¹)) with hGF
  -- ==== master pointwise block ====
  have hgood : ∀ᵐ z : ℂ, z ≠ 0 → (0 < (fderiv ℝ h (-z⁻¹)).det ∧
      dzbar h (-z⁻¹) = bh.μ (-z⁻¹) * dz h (-z⁻¹) ∧ ‖bh.μ (-z⁻¹)‖ ≤ bh.normInf) :=
    haeInv _ (hdeth.and (hh.2.2.and hμbound))
  have hkey : ∀ᵐ z : ℂ,
      0 < (fderiv ℝ (inversionTransport h) z).det ∧
      dzbar (inversionTransport h) z = μG z * dz (inversionTransport h) z ∧
      ∀ v : ℂ, ‖v‖ = 1 →
        ‖GF v z‖ ^ 2 ≤ bh.K * (fderiv ℝ (inversionTransport h) z).det := by
    filter_upwards [hgood, hne0] with z hgz hz0
    obtain ⟨hdet0, hbeltζ, hbndζ⟩ := hgz hz0
    have hzinv0 : -z⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hz0)
    have hz2 : z ^ 2 ≠ 0 := pow_ne_zero 2 hz0
    have hwdiff : DifferentiableAt ℝ h (-z⁻¹) := by
      by_contra hnd
      rw [fderiv_zero_of_not_differentiableAt hnd] at hdet0
      simp [ContinuousLinearMap.det] at hdet0
    have hm₁der : HasDerivAt (fun z' : ℂ => -z'⁻¹) ((z ^ 2)⁻¹) z := by
      simpa using! (hasDerivAt_inv hz0).neg
    have hm₁C : DifferentiableAt ℂ (fun z' : ℂ => -z'⁻¹) z := hm₁der.differentiableAt
    have hm₁R : DifferentiableAt ℝ (fun z' : ℂ => -z'⁻¹) z :=
      (hm₁der.complexToReal_fderiv).differentiableAt
    set gc : ℂ → ℂ := fun z' => h (-z'⁻¹) with hgc
    have hgcz : gc z = h (-z⁻¹) := by rw [hgc]
    have hgdiff : DifferentiableAt ℝ gc z := by
      rw [hgc]
      exact hwdiff.comp z hm₁R
    have hgz_ne : gc z ≠ h 0 := by
      rw [hgcz]
      exact fun hEq => hzinv0 (hinj hEq)
    have hm₂der : HasDerivAt (fun u : ℂ => (u - h 0)⁻¹)
        (-(((gc z - h 0) ^ 2)⁻¹)) (gc z) := by
      have hsub : HasDerivAt (fun u : ℂ => u - h 0) 1 (gc z) := by
        simpa using (hasDerivAt_id (gc z)).sub_const (h 0)
      simpa using! (hasDerivAt_inv (sub_ne_zero.mpr hgz_ne)).comp (gc z) hsub
    have hm₂C : DifferentiableAt ℂ (fun u : ℂ => (u - h 0)⁻¹) (gc z) :=
      hm₂der.differentiableAt
    have hm₂R : DifferentiableAt ℝ (fun u : ℂ => (u - h 0)⁻¹) (gc z) :=
      (hm₂der.complexToReal_fderiv).differentiableAt
    have hev : inversionTransport h =ᶠ[𝓝 z] fun z' => (gc z' - h 0)⁻¹ := by
      have hnb : ∀ᶠ z' in 𝓝 z, z' ≠ 0 := isOpen_compl_singleton.eventually_mem hz0
      filter_upwards [hnb] with z' hz'
      rw [hGapp z' hz', hgc]
    have hfeq : fderiv ℝ (inversionTransport h) z
        = fderiv ℝ (fun z' => ((gc z' - h 0)⁻¹ : ℂ)) z := hev.fderiv_eq
    have hm₁dzbar : dzbar (fun z' : ℂ => -z'⁻¹) z = 0 :=
      dzbar_eq_zero_of_differentiableAt hm₁C
    have hm₁dz : dz (fun z' : ℂ => -z'⁻¹) z = (z ^ 2)⁻¹ := by
      rw [dz_eq_deriv_of_differentiableAt hm₁C]
      exact hm₁der.deriv
    have hgdz : dz gc z = dz h (-z⁻¹) * (z ^ 2)⁻¹ := by
      rw [hgc, dz_comp hm₁R hwdiff, hm₁dzbar, hm₁dz]
      simp
    have hgdzbar : dzbar gc z = dzbar h (-z⁻¹) * (starRingEnd ℂ) ((z ^ 2)⁻¹) := by
      rw [hgc, dzbar_comp hm₁R hwdiff, hm₁dzbar, hm₁dz]
      simp
    have hm₂dzbar : dzbar (fun u : ℂ => (u - h 0)⁻¹) (gc z) = 0 :=
      dzbar_eq_zero_of_differentiableAt hm₂C
    have hm₂dz : dz (fun u : ℂ => (u - h 0)⁻¹) (gc z) = -(((gc z - h 0) ^ 2)⁻¹) := by
      rw [dz_eq_deriv_of_differentiableAt hm₂C]
      exact hm₂der.deriv
    have hdzG : dz (inversionTransport h) z
        = -(((gc z - h 0) ^ 2)⁻¹) * (dz h (-z⁻¹) * (z ^ 2)⁻¹) := by
      have hF : dz (fun z' => ((gc z' - h 0)⁻¹ : ℂ)) z
          = -(((gc z - h 0) ^ 2)⁻¹) * (dz h (-z⁻¹) * (z ^ 2)⁻¹) := by
        rw [dz_comp hgdiff hm₂R, hm₂dzbar, hm₂dz, hgdz]
        simp
      unfold dz
      rw [hfeq]
      exact hF
    have hdzbarG : dzbar (inversionTransport h) z
        = -(((gc z - h 0) ^ 2)⁻¹) * (dzbar h (-z⁻¹) * (starRingEnd ℂ) ((z ^ 2)⁻¹)) := by
      have hF : dzbar (fun z' => ((gc z' - h 0)⁻¹ : ℂ)) z
          = -(((gc z - h 0) ^ 2)⁻¹) * (dzbar h (-z⁻¹) * (starRingEnd ℂ) ((z ^ 2)⁻¹)) := by
        rw [dzbar_comp hgdiff hm₂R, hm₂dzbar, hm₂dz, hgdzbar]
        simp
      unfold dzbar
      rw [hfeq]
      exact hF
    have hdet_h : 0 < ‖dz h (-z⁻¹)‖ ^ 2 - ‖dzbar h (-z⁻¹)‖ ^ 2 := by
      rw [← det_fderiv_eq_wirtinger]
      exact hdet0
    have hc₂ : (0 : ℝ) < ‖-(((gc z - h 0) ^ 2)⁻¹)‖ := by
      rw [norm_pos_iff]
      exact neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr hgz_ne)))
    have hc₁ : (0 : ℝ) < ‖(z ^ 2)⁻¹‖ := by
      rw [norm_pos_iff]
      exact inv_ne_zero hz2
    have hnormconj : ‖(starRingEnd ℂ) ((z ^ 2)⁻¹)‖ = ‖(z ^ 2)⁻¹‖ := by simp
    have hdetval : (fderiv ℝ (inversionTransport h) z).det
        = (‖-(((gc z - h 0) ^ 2)⁻¹)‖ * ‖(z ^ 2)⁻¹‖) ^ 2 *
          (‖dz h (-z⁻¹)‖ ^ 2 - ‖dzbar h (-z⁻¹)‖ ^ 2) := by
      rw [det_fderiv_eq_wirtinger, hdzG, hdzbarG, norm_mul, norm_mul, norm_mul, norm_mul,
        hnormconj]
      ring
    have hrepr : ∀ a : ℂ, (a.re : ℂ) * px (-z⁻¹) + (a.im : ℂ) * py (-z⁻¹)
        = dz h (-z⁻¹) * a + dzbar h (-z⁻¹) * (starRingEnd ℂ) a := by
      intro a
      have hca : (starRingEnd ℂ) a = (a.re : ℂ) - (a.im : ℂ) * Complex.I := by
        simp [Complex.ext_iff]
      have ha : a = (a.re : ℂ) + (a.im : ℂ) * Complex.I := (Complex.re_add_im a).symm
      simp only [hpx, hpy, dz, dzbar]
      linear_combination (-(1 / 2 : ℂ) * ((fderiv ℝ h (-z⁻¹)) 1
            - Complex.I * (fderiv ℝ h (-z⁻¹)) Complex.I)) * ha
        + (-(1 / 2 : ℂ) * ((fderiv ℝ h (-z⁻¹)) 1
            + Complex.I * (fderiv ℝ h (-z⁻¹)) Complex.I)) * hca
        + ((a.im : ℂ) * (fderiv ℝ h (-z⁻¹)) Complex.I) * Complex.I_mul_I
    refine ⟨?_, ?_, ?_⟩
    · rw [hdetval]
      exact mul_pos (pow_pos (mul_pos hc₂ hc₁) 2) hdet_h
    · have hcz : (starRingEnd ℂ) z ≠ 0 := by simpa using hz0
      have hczp : (starRingEnd ℂ) z ^ 2 ≠ 0 := pow_ne_zero 2 hcz
      have hgcne : (gc z - h 0) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hgz_ne)
      rw [hdzbarG, hdzG, hbeltζ]
      simp only [hμG, if_neg hz0]
      rw [map_inv₀, map_pow]
      field_simp
    · intro v hv
      have hval : GF v z = -(((gc z - h 0) ^ 2)⁻¹) *
          (dz h (-z⁻¹) * (v * (z ^ 2)⁻¹)
            + dzbar h (-z⁻¹) * (starRingEnd ℂ) (v * (z ^ 2)⁻¹)) := by
        simp only [hGF]
        rw [hrepr (v * (z ^ 2)⁻¹), hgcz]
      rw [hval]
      have hnorma : ‖v * (z ^ 2)⁻¹‖ = ‖(z ^ 2)⁻¹‖ := by
        rw [norm_mul, hv, one_mul]
      have hnormca : ‖(starRingEnd ℂ) (v * (z ^ 2)⁻¹)‖ = ‖(z ^ 2)⁻¹‖ := by
        rw [← hnorma]
        simp
      set D : ℝ := ‖dz h (-z⁻¹)‖ with hDdef
      set E : ℝ := ‖dzbar h (-z⁻¹)‖ with hEdef
      have hED : E ≤ bh.normInf * D := by
        rw [hEdef, hDdef, hbeltζ, norm_mul]
        exact mul_le_mul_of_nonneg_right hbndζ (norm_nonneg _)
      have hD0 : 0 ≤ D := by rw [hDdef]; exact norm_nonneg _
      have hE0 : 0 ≤ E := by rw [hEdef]; exact norm_nonneg _
      have hcore : (D + E) ^ 2 ≤ bh.K * (D ^ 2 - E ^ 2) := by
        have hKdef : bh.K = (1 + bh.normInf) / (1 - bh.normInf) := rfl
        have hk1 : bh.normInf < 1 := bh.normInf_lt_one
        rw [hKdef, div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
        nlinarith [mul_nonneg (sub_nonneg.mpr hED) (add_nonneg hD0 hE0)]
      calc ‖-(((gc z - h 0) ^ 2)⁻¹) *
            (dz h (-z⁻¹) * (v * (z ^ 2)⁻¹)
              + dzbar h (-z⁻¹) * (starRingEnd ℂ) (v * (z ^ 2)⁻¹))‖ ^ 2
          ≤ (‖-(((gc z - h 0) ^ 2)⁻¹)‖ * (‖(z ^ 2)⁻¹‖ * (D + E))) ^ 2 := by
            refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
            rw [norm_mul]
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            calc ‖dz h (-z⁻¹) * (v * (z ^ 2)⁻¹)
                  + dzbar h (-z⁻¹) * (starRingEnd ℂ) (v * (z ^ 2)⁻¹)‖
                ≤ ‖dz h (-z⁻¹) * (v * (z ^ 2)⁻¹)‖
                  + ‖dzbar h (-z⁻¹) * (starRingEnd ℂ) (v * (z ^ 2)⁻¹)‖ :=
                  norm_add_le _ _
              _ = D * ‖(z ^ 2)⁻¹‖ + E * ‖(z ^ 2)⁻¹‖ := by
                  rw [norm_mul (dz h (-z⁻¹)), norm_mul (dzbar h (-z⁻¹)), hnorma, hnormca,
                    hDdef, hEdef]
              _ = ‖(z ^ 2)⁻¹‖ * (D + E) := by ring
        _ = (‖-(((gc z - h 0) ^ 2)⁻¹)‖ * ‖(z ^ 2)⁻¹‖) ^ 2 * (D + E) ^ 2 := by ring
        _ ≤ (‖-(((gc z - h 0) ^ 2)⁻¹)‖ * ‖(z ^ 2)⁻¹‖) ^ 2 * (bh.K * (D ^ 2 - E ^ 2)) :=
            mul_le_mul_of_nonneg_left hcore (by positivity)
        _ = bh.K * ((‖-(((gc z - h 0) ^ 2)⁻¹)‖ * ‖(z ^ 2)⁻¹‖) ^ 2
              * (D ^ 2 - E ^ 2)) := by ring
        _ = bh.K * (fderiv ℝ (inversionTransport h) z).det := by rw [hdetval]
  -- ==== consumers of the master block ====
  have hdetG : ∀ᵐ z : ℂ, 0 < (fderiv ℝ (inversionTransport h) z).det :=
    hkey.mono fun z hz => hz.1
  have hGbelt : ∀ᵐ z : ℂ,
      dzbar (inversionTransport h) z = μG z * dz (inversionTransport h) z :=
    hkey.mono fun z hz => hz.2.1
  -- ==== the conformal weak chain rule off the puncture (W1) ====
  have himg : (fun z : ℂ => -z⁻¹) '' {(0 : ℂ)}ᶜ = {(0 : ℂ)}ᶜ := by
    ext v
    constructor
    · rintro ⟨z, hz, rfl⟩
      simpa using neg_ne_zero.mpr (inv_ne_zero (show z ≠ 0 by simpa using hz))
    · intro hv
      have hv' : v ≠ 0 := by simpa using hv
      refine ⟨-v⁻¹, by simpa using neg_ne_zero.mpr (inv_ne_zero hv'), ?_⟩
      change -(-v⁻¹)⁻¹ = v
      rw [inv_neg, inv_inv, neg_neg]
  have hcc : ∀ v : ℂ,
      HasWeakDirDeriv v (GF v) (inversionTransport h) {(0 : ℂ)}ᶜ ∧
        MemLpLocOn (GF v) 2 {(0 : ℂ)}ᶜ := by
    intro v
    have hφat : ∀ z ∈ ({(0 : ℂ)}ᶜ : Set ℂ),
        HasDerivAt (fun z' : ℂ => -z'⁻¹) ((z ^ 2)⁻¹) z := by
      intro z hz
      simpa using! (hasDerivAt_inv (show z ≠ 0 by simpa using hz)).neg
    have hφ0 : ∀ z ∈ ({(0 : ℂ)}ᶜ : Set ℂ), (z ^ 2)⁻¹ ≠ 0 := by
      intro z hz
      exact inv_ne_zero (pow_ne_zero 2 (show z ≠ 0 by simpa using hz))
    have hφinj : Set.InjOn (fun z' : ℂ => -z'⁻¹) {(0 : ℂ)}ᶜ :=
      fun x _ y _ hxy => inv_injective (neg_injective hxy)
    have hψat : ∀ u ∈ ({h 0}ᶜ : Set ℂ),
        HasDerivAt (fun u' : ℂ => (u' - h 0)⁻¹) (-(((u - h 0) ^ 2)⁻¹)) u := by
      intro u hu
      have hu' : u - h 0 ≠ 0 := sub_ne_zero.mpr (by simpa using hu)
      have hsub : HasDerivAt (fun u' : ℂ => u' - h 0) 1 u := by
        simpa using (hasDerivAt_id u).sub_const (h 0)
      simpa using! (hasDerivAt_inv hu').comp u hsub
    have hmaps : Set.MapsTo h ((fun z' : ℂ => -z'⁻¹) '' {(0 : ℂ)}ᶜ) {h 0}ᶜ := by
      rw [himg]
      intro ζ hζ
      exact fun hEq => (show ζ ≠ 0 by simpa using hζ) (hinj hEq)
    have hwcOn : ContinuousOn h ((fun z' : ℂ => -z'⁻¹) '' {(0 : ℂ)}ᶜ) :=
      hcont.continuousOn
    have hwg : HasWeakGradient px py h ((fun z' : ℂ => -z'⁻¹) '' {(0 : ℂ)}ᶜ) :=
      ⟨hwx.mono (Set.subset_univ _), hwy.mono (Set.subset_univ _)⟩
    have hgxOn : MemLpLocOn px 2 ((fun z' : ℂ => -z'⁻¹) '' {(0 : ℂ)}ᶜ) :=
      hpxL2.mono (Set.subset_univ _)
    have hgyOn : MemLpLocOn py 2 ((fun z' : ℂ => -z'⁻¹) '' {(0 : ℂ)}ᶜ) :=
      hpyL2.mono (Set.subset_univ _)
    have hfeqOn : Set.EqOn (inversionTransport h)
        (fun z => (fun u : ℂ => (u - h 0)⁻¹) (h ((fun z' : ℂ => -z'⁻¹) z)))
        {(0 : ℂ)}ᶜ := by
      intro z hz
      have hz' : z ≠ 0 := by simpa using hz
      rw [hGapp z hz']
    exact QCConformalComposition.hasWeakDirDeriv_comp_conformal isOpen_compl_singleton isOpen_compl_singleton
      hφat hφ0 hφinj hψat hmaps hwcOn hwg hgxOn hgyOn hfeqOn v
  -- ==== image-area finiteness of the Jacobian integral ====
  have hdetmeas : Measurable fun z : ℂ =>
      ENNReal.ofReal ((fderiv ℝ (inversionTransport h) z).det) :=
    ENNReal.measurable_ofReal.comp
      (ContinuousLinearMap.continuous_det.measurable.comp
        (measurable_fderiv ℝ (inversionTransport h)))
  have hdetint : ∀ K : Set ℂ, IsCompact K →
      ∫⁻ z in K, ENNReal.ofReal ((fderiv ℝ (inversionTransport h) z).det) < ⊤ := by
    intro K hKc
    have hSGmeas : MeasurableSet {z : ℂ | 0 < (fderiv ℝ (inversionTransport h) z).det} :=
      measurableSet_lt measurable_const
        (ContinuousLinearMap.continuous_det.measurable.comp
          (measurable_fderiv ℝ (inversionTransport h)))
    have hSGc : volume {z : ℂ | 0 < (fderiv ℝ (inversionTransport h) z).det}ᶜ = 0 := by
      have hae := hdetG
      rw [ae_iff] at hae
      simpa [Set.compl_ofPred] using hae
    set SK := K ∩ {z : ℂ | 0 < (fderiv ℝ (inversionTransport h) z).det} with hSK
    have hKae : K =ᵐ[volume] SK := by
      rw [ae_eq_set]
      constructor
      · rw [hSK, Set.sdiff_self_inter]
        exact measure_mono_null (fun z hz => hz.2) hSGc
      · rw [hSK, Set.sdiff_eq_empty.mpr Set.inter_subset_left]
        exact measure_empty
    have hSKmeas : MeasurableSet SK := hKc.measurableSet.inter hSGmeas
    have hfd : ∀ z ∈ SK, HasFDerivWithinAt (inversionTransport h)
        (fderiv ℝ (inversionTransport h) z) SK z := by
      intro z hz
      have hdiffz : DifferentiableAt ℝ (inversionTransport h) z := by
        by_contra hnd
        have hpos : 0 < (fderiv ℝ (inversionTransport h) z).det := hz.2
        rw [fderiv_zero_of_not_differentiableAt hnd] at hpos
        simp [ContinuousLinearMap.det] at hpos
      exact hdiffz.hasFDerivAt.hasFDerivWithinAt
    have hinjG : Set.InjOn (inversionTransport h) SK := hGhomeo.injective.injOn
    have hcov := lintegral_abs_det_fderiv_eq_addHaar_image volume hSKmeas hfd hinjG
    calc ∫⁻ z in K, ENNReal.ofReal ((fderiv ℝ (inversionTransport h) z).det)
        = ∫⁻ z in SK, ENNReal.ofReal ((fderiv ℝ (inversionTransport h) z).det) := by
          rw [Measure.restrict_congr_set hKae]
      _ = ∫⁻ z in SK, ENNReal.ofReal |(fderiv ℝ (inversionTransport h) z).det| := by
          refine setLIntegral_congr_fun hSKmeas fun z hz => ?_
          rw [abs_of_pos hz.2]
      _ = volume (inversionTransport h '' SK) := hcov
      _ ≤ volume (inversionTransport h '' K) := by
          refine measure_mono (Set.image_mono ?_)
          rw [hSK]
          exact Set.inter_subset_left
      _ < ⊤ := (hKc.image hGhomeo.continuous).measure_lt_top
  -- ==== the energy bound: derivative candidates are locally square integrable ====
  have henergy : ∀ F : ℂ → ℂ, Measurable F →
      (∀ᵐ z : ℂ, ‖F z‖ ^ 2 ≤ bh.K * (fderiv ℝ (inversionTransport h) z).det) →
      MemLpLocOn F 2 Set.univ := by
    intro F hFmeas hFbd K _ hKc
    rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero]
    rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
      hFmeas.aestronglyMeasurable]
    have hexp : ∀ x : ℝ≥0∞, x ^ (2 : ℝ≥0∞).toReal = x ^ (2 : ℕ) := by
      intro x
      rw [show (2 : ℝ≥0∞).toReal = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
    simp only [hexp]
    have hae2 : ∀ᵐ z ∂volume.restrict K, ‖F z‖ₑ ^ (2 : ℕ)
        ≤ ENNReal.ofReal bh.K
          * ENNReal.ofReal ((fderiv ℝ (inversionTransport h) z).det) := by
      refine ae_restrict_of_ae ?_
      filter_upwards [hFbd] with z hz
      calc ‖F z‖ₑ ^ (2 : ℕ) = ENNReal.ofReal (‖F z‖ ^ 2) := by
            rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
        _ ≤ ENNReal.ofReal (bh.K * (fderiv ℝ (inversionTransport h) z).det) :=
            ENNReal.ofReal_le_ofReal hz
        _ = ENNReal.ofReal bh.K
            * ENNReal.ofReal ((fderiv ℝ (inversionTransport h) z).det) :=
            ENNReal.ofReal_mul (by linarith [bh.one_le_K])
    calc ∫⁻ z, ‖F z‖ₑ ^ (2 : ℕ) ∂volume.restrict K
        ≤ ∫⁻ z, ENNReal.ofReal bh.K
            * ENNReal.ofReal ((fderiv ℝ (inversionTransport h) z).det)
            ∂volume.restrict K := lintegral_mono_ae hae2
      _ = ENNReal.ofReal bh.K
          * ∫⁻ z in K, ENNReal.ofReal ((fderiv ℝ (inversionTransport h) z).det) :=
          lintegral_const_mul _ hdetmeas
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hdetint K hKc)
  have hGFmeas : ∀ v : ℂ, Measurable (GF v) := by
    intro v
    simp only [hGF]
    refine Measurable.mul ?_ ?_
    · refine Measurable.neg ?_
      exact hinvmeas.comp
        (((hcont.measurable.comp hφmeas).sub measurable_const).pow_const 2)
    · refine Measurable.add ?_ ?_
      · exact (Complex.measurable_ofReal.comp (Complex.measurable_re.comp
          ((hinvmeas.comp ((continuous_pow 2).measurable)).const_mul v))).mul
          (hpxmeas.comp hφmeas)
      · exact (Complex.measurable_ofReal.comp (Complex.measurable_im.comp
          ((hinvmeas.comp ((continuous_pow 2).measurable)).const_mul v))).mul
          (hpymeas.comp hφmeas)
  have hGxL2 : MemLpLocOn (GF 1) 2 Set.univ := by
    refine henergy _ (hGFmeas 1) ?_
    exact hkey.mono fun z hz => hz.2.2 1 norm_one
  have hGyL2 : MemLpLocOn (GF Complex.I) 2 Set.univ := by
    refine henergy _ (hGFmeas Complex.I) ?_
    exact hkey.mono fun z hz => hz.2.2 Complex.I Complex.norm_I
  -- ==== W2: remove the puncture ====
  have hWxU : HasWeakDirDeriv 1 (GF 1) (inversionTransport h) Set.univ := by
    refine QCRemovablePoint.HasWeakDirDeriv.removable_singleton (p := 0) ?_ isOpen_univ
      hGhomeo.continuous.continuousOn hGxL2
    rw [← Set.compl_eq_univ_sdiff]
    exact (hcc 1).1
  have hWyU : HasWeakDirDeriv Complex.I (GF Complex.I) (inversionTransport h)
      Set.univ := by
    refine QCRemovablePoint.HasWeakDirDeriv.removable_singleton (p := 0) ?_ isOpen_univ
      hGhomeo.continuous.continuousOn hGyL2
    rw [← Set.compl_eq_univ_sdiff]
    exact (hcc Complex.I).1
  -- ==== local square integrability of the map itself, and membership in W^{1,2} ====
  have hGL2 : MemLpLocOn (inversionTransport h) 2 Set.univ := by
    intro K _ hKc
    have : IsFiniteMeasure (volume.restrict K) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hKc.measure_lt_top⟩
    obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn hGhomeo.continuous.continuousOn
    exact MemLp.of_bound hGhomeo.continuous.aestronglyMeasurable C
      (ae_restrict_of_forall_mem hKc.measurableSet fun z hz => hC z hz)
  have hGW12 : MemW12loc (inversionTransport h) :=
    ⟨hGL2, GF 1, GF Complex.I, ⟨hWxU, hWyU⟩, hGxL2, hGyL2⟩
  -- ==== coefficient bound ====
  have hμGbound : ∀ᵐ z : ℂ, ‖μG z‖ₑ ≤ eLpNormEssSup bh.μ volume := by
    filter_upwards [haeInv _ (ae_le_eLpNormEssSup (f := bh.μ) (μ := volume)), hne0]
      with z hz hz0
    have hb := hz hz0
    have hnorm : ‖μG z‖ = ‖bh.μ (-z⁻¹)‖ := by
      simp only [hμG, if_neg hz0]
      rw [norm_div, norm_mul, norm_pow, norm_pow]
      rw [show ‖(starRingEnd ℂ) z‖ = ‖z‖ from by simp]
      rw [mul_div_assoc, div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz0)), mul_one]
    rw [← ofReal_norm, hnorm, ofReal_norm]
    exact hb
  have hbGtop : eLpNormEssSup bh.μ volume ≠ ⊤ := (lt_of_lt_of_le bh.bound le_top).ne
  have hμGess : eLpNormEssSup μG volume ≤ eLpNormEssSup bh.μ volume :=
    essSup_le_of_ae_le _ hμGbound
  have hμGlt : eLpNormEssSup μG volume < 1 := lt_of_le_of_lt hμGess bh.bound
  -- ==== assembly ====
  refine ⟨⟨μG, hμGmeas, hμGlt⟩, ?_, ⟨⟨hGhomeo, hdetG⟩, hGW12, hGbelt⟩, ?_⟩
  · exact ENNReal.toReal_mono hbGtop hμGess
  · filter_upwards [hne0] with z hz0
    simp only [hμG, if_neg hz0]
    rw [neg_div, one_div]
    exact div_mul_cancel₀ _
      (pow_ne_zero 2 (show (starRingEnd ℂ) z ≠ 0 by simpa using hz0))

end Bolza.PaperSkeleton.ThetaChart.QCInversionTransport

#print axioms Bolza.PaperSkeleton.ThetaChart.QCInversionTransport.inversionTransport
#print axioms Bolza.PaperSkeleton.ThetaChart.QCInversionTransport.exists_isQCAnalytic_inversionTransport
