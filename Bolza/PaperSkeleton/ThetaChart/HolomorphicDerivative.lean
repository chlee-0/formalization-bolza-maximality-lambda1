/-
Copyright (c) 2026 Will (Ziang) Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will (Ziang) Li
-/
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! The local derivative lemma from RiemannDynamics at `afb723fcbf6c`.
This port takes only the complex analysis imports of the proof. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Bolza.PaperSkeleton.ThetaChart.HolomorphicDerivative

/-- **Nonvanishing of the derivative of an injective holomorphic map**: a holomorphic map
injective on an open set has nonvanishing derivative there. -/
theorem deriv_ne_zero_of_injOn {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) (hinj : Set.InjOn f U) {z : ℂ} (hz : z ∈ U) :
    deriv f z ≠ 0 := by
  intro hderiv0
  have hUz : U ∈ nhds z := hU.mem_nhds hz
  have hf_an : AnalyticAt ℂ f z := hf.analyticAt hUz
  set g : ℂ → ℂ := fun w => f w - f z with hg_def
  have hg_an : AnalyticAt ℂ g z := hf_an.sub analyticAt_const
  have hge2 : 2 ≤ analyticOrderAt g z := by
    have hdf_an : AnalyticAt ℂ (deriv f) z := hf_an.deriv
    have key := hf_an.analyticOrderAt_deriv_add_one
    have hge1 : 1 ≤ analyticOrderAt (deriv f) z := by
      rw [Order.one_le_iff_ne_zero, Ne, analyticOrderAt_eq_zero, not_or, not_not, not_ne_iff]
      exact ⟨hdf_an, hderiv0⟩
    calc (2 : ℕ∞) = 1 + 1 := by rfl
      _ ≤ analyticOrderAt (deriv f) z + 1 := by gcongr
      _ = analyticOrderAt g z := key
  have hne_top : analyticOrderAt g z ≠ ⊤ := by
    rw [Ne, analyticOrderAt_eq_top]
    intro hev
    have hev2 : ∀ᶠ w in nhdsWithin z {z}ᶜ, f w = f z ∧ w ∈ U := by
      have hev' : ∀ᶠ w in nhdsWithin z {z}ᶜ, g w = 0 := hev.filter_mono nhdsWithin_le_nhds
      have hU' : ∀ᶠ w in nhdsWithin z {z}ᶜ, w ∈ U :=
        Filter.Eventually.filter_mono nhdsWithin_le_nhds hUz
      filter_upwards [hev', hU'] with w hw hwU
      refine ⟨?_, hwU⟩
      simpa [hg_def, sub_eq_zero] using hw
    obtain ⟨w, ⟨hw_eq, hw_U⟩, hwne⟩ := (hev2.and self_mem_nhdsWithin).exists
    exact hwne (hinj hw_U hz hw_eq)
  -- An analytic n-th root of a nonvanishing analytic germ.
  have analytic_nth_root : ∀ {G : ℂ → ℂ} {z₀ : ℂ} {n : ℕ}, AnalyticAt ℂ G z₀ →
      G z₀ ≠ 0 → 1 ≤ n →
      ∃ H : ℂ → ℂ, AnalyticAt ℂ H z₀ ∧ H z₀ ≠ 0 ∧ ∀ᶠ w in nhds z₀, (H w) ^ n = G w := by
    intro G z₀ n hG hGz hn
    set c : ℂ := (↑‖G z₀‖ : ℂ) / G z₀ with hc_def
    have hnorm_pos : 0 < ‖G z₀‖ := by positivity
    have hc_ne : c ≠ 0 := by
      rw [hc_def]; exact div_ne_zero (by exact_mod_cast (norm_ne_zero_iff).mpr hGz) hGz
    have hcG : c * G z₀ = (↑‖G z₀‖ : ℂ) := by rw [hc_def]; field_simp
    have hcG_an : AnalyticAt ℂ (fun w => c * G w) z₀ := analyticAt_const.mul hG
    have hval_slit : (fun w => c * G w) z₀ ∈ Complex.slitPlane := by
      simp only [hcG]; rw [Complex.mem_slitPlane_iff]; left
      simp only [Complex.ofReal_re]; positivity
    set cr : ℂ := Complex.exp (Complex.log c / n) with hcr_def
    have hcr_ne : cr ≠ 0 := Complex.exp_ne_zero _
    have hcr_pow : cr ^ n = c := by
      rw [hcr_def, ← Complex.exp_nat_mul, mul_div_cancel₀]
      · exact Complex.exp_log hc_ne
      · exact_mod_cast (Nat.one_le_iff_ne_zero.mp hn)
    refine ⟨fun w => Complex.exp (Complex.log (c * G w) / n) / cr, ?_, ?_, ?_⟩
    · apply AnalyticAt.div _ analyticAt_const hcr_ne
      have hlog : AnalyticAt ℂ (fun w => Complex.log (c * G w)) z₀ := hcG_an.clog hval_slit
      have hdiv : AnalyticAt ℂ (fun w => Complex.log (c * G w) / n) z₀ :=
        hlog.div analyticAt_const (by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hn))
      exact hdiv.cexp'
    · exact div_ne_zero (Complex.exp_ne_zero _) hcr_ne
    · have hcont : ContinuousAt (fun w => c * G w) z₀ := hcG_an.continuousAt
      have hGne_ev : ∀ᶠ w in nhds z₀, c * G w ≠ 0 := hcont.eventually_ne (mul_ne_zero hc_ne hGz)
      filter_upwards [hGne_ev] with w hw
      rw [div_pow, ← Complex.exp_nat_mul,
        mul_div_cancel₀ _ (by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hn) : (n : ℂ) ≠ 0)]
      rw [Complex.exp_log hw, hcr_pow]; field_simp
  obtain ⟨n, hn2, hordern⟩ : ∃ n : ℕ, 2 ≤ n ∧ analyticOrderAt g z = (n : ℕ∞) := by
    lift analyticOrderAt g z to ℕ using hne_top with m hm
    exact ⟨m, by exact_mod_cast hge2, rfl⟩
  obtain ⟨G, hG_an, hGz, hdecomp⟩ := (hg_an.analyticOrderAt_eq_natCast).mp hordern
  have hn1 : 1 ≤ n := le_trans (by norm_num) hn2
  obtain ⟨H, hH_an, hHz, hHpow⟩ := analytic_nth_root hG_an hGz hn1
  set u : ℂ → ℂ := fun w => (w - z) * H w with hu_def
  have hu_an : AnalyticAt ℂ u z := (analyticAt_id.sub analyticAt_const).mul hH_an
  have huz : u z = 0 := by simp [hu_def]
  have hu_deriv : HasDerivAt u (H z) z := by
    have h1 : HasDerivAt (fun w : ℂ => w - z) 1 z := by
      simpa using (hasDerivAt_id z).sub_const z
    have h2 : HasDerivAt H (deriv H z) z := hH_an.differentiableAt.hasDerivAt
    have h3 := h1.mul h2
    simp only [sub_self, zero_mul, add_zero, one_mul] at h3
    exact h3
  have hu_strict : HasStrictDerivAt u (H z) z := by
    have hs := hu_an.hasStrictDerivAt
    rwa [hu_deriv.deriv] at hs
  have hg_eq_un : ∀ᶠ w in nhds z, g w = (u w) ^ n := by
    filter_upwards [hdecomp, hHpow] with w hw hHw
    rw [hw, hu_def]; simp only; rw [mul_pow, smul_eq_mul, hHw]
  have hu_open : nhds (0 : ℂ) ≤ Filter.map u (nhds z) := by
    rcases hu_an.eventually_constant_or_nhds_le_map_nhds with hconst | hopen
    · exfalso
      have hconst' : u =ᶠ[nhds z] fun _ => u z := hconst
      have hd0 : deriv u z = 0 := by rw [hconst'.deriv_eq, deriv_const]
      rw [hu_deriv.deriv] at hd0; exact hHz hd0
    · rwa [huz] at hopen
  have hcombined : ∀ᶠ w in nhds z, g w = (u w) ^ n ∧ w ∈ U := hg_eq_un.and hUz
  obtain ⟨s, hs_mem, hs_prop⟩ := Filter.eventually_iff_exists_mem.mp hcombined
  have himg : u '' s ∈ nhds (0 : ℂ) := Filter.le_map_iff.mp hu_open s hs_mem
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp himg
  set ζ : ℂ := Complex.exp (2 * ↑Real.pi * Complex.I / ↑n) with hζ_def
  have hζpow : ζ ^ n = 1 := (Complex.isPrimitiveRoot_exp n (by omega)).pow_eq_one
  have hζne1 : ζ ≠ 1 := (Complex.isPrimitiveRoot_exp n (by omega)).ne_one (by omega)
  have hζabs : ‖ζ‖ = 1 := by
    rw [hζ_def, Complex.norm_exp]
    simp [Complex.div_re, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  set t : ℂ := ((ρ / 2 : ℝ) : ℂ) with ht_def
  have ht_norm : ‖t‖ < ρ := by
    rw [ht_def, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith
  have ht_ne : t ≠ 0 := by
    rw [ht_def]; simp only [ne_eq, Complex.ofReal_eq_zero]; linarith
  have ht_ball : t ∈ Metric.ball (0 : ℂ) ρ := by
    rw [Metric.mem_ball, dist_zero_right]; exact ht_norm
  have hζt_ball : ζ * t ∈ Metric.ball (0 : ℂ) ρ := by
    rw [Metric.mem_ball, dist_zero_right, norm_mul, hζabs, one_mul]; exact ht_norm
  obtain ⟨z₁, hz₁s, hz₁u⟩ := hball ht_ball
  obtain ⟨z₂, hz₂s, hz₂u⟩ := hball hζt_ball
  have hu_z₁ : u z₁ = t := hz₁u
  have hu_z₂ : u z₂ = ζ * t := hz₂u
  have hne12 : z₁ ≠ z₂ := by
    intro heq12; subst heq12
    rw [hu_z₁] at hu_z₂
    have hζeq1 : ζ = 1 := by
      have hkey : (1 - ζ) * t = 0 := by linear_combination hu_z₂
      rcases mul_eq_zero.mp hkey with h1 | h2
      · linear_combination -h1
      · exact (ht_ne h2).elim
    exact hζne1 hζeq1
  have hg1 := (hs_prop z₁ hz₁s).1
  have hg2 := (hs_prop z₂ hz₂s).1
  have heq : g z₁ = g z₂ := by
    rw [hg1, hg2, hu_z₁, hu_z₂, mul_pow, hζpow, one_mul]
  have hfeq : f z₁ = f z₂ := by
    rw [hg_def] at heq; simp only at heq; linear_combination heq
  exact hne12 (hinj (hs_prop z₁ hz₁s).2 (hs_prop z₂ hz₂s).2 hfeq)

end Bolza.PaperSkeleton.ThetaChart.HolomorphicDerivative

#print axioms Bolza.PaperSkeleton.ThetaChart.HolomorphicDerivative.deriv_ne_zero_of_injOn
