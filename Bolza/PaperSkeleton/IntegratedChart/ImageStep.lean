/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.CoordinateImage
import Bolza.PaperSkeleton.ThetaChart.SchwarzianCoordinate

/-! The image step of the integrated chart for plane solutions. The one analytic premise is the plane form of the lower distortion bound.
The six-manifold of marked surfaces and a no-retraction theorem do not occur. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.ImageStep

open Complex Filter Metric MeasureTheory Set Topology Model RiemannDynamics
open ThetaChart ThetaChart.SmallSchwarzian ThetaChart.SchwarzianCoordinate
open WPNativeReflectedBanach WPNativeReflectedDeckAction
open WPNativeReflectedHarmonic (Lower)
open Variational.AffineFamily (exists_affine_solution_family)
open Variational (exists_reproducing_constant)
open scoped UpperHalfPlane

attribute [local instance] lowerTopology reflectedComplete

local notation "S" => KYBall.KYRatioSchwarzian.schwarzian

/-- Normalized solutions with equal coordinates agree on the lower half-plane. -/
theorem eqOn_of_value {μ ν f g : ℂ → ℂ} (hf : Normal μ f) (hg : Normal ν g) (h0 : ∀ᵐ z : ℂ, z.im ≤ 0 → μ z = 0)
    (h1 : ∀ᵐ z : ℂ, z.im ≤ 0 → ν z = 0) (h : ∀ v : Lower, value f v = value g v) : EqOn f g Low := by
  obtain ⟨df, -, nf⟩ := hf.low h0
  obtain ⟨dg, -, ng⟩ := hg.low h1
  obtain ⟨a, -, hf, f0, f1⟩ := hf
  obtain ⟨b, -, hg, g0, g1⟩ := hg
  have hi : -I ∈ Low := by simp
  refine QCPlanarSchwarzianReadout.eqOn_lower_of_same_schwarzian (hf.1.1.homeomorph f) (hg.1.1.homeomorph g) f0 f1 g0 g1
    (df.analyticOnNhd low_open) (dg.analyticOnNhd low_open) (nf _ hi) (ng _ hi) fun z hz => ?_
  have hy : ((z.im ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (pow_ne_zero 2 (ne_of_lt hz))
  exact mul_left_cancel₀ hy (h ⟨z, hz⟩)

/-- `Ψ` is injective near `0`. -/
theorem exists_injOn (B : Reference.BolzaWitness) {Ψ : reflectedSpace B.geometry.group → reflectedSpace B.geometry.group} (hI : IsImage Ψ) :
    ∃ ε, 0 < ε ∧ InjOn Ψ (ball 0 ε) := by
  obtain ⟨c, hc, hder⟩ := exists_derivative (Γ := B.geometry.group)
    exists_affine_solution_family exists_reproducing_constant
  obtain ⟨ε, ε0, low⟩ := exists_lower_bound (C := 1) (D := 1) (b := 3 / 2) (ρ := 1 / 4) (reading B.geometry.group)
    (fun v Q => by rw [one_mul]; exact Q.val.norm_coe_le_norm v) one_pos
    (fun Q b hb h => by rw [one_mul]; exact (BoundedContinuousFunction.norm_le hb).mpr h) (by norm_num)
    (fun v Q hQ => by
      have e : ‖Q.val‖ = ‖Q‖ := rfl
      obtain ⟨g, hg⟩ := exists_solves (Q := Q.val) (by rw [e]; linarith)
      rw [show reading _ v (Ψ Q) = _ from hI Q g hg v]
      exact (normal_of_solves hg).bound (Eventually.of_forall fun z hz => coef_off _ hz) v)
    hI.zero hc (image_differentiableOn hI) (hder Ψ hI)
  refine ⟨ε, ε0, fun x hx y hy h => ?_⟩
  have := low x y (mem_ball_zero_iff.mp hx).le (mem_ball_zero_iff.mp hy).le
  rw [h, sub_self, norm_zero] at this
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right this (half_pos (norm_pos_iff.mpr hc))))

/-- A conjugate-linear bijection keeps the complex dimension. On main, `regularField` is such a map from the holomorphic sections to the fields. -/
theorem finrank_of_conjugate {A V : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup V] [Module ℂ V] {T : A → V} (hT : Function.Bijective T)
    (add : ∀ s t, T (s + t) = T s + T t) (smul : ∀ (c : ℂ) s, T (c • s) = (starRingEnd ℂ) c • T s) : Module.finrank ℂ V = Module.finrank ℂ A := by
  let e : A ≃+ V := { Equiv.ofBijective T hT with map_add' := add }
  exact (congrArg Cardinal.toNat (rank_eq_of_equiv_equiv (starRingEnd ℂ) e (Function.Involutive.bijective Complex.conj_conj) smul)).symm

/-- **The image step.** `V` is the space of harmonic fields with the WP norm, of complex dimension three, and `J` its inclusion with the
supremum bound `a`. `μ` is the invariant coefficient of a map with distortion `E < .09`. The premise `lower` is the plane form of
the lower distortion bound. Then the normalized solution of `μ` is, on the lower half-plane, that of a harmonic field with norm below `.30`. -/
theorem exists_field (B : Reference.BolzaWitness) {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (hV : Module.finrank ℂ V = 3)
    (J : V ≃L[ℂ] reflectedSpace B.geometry.group) {a : ℝ} (ha : a ^ 2 ≤ 0.298793) (hJ : ∀ F, 2 * ‖J F‖ ≤ a * ‖F‖)
    {μ : ℂ → ℂ} {k : ℝ} (hμ : Measurable μ) (hk0 : 0 < k) (hk : k < 1) (hb : ∀ᵐ z : ℂ, ‖μ z‖ ≤ k)
    (h0 : ∀ᵐ z : ℂ, z.im ≤ 0 → μ z = 0) (hinv : Invariant B.geometry.group μ) {E : ℝ} (hE : E < 0.09)
    (lower : ∀ F : V, ‖F‖ ≤ 0.30 → ∀ s ∈ Icc (0 : ℝ) 1, ∀ f g : ℂ → ℂ, Solves (J F).val f → Normal (fun z => s * μ z) g → EqOn f g Low →
      ‖F‖ ^ 2 ≤ s ^ 2 * E) :
    ∃ F : V, ‖F‖ < 0.30 ∧ ‖F‖ ^ 2 ≤ E ∧ ∀ f g : ℂ → ℂ, Solves (J F).val f → Normal μ g → EqOn f g Low := by
  obtain ⟨Ψ, hI⟩ := exists_image_map_of_upstream (@ProjectiveDeck.projective) QCAffinePremises.lowerNehari B
  obtain ⟨small, cont⟩ := ball_continuousOn hI J.toContinuousLinearMap ha hJ
  obtain ⟨y, y0, hy, -, hyv⟩ := exists_path B hμ hk0 hk hb h0 hinv
  have sol : ∀ F : V, ‖F‖ ≤ 0.30 → ∃ f, Solves (J F).val f := fun F hF => by
    have : 2 * ‖J F‖ ≤ 0.164 := (hJ F).trans (scalar ha (norm_nonneg F) hF)
    exact exists_solves (this.trans_lt (by norm_num))
  have hz (s : ℝ) : ∀ᵐ z : ℂ, z.im ≤ 0 → (s : ℂ) * μ z = 0 := by
    filter_upwards [h0] with z h hz
    rw [h hz, mul_zero]
  -- equal coordinates give the premise of `lower`
  have agree : ∀ F : V, ∀ s ∈ Icc (0 : ℝ) 1, Ψ (J F) = y s → ∀ f g : ℂ → ℂ, Solves (J F).val f → Normal (fun z => s * μ z) g → EqOn f g Low := by
    intro F s hs e f g hf hg
    refine eqOn_of_value (normal_of_solves hf) hg (Eventually.of_forall fun z hz => coef_off _ hz) (hz s) fun v => ?_
    rw [← (hyv s hs).2 g hg v, ← e]
    exact (hI (J F) f hf v).symm
  have bound : ∀ F : V, ‖F‖ ≤ 0.30 → ∀ s ∈ Icc (0 : ℝ) 1, Ψ (J F) = y s → ‖F‖ ^ 2 ≤ s ^ 2 * E := by
    intro F hF s hs e
    obtain ⟨f, hf⟩ := sol F hF
    obtain ⟨g, hg⟩ := (hyv s hs).1
    exact lower F hF s hs f g hf hg (agree F s hs e f g hf hg)
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have rV : Module.finrank ℝ V = 6 := by rw [finrank_real_of_complex, hV]
  have rW : Module.finrank ℝ (reflectedSpace B.geometry.group) = 6 := by
    rw [finrank_real_of_complex, ← J.toLinearEquiv.finrank_eq, hV]
  obtain ⟨ε, ε0, inj⟩ := exists_injOn B hI
  let N := ‖J.toContinuousLinearMap‖ + 1
  have N0 : 0 < N := by positivity
  have into : ∀ F ∈ ball (0 : V) (ε / N), J F ∈ ball (0 : reflectedSpace B.geometry.group) ε := fun F hF => by
    have h1 := mem_ball_zero_iff.mp hF
    rw [lt_div_iff₀ N0, mul_comm] at h1
    exact mem_ball_zero_iff.mpr (((J.toContinuousLinearMap.le_opNorm F).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))).trans_lt h1)
  let N' := ‖J.symm.toContinuousLinearMap‖ + 1
  have N0' : 0 < N' := by positivity
  have back (Q : reflectedSpace B.geometry.group) : ‖J.symm Q‖ ≤ N' * ‖Q‖ :=
    (J.symm.toContinuousLinearMap.le_opNorm Q).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
  obtain ⟨δ, hδ, h, L, -, hL, sec⟩ := exists_section B hI (r := 0.30 / N') (by positivity)
  obtain ⟨F, hF, e⟩ := CoordinateImage.exists_preimage rV rW (r := 0.30) (by norm_num) (f := fun F => Ψ (J F)) cont hy
    (by rw [map_zero, hI.zero, y0])
    (fun F hF e => by
      have := bound F (mem_closedBall_zero_iff.mp hF) 0 i0 e
      rw [zero_pow two_ne_zero, zero_mul] at this
      exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm this (sq_nonneg _))))
    (fun s hs F hF e => by
      have h1 := bound F hF.le s hs e
      rw [hF] at h1
      have h2 : s ^ 2 ≤ 1 := pow_le_one₀ hs.1 hs.2
      have h3 : 0 < E := by
        by_contra h
        have := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg s) (not_lt.mp h)
        norm_num at h1
        linarith
      have h4 := mul_le_of_le_one_left h3.le h2
      norm_num at h1
      linarith)
    (ε := ε / N) (by positivity)
    (fun F hF G hG e => J.injective (inj (into F hF) (into G hG) e))
    hδ (h := fun w => J.symm (h w)) (by rw [y0]; exact J.symm.continuous.comp_continuousOn hL.continuousOn)
    (fun w hw => by
      rw [y0] at hw
      obtain ⟨h1, h2⟩ := sec w hw
      refine ⟨(back _).trans_lt ?_, by rw [J.apply_symm_apply, h2]⟩
      rwa [mul_comm, ← lt_div_iff₀ N0'])
  have b1 := bound F hF.le 1 i1 e
  refine ⟨F, hF, by simpa using b1, fun f g hf hg => agree F 1 i1 e f g hf ?_⟩
  simpa using hg

end Bolza.PaperSkeleton.IntegratedChart.ImageStep

#print axioms Bolza.PaperSkeleton.IntegratedChart.ImageStep.eqOn_of_value
#print axioms Bolza.PaperSkeleton.IntegratedChart.ImageStep.exists_injOn
#print axioms Bolza.PaperSkeleton.IntegratedChart.ImageStep.finrank_of_conjugate
#print axioms Bolza.PaperSkeleton.IntegratedChart.ImageStep.exists_field
