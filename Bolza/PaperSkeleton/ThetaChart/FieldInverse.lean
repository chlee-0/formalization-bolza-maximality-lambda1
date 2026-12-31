/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Normed.Module.Basic

/-! A map `Ψ` near `0` of a complex Banach space. It is known only through scalar readings `e i`,
which are holomorphic on complex lines. Its derivative at `0` is a nonzero multiple of the
identity. Then `Ψ` takes each small value at a small point. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.ThetaChart.FieldInverse

open Complex Filter Metric Set Topology

/-- The Schwarz lemma of order two. -/
theorem order_two {h : ℂ → ℂ} {R m : ℝ} (hR : 1 < R) (hd : DifferentiableOn ℂ h (ball 0 R)) (hm : ∀ t ∈ ball (0 : ℂ) R, ‖h t‖ < m)
    (h0 : h 0 = 0) (h1 : HasDerivAt h 0 0) : ‖h 1‖ ≤ 2 * m / R ^ 2 := by
  have R0 : 0 < R := one_pos.trans hR
  have z0 : (0 : ℂ) ∈ ball (0 : ℂ) R := mem_ball_self R0
  have o1 : (1 : ℂ) ∈ ball (0 : ℂ) R := by simpa using hR
  have m0 : 0 < m := (norm_nonneg _).trans_lt (hm 0 z0)
  have hk : DifferentiableOn ℂ (dslope h 0) (ball 0 R) := (differentiableOn_dslope (ball_mem_nhds 0 R0)).mpr hd
  have k0 : dslope h 0 0 = 0 := by rw [dslope_same, h1.deriv]
  have hb : ∀ t ∈ ball (0 : ℂ) R, ‖dslope h 0 t‖ ≤ m / R := fun t ht =>
    norm_dslope_le_div_of_mapsTo_ball hd (fun s hs => by rw [h0, mem_closedBall_zero_iff]; exact (hm s hs).le) ht
  have hmap : MapsTo (dslope h 0) (ball 0 R) (closedBall (dslope h 0 0) (2 * m / R)) := fun t ht => by
    rw [k0, mem_closedBall_zero_iff]
    refine (hb t ht).trans ?_
    gcongr
    linarith
  have key := dist_le_div_mul_dist_of_mapsTo_ball hk hmap o1
  rw [k0, dist_zero_right, dist_zero_right, norm_one, mul_one, div_div, ← pow_two] at key
  have e : h 1 = dslope h 0 1 := by
    rw [dslope_of_ne _ one_ne_zero, slope_def_field, h0]; simp
  rw [e]; exact key

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The part of higher order is small and has a small Lipschitz constant. -/
theorem scalar_bounds {n : E → ℂ} {ρ m : ℝ} (hρ : 0 < ρ) (hm : ∀ x, ‖x‖ < ρ → ‖n x‖ < m)
    (hd : ∀ x v, DifferentiableOn ℂ (fun t : ℂ => n (x + t • v)) {t | ‖x + t • v‖ < ρ}) (h0 : n 0 = 0)
    (h1 : ∀ v, HasDerivAt (fun t : ℂ => n (t • v)) 0 0) {ε : ℝ} (hε : 0 < ε) (hερ : 4 * ε < ρ) {x y : E} (hx : ‖x‖ ≤ ε) (hy : ‖y‖ ≤ ε) :
    ‖n x - n y‖ ≤ 32 * m * ε / ρ ^ 2 * ‖x - y‖ := by
  have m0 : 0 < m := (norm_nonneg _).trans_lt (hm 0 (by simpa using hρ))
  -- quadratic decay
  have quad : ∀ w : E, ‖w‖ < ρ → ‖n w‖ ≤ 2 * m * ‖w‖ ^ 2 / ρ ^ 2 := by
    intro w hw
    by_cases w0 : w = 0
    · rw [w0, h0]; simp
    have p : 0 < ‖w‖ := norm_pos_iff.mpr w0
    have hball : ∀ t ∈ ball (0 : ℂ) (ρ / ‖w‖), ‖(0 : E) + t • w‖ < ρ := fun t ht => by
      rw [zero_add, norm_smul]; exact (lt_div_iff₀ p).mp (mem_ball_zero_iff.mp ht)
    have := order_two (h := fun t : ℂ => n (t • w)) (m := m) ((one_lt_div p).mpr hw)
      (by simpa only [zero_add] using (hd 0 w).mono hball) (fun t ht => hm _ (by simpa only [zero_add] using hball t ht)) (by simpa using h0) (h1 w)
    simp only [one_smul] at this
    refine this.trans_eq ?_
    field_simp
  by_cases hxy : x = y
  · rw [hxy]; simp
  have p : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  let R := 3 * ε / ‖x - y‖
  have R1 : 1 < R := by
    refine (one_lt_div p).mpr ?_
    have := norm_sub_le x y
    linarith
  have hball : ∀ t ∈ ball (0 : ℂ) R, ‖y + t • (x - y)‖ < 4 * ε := fun t ht => by
    have h2 : ‖t • (x - y)‖ < 3 * ε := by rw [norm_smul]; exact (lt_div_iff₀ p).mp (mem_ball_zero_iff.mp ht)
    have := norm_add_le y (t • (x - y))
    linarith
  let M := 32 * m * ε ^ 2 / ρ ^ 2
  have M0 : 0 < M := by positivity
  have hq : ∀ t ∈ ball (0 : ℂ) R, ‖n (y + t • (x - y))‖ ≤ M := fun t ht => by
    refine (quad _ ((hball t ht).trans hερ)).trans ?_
    have h3 : ‖y + t • (x - y)‖ ^ 2 ≤ (4 * ε) ^ 2 := by gcongr; exact (hball t ht).le
    calc _ ≤ 2 * m * (4 * ε) ^ 2 / ρ ^ 2 := by gcongr
      _ = M := by ring
  have z0 : (0 : ℂ) ∈ ball (0 : ℂ) R := mem_ball_self (one_pos.trans R1)
  have key := dist_le_div_mul_dist_of_mapsTo_ball (f := fun t : ℂ => n (y + t • (x - y))) (c := 0) (R₁ := R) (R₂ := 3 * M) (z := 1)
    ((hd y (x - y)).mono fun t ht => (hball t ht).trans hερ) (fun t ht => by
      rw [mem_closedBall, dist_eq_norm]
      have := norm_sub_le (n (y + t • (x - y))) (n (y + (0 : ℂ) • (x - y)))
      have h4 := hq t ht
      have h5 := hq 0 z0
      linarith) (by simpa using R1)
  simp only [one_smul, zero_smul, add_zero, add_sub_cancel, dist_eq_norm, sub_zero, norm_one, mul_one] at key
  refine key.trans_eq ?_
  simp only [R, M]
  field_simp

/-- **The small inverse.** `e i` are scalar readings that control the norm. `Ψ` has bounded readings on the ball of radius `ρ`, holomorphic on
complex lines, with derivative `c • v` at `0`. Then each small `y` is `Ψ x` with a small `x`. -/
theorem exists_small_preimage [CompleteSpace E] (e : ι → E →ₗ[ℂ] ℂ) {C D : ℝ} (hC : ∀ i x, ‖e i x‖ ≤ C * ‖x‖)
    (hD0 : 0 < D) (hD : ∀ x b, 0 ≤ b → (∀ i, ‖e i x‖ ≤ b) → ‖x‖ ≤ D * b) {Ψ : E → E} {ρ b : ℝ} (hρ : 0 < ρ)
    (hb : ∀ i x, ‖x‖ < ρ → ‖e i (Ψ x)‖ ≤ b) (h0 : Ψ 0 = 0) {c : ℂ} (hc : c ≠ 0)
    (hd : ∀ i x v, DifferentiableOn ℂ (fun t : ℂ => e i (Ψ (x + t • v))) {t | ‖x + t • v‖ < ρ})
    (h1 : ∀ i v, HasDerivAt (fun t : ℂ => e i (Ψ (t • v))) (e i (c • v)) 0) {r : ℝ} (hr : 0 < r) :
    ∃ s, 0 < s ∧ ∀ y, ‖y‖ ≤ s → ∃ x, ‖x‖ < r ∧ Ψ x = y := by
  let N : E → E := fun x => Ψ x - c • x
  let m := |b| + |C| * ‖c‖ * ρ + 1
  have m0 : 0 < m := by positivity
  have hc0 : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have eN (i : ι) (x : E) : e i (N x) = e i (Ψ x) - c * e i x := by simp only [N, map_sub, map_smul, smul_eq_mul]
  have hN : ∀ i x, ‖x‖ < ρ → ‖e i (N x)‖ < m := by
    intro i x hx
    rw [eN]
    have h2 : ‖c * e i x‖ ≤ |C| * ‖c‖ * ρ := by
      rw [norm_mul]
      calc ‖c‖ * ‖e i x‖ ≤ ‖c‖ * (|C| * ρ) := by
            gcongr
            exact (hC i x).trans (mul_le_mul (le_abs_self C) hx.le (norm_nonneg _) (abs_nonneg _))
        _ = _ := by ring
    have h3 := (hb i x hx).trans (le_abs_self b)
    have := norm_sub_le (e i (Ψ x)) (c * e i x)
    simp only [m]; linarith
  have hNd : ∀ i x v, DifferentiableOn ℂ (fun t : ℂ => e i (N (x + t • v))) {t | ‖x + t • v‖ < ρ} := by
    intro i x v
    simp only [eN, map_add, map_smul, smul_eq_mul]
    exact (hd i x v).sub (by fun_prop)
  have hN1 : ∀ i v, HasDerivAt (fun t : ℂ => e i (N (t • v))) 0 0 := by
    intro i v
    have h2 : HasDerivAt (fun t : ℂ => c * (t * e i v)) (c * e i v) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).mul_const (e i v)).const_mul c
    have h3 := (h1 i v).sub h2
    rw [map_smul, smul_eq_mul, sub_self] at h3
    refine h3.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    simp only [eN, map_smul, smul_eq_mul, Pi.sub_apply]
  have hN0 : N 0 = 0 := by simp [N, h0]
  -- the radius of the contraction
  let ε := min (min (ρ / 8) (r / 2)) (‖c‖ * ρ ^ 2 / (64 * D * m))
  have ε0 : 0 < ε := by positivity
  have e1 : 4 * ε < ρ := by
    have : ε ≤ ρ / 8 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have e2 : ε < r := by
    have : ε ≤ r / 2 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have e3 : D * (32 * m * ε / ρ ^ 2) ≤ ‖c‖ / 2 := by
    have : ε ≤ ‖c‖ * ρ ^ 2 / (64 * D * m) := min_le_right _ _
    calc _ ≤ D * (32 * m * (‖c‖ * ρ ^ 2 / (64 * D * m)) / ρ ^ 2) := by gcongr
      _ = ‖c‖ / 2 := by field_simp; norm_num
  have lip : ∀ x y, ‖x‖ ≤ ε → ‖y‖ ≤ ε → ‖N x - N y‖ ≤ ‖c‖ / 2 * ‖x - y‖ := by
    intro x y hx hy
    have := hD (N x - N y) (32 * m * ε / ρ ^ 2 * ‖x - y‖) (by positivity) fun i => by
      rw [map_sub]
      exact scalar_bounds hρ (hN i) (hNd i) (by rw [hN0, map_zero]) (hN1 i) ε0 e1 hx hy
    refine this.trans ?_
    rw [← mul_assoc]
    gcongr
  refine ⟨‖c‖ * ε / 2, by positivity, fun y hy => ?_⟩
  let T : E → E := fun x => c⁻¹ • (y - N x)
  have hT : MapsTo T (closedBall 0 ε) (closedBall 0 ε) := by
    intro x hx
    rw [mem_closedBall_zero_iff] at hx ⊢
    have h2 := lip x 0 hx (by simpa using ε0.le)
    rw [hN0, sub_zero, sub_zero] at h2
    have h3 := norm_sub_le y (N x)
    have h4 : ‖c‖ / 2 * ‖x‖ ≤ ‖c‖ / 2 * ε := by gcongr
    rw [norm_smul, norm_inv, inv_mul_le_iff₀ hc0]
    linarith
  have hcon : ContractingWith (1 / 2 : NNReal) (hT.restrict T _ _) := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul fun x x' => ?_⟩
    have h2 := lip x' x (mem_closedBall_zero_iff.mp x'.2) (mem_closedBall_zero_iff.mp x.2)
    change dist (T x) (T x') ≤ ((1 / 2 : NNReal) : ℝ) * dist (x : E) x'
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, norm_inv, inv_mul_le_iff₀ hc0, sub_sub_sub_cancel_left, norm_sub_rev (x : E)]
    refine h2.trans_eq ?_
    push_cast
    ring
  obtain ⟨x, hx, hfix, -⟩ := hcon.exists_fixedPoint' (isClosed_closedBall.isComplete) hT (mem_closedBall_self ε0.le) (edist_ne_top _ _)
  refine ⟨x, (mem_closedBall_zero_iff.mp hx).trans_lt e2, ?_⟩
  have h2 : c • x = y - N x := by
    have : c⁻¹ • (y - N x) = x := hfix
    rw [← this, smul_inv_smul₀ hc, this]
  have : Ψ x = N x + c • x := by simp [N]
  rw [this, h2, add_sub_cancel]

end Bolza.PaperSkeleton.ThetaChart.FieldInverse

#print axioms Bolza.PaperSkeleton.ThetaChart.FieldInverse.order_two
#print axioms Bolza.PaperSkeleton.ThetaChart.FieldInverse.scalar_bounds
#print axioms Bolza.PaperSkeleton.ThetaChart.FieldInverse.exists_small_preimage
