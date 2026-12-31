/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.WPNativeBeltramiDifferential
import Bolza.WPNativeQuadraticPullback
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric

/-! A map of the half-plane that changes small distances by a factor at most `k`, `k² < 7/5`, has
one orientation: its Jacobian has the same sign at each point of differentiability. The
derivative has the stretch bounds of the metric. No degree theory is used. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.ThetaChart.MarkingSign

open Complex Filter Set Topology
open scoped UpperHalfPlane
open WPNativeBeltramiDifferential (realDet real_matrix)
open WPNativeQuadraticPullback (upperExpression upperExpression_apply)

/-- Near each point, distances change by a factor at most `k`. -/
def LocalBound (k : ℝ) (f : ℍ → ℍ) : Prop :=
  ∀ z, ∃ r > 0, ∀ u ∈ Metric.ball z r, ∀ v ∈ Metric.ball z r, dist u v ≤ k * dist (f u) (f v) ∧ dist (f u) (f v) ≤ k * dist u v

/-! ### Plane geometry -/

def cross (p q : ℂ) : ℝ := p.re * q.im - p.im * q.re

theorem realDet_eq (L : ℂ →L[ℝ] ℂ) : realDet L = cross (L 1) (L I) := by
  rw [realDet, ← LinearMap.det_toMatrix basisOneI, real_matrix, Matrix.det_fin_two]
  simp [cross]
  ring

/-- Three points at almost the distances of a right isosceles triangle are not on a line. -/
theorem cross_ne_zero {p q : ℂ} {c κ : ℝ} (hc : 0 < c) (hκ : 1 ≤ κ) (h2 : κ ^ 2 < 7 / 5) (hp : c ≤ κ * ‖p‖ ∧ ‖p‖ ≤ κ * c)
    (hq : c ≤ κ * ‖q‖ ∧ ‖q‖ ≤ κ * c) (hd : 2 * c ^ 2 ≤ κ ^ 2 * ‖p - q‖ ^ 2 ∧ ‖p - q‖ ^ 2 ≤ 2 * (κ * c) ^ 2) : cross p q ≠ 0 := by
  intro h
  have hP := Complex.sq_norm p
  have hQ := Complex.sq_norm q
  have hD := Complex.sq_norm (p - q)
  simp only [normSq_apply, sub_re, sub_im] at hP hQ hD
  have e : (p.re * q.re + p.im * q.im) ^ 2 = (‖p‖ * ‖q‖) ^ 2 := by
    rw [mul_pow, hP, hQ]
    unfold cross at h
    linear_combination -(p.re * q.im - p.im * q.re) * h
  have p0 := norm_nonneg p
  have q0 := norm_nonneg q
  have k0 : 0 < κ := by linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with h' | h'
  · have hs : ‖p - q‖ ^ 2 = (‖p‖ - ‖q‖) ^ 2 := by linear_combination hD - hP - hQ - 2 * h'
    have a1 : κ * (‖p‖ - ‖q‖) ≤ (κ ^ 2 - 1) * c := by nlinarith
    have a2 : -((κ ^ 2 - 1) * c) ≤ κ * (‖p‖ - ‖q‖) := by nlinarith
    have a3 : (κ * (‖p‖ - ‖q‖)) ^ 2 ≤ ((κ ^ 2 - 1) * c) ^ 2 := sq_le_sq' a2 a1
    have a4 : (κ ^ 2 - 1) ^ 2 ≤ 1 := by nlinarith
    have a5 : ((κ ^ 2 - 1) * c) ^ 2 ≤ c ^ 2 := by rw [mul_pow]; nlinarith [sq_nonneg c]
    rw [hs, ← mul_pow] at hd
    nlinarith [hd.1, pow_pos hc 2]
  · have hs : ‖p - q‖ ^ 2 = (‖p‖ + ‖q‖) ^ 2 := by linear_combination hD - hP - hQ - 2 * h'
    have a1 : 2 * c ≤ κ * (‖p‖ + ‖q‖) := by linarith [hp.1, hq.1]
    have a2 : (2 * c) ^ 2 ≤ (κ * (‖p‖ + ‖q‖)) ^ 2 := pow_le_pow_left₀ (by linarith) a1 2
    rw [hs] at hd
    have a3 : (κ * (‖p‖ + ‖q‖)) ^ 2 ≤ κ ^ 2 * (2 * (κ * c) ^ 2) := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left hd.2 (sq_nonneg κ)
    have a4 : κ ^ 2 * κ ^ 2 < 2 := by nlinarith
    nlinarith [pow_pos hc 2]

/-! ### Distances in the plane chart -/

/-- `G` is a similarity of ratio `c` on `s` up to the factor `κ`. -/
def Near (G : ℂ → ℂ) (c κ : ℝ) (s : Set ℂ) : Prop :=
  ∀ u ∈ s, ∀ v ∈ s, c * ‖u - v‖ ≤ κ * ‖G u - G v‖ ∧ ‖G u - G v‖ ≤ κ * (c * ‖u - v‖)

private theorem sinh_le {θ : ℝ} (h : 1 < θ) : ∃ t₀ > 0, ∀ t, 0 ≤ t → t < t₀ → Real.sinh t ≤ θ * t := by
  have hd := (Real.hasDerivAt_sinh 0).isLittleO.def (sub_pos.mpr h)
  obtain ⟨e, he, hb⟩ := Metric.eventually_nhds_iff.mp hd
  refine ⟨e, he, fun t ht hte => ?_⟩
  have := hb (y := t) (by rwa [Real.dist_eq, sub_zero, abs_of_nonneg ht])
  simp only [Real.sinh_zero, sub_zero, Real.cosh_zero, smul_eq_mul, mul_one, Real.norm_eq_abs, abs_of_nonneg ht] at this
  linarith [le_abs_self (Real.sinh t - t)]

private theorem sqrt_mem {y a b θ : ℝ} (hy : 0 < y) (hθ : 0 < θ) (ha : y ≤ θ * a ∧ a ≤ θ * y) (hb : y ≤ θ * b ∧ b ≤ θ * y) :
    y ≤ θ * √(a * b) ∧ √(a * b) ≤ θ * y := by
  have a0 : 0 < a := by by_contra! h; nlinarith [ha.1]
  have b0 : 0 < b := by by_contra! h; nlinarith [hb.1]
  constructor
  · have : y / θ ≤ √(a * b) := by
      apply Real.le_sqrt_of_sq_le
      have h1 : y / θ ≤ a := by rw [div_le_iff₀ hθ]; linarith [ha.1]
      have h2 : y / θ ≤ b := by rw [div_le_iff₀ hθ]; linarith [hb.1]
      rw [sq]; exact mul_le_mul h1 h2 (by positivity) a0.le
    rw [div_le_iff₀ hθ] at this; linarith
  · rw [Real.sqrt_le_left (by positivity), sq]
    exact mul_le_mul ha.2 hb.2 b0.le (by positivity)

private theorem norm_eq (u v : ℍ) : ‖(u : ℂ) - v‖ = 2 * √(u.im * v.im) * Real.sinh (dist u v / 2) := by
  have h : 0 < √(u.im * v.im) := Real.sqrt_pos.mpr (mul_pos u.im_pos v.im_pos)
  rw [UpperHalfPlane.sinh_half_dist, Complex.dist_eq]
  field_simp

private theorem step {y Y θ k a A d e t₀ : ℝ} (hy : 0 < y) (hY : 0 < Y) (hθ : 1 < θ) (hk : 1 ≤ k) (ha : y ≤ θ * a)
    (hA : A ≤ θ * Y) (hs : ∀ t, 0 ≤ t → t < t₀ → Real.sinh t ≤ θ * t) (hd : 0 ≤ d) (he : 0 ≤ e) (hed : e ≤ k * d) (ht : e / 2 < t₀) :
    y * (2 * A * Real.sinh (e / 2)) ≤ θ ^ 3 * k * (Y * (2 * a * Real.sinh (d / 2))) := by
  have a0 : 0 < a := by by_contra! h; nlinarith
  have h1 := hs (e / 2) (by linarith) ht
  have h2 : d / 2 ≤ Real.sinh (d / 2) := Real.self_le_sinh_iff.mpr (by linarith)
  have s0 : 0 ≤ Real.sinh (e / 2) := Real.sinh_nonneg_iff.mpr (by linarith)
  have b1 : A * Real.sinh (e / 2) ≤ θ * Y * (θ * (k * d / 2)) :=
    mul_le_mul hA (h1.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith))) s0 (by positivity)
  have b2 : y * d ≤ θ * a * (2 * Real.sinh (d / 2)) := mul_le_mul ha (by linarith) hd (by positivity)
  calc y * (2 * A * Real.sinh (e / 2)) = 2 * y * (A * Real.sinh (e / 2)) := by ring
    _ ≤ 2 * y * (θ * Y * (θ * (k * d / 2))) := mul_le_mul_of_nonneg_left b1 (by linarith)
    _ = θ ^ 2 * Y * k * (y * d) := by ring
    _ ≤ θ ^ 2 * Y * k * (θ * a * (2 * Real.sinh (d / 2))) := mul_le_mul_of_nonneg_left b2 (by positivity)
    _ = _ := by ring

variable {f : ℍ → ℍ} {k : ℝ}

theorem LocalBound.continuous (h : LocalBound k f) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro z
  obtain ⟨r, hr, hb⟩ := h z
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have h0 : Tendsto (fun u => k * dist u z) (𝓝 z) (𝓝 0) := by
    have : Continuous fun u : ℍ => k * dist u z := by fun_prop
    simpa using this.tendsto z
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h0
  filter_upwards [Metric.ball_mem_nhds z hr] with u hu
  exact (hb u hu z (Metric.mem_ball_self hr)).2

private theorem im_near {g : ℍ → ℍ} (hg : Continuous g) (z : ℍ) {θ : ℝ} (hθ : 1 < θ) :
    ∀ᶠ u in 𝓝 z, (g z).im ≤ θ * (g u).im ∧ (g u).im ≤ θ * (g z).im := by
  have hc : Continuous fun u => (g u).im := UpperHalfPlane.continuous_im.comp hg
  have h0 := (g z).im_pos
  filter_upwards [(continuous_const.mul hc).continuousAt.eventually_const_lt (show (g z).im < θ * (g z).im by nlinarith),
    hc.continuousAt.eventually_lt_const (show (g z).im < θ * (g z).im by nlinarith)] with u h1 h2
  exact ⟨h1.le, h2.le⟩

/-- In the plane chart a small ball has almost the metric bounds. -/
theorem exists_near (hk : 1 ≤ k) (h : LocalBound k f) (z : ℍ) {κ : ℝ} (hκ : k < κ) :
    ∃ ρ > 0, Metric.ball (z : ℂ) ρ ⊆ {w | 0 < w.im} ∧ Near (upperExpression f) ((f z).im / z.im) κ (Metric.ball (z : ℂ) ρ) := by
  obtain ⟨θ, hθ, hθk⟩ : ∃ θ : ℝ, 1 < θ ∧ θ ^ 3 * k ≤ κ := by
    have hc : ContinuousAt (fun θ : ℝ => θ ^ 3 * k) 1 := by fun_prop
    obtain ⟨e, he, hb⟩ := Metric.eventually_nhds_iff.mp (hc.eventually_lt_const (show (1 : ℝ) ^ 3 * k < κ by simpa using hκ))
    exact ⟨1 + e / 2, by linarith, (hb (y := 1 + e / 2) (by rw [Real.dist_eq]; rw [abs_of_pos] <;> linarith)).le⟩
  obtain ⟨t₀, ht₀, hs⟩ := sinh_le hθ
  obtain ⟨r, hr, hb⟩ := h z
  have hy := z.im_pos
  have hY := (f z).im_pos
  have ev : ∀ᶠ u in 𝓝 z, u ∈ Metric.ball z r ∧ dist u z < t₀ / k ∧ (z.im ≤ θ * u.im ∧ u.im ≤ θ * z.im) ∧
      (f z).im ≤ θ * (f u).im ∧ (f u).im ≤ θ * (f z).im := by
    filter_upwards [Metric.ball_mem_nhds z hr, Metric.ball_mem_nhds z (show 0 < t₀ / k by positivity), im_near continuous_id z hθ,
      im_near h.continuous z hθ] with u h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  have ev' : ∀ᶠ w in 𝓝 (z : ℂ), ∃ u : ℍ, (u : ℂ) = w ∧ u ∈ Metric.ball z r ∧ dist u z < t₀ / k ∧ (z.im ≤ θ * u.im ∧ u.im ≤ θ * z.im) ∧
      (f z).im ≤ θ * (f u).im ∧ (f u).im ≤ θ * (f z).im := by
    rw [← UpperHalfPlane.isOpenEmbedding_coe.map_nhds_eq, eventually_map]
    exact ev.mono fun u hu => ⟨u, rfl, hu⟩
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.mp ev'
  refine ⟨ρ, hρ, fun w hw => ?_, fun w hw w' hw' => ?_⟩
  · obtain ⟨u, rfl, _⟩ := hball w hw
    exact u.im_pos
  obtain ⟨u, rfl, hu, hut, hui, huf⟩ := hball w hw
  obtain ⟨v, rfl, hv, hvt, hvi, hvf⟩ := hball w' hw'
  rw [upperExpression_apply, upperExpression_apply, norm_eq u v, norm_eq (f u) (f v)]
  obtain ⟨b1, b2⟩ := hb u hu v hv
  have hd : dist u v < 2 * (t₀ / k) := (dist_triangle_right u v z).trans_lt (by linarith)
  have hkd : k * dist u v < 2 * t₀ := by
    have : k * (2 * (t₀ / k)) = 2 * t₀ := by field_simp
    nlinarith
  have hd' : dist u v ≤ k * dist u v := le_mul_of_one_le_left dist_nonneg hk
  obtain ⟨s1, s2⟩ := sqrt_mem hy (by linarith) hui hvi
  obtain ⟨s3, s4⟩ := sqrt_mem hY (by linarith) huf hvf
  have k1 := step hy hY hθ hk s1 s4 hs dist_nonneg dist_nonneg b2 (by linarith)
  have k2 := step hY hy hθ hk s3 s2 hs dist_nonneg dist_nonneg b1 (by linarith)
  have p1 : 0 ≤ 2 * √(u.im * v.im) * Real.sinh (dist u v / 2) := by rw [← norm_eq]; exact norm_nonneg _
  have p2 : 0 ≤ 2 * √((f u).im * (f v).im) * Real.sinh (dist (f u) (f v) / 2) := by rw [← norm_eq]; exact norm_nonneg _
  constructor
  · rw [div_mul_eq_mul_div, div_le_iff₀ hy]
    refine k2.trans ((mul_le_mul_of_nonneg_right hθk (mul_nonneg hy.le p2)).trans_eq (by ring))
  · rw [div_mul_eq_mul_div, mul_div_assoc', le_div_iff₀ hy, mul_comm]
    exact k1.trans (mul_le_mul_of_nonneg_right hθk (mul_nonneg hY.le p1))

/-! ### The sign -/

/-- Twice the signed area of the image of a small right triangle at `p.1` with legs `p.2`. -/
def area (G : ℂ → ℂ) (p : ℂ × ℝ) : ℝ := cross (G (p.1 + p.2) - G p.1) (G (p.1 + p.2 * I) - G p.1)

private theorem legs {z₀ : ℂ} {ρ : ℝ} {p : ℂ × ℝ} (hp : p ∈ Metric.ball z₀ (ρ / 2) ×ˢ Ioo 0 (ρ / 2)) :
    p.1 ∈ Metric.ball z₀ ρ ∧ p.1 + p.2 ∈ Metric.ball z₀ ρ ∧ p.1 + p.2 * I ∈ Metric.ball z₀ ρ := by
  obtain ⟨h1, h2, h3⟩ := hp
  rw [Metric.mem_ball, Complex.dist_eq] at h1
  have n : ‖(p.2 : ℂ)‖ = p.2 := by rw [Complex.norm_real, Real.norm_of_nonneg h2.le]
  refine ⟨?_, ?_, ?_⟩ <;> rw [Metric.mem_ball, Complex.dist_eq]
  · linarith
  · rw [add_sub_right_comm]; exact (norm_add_le _ _).trans_lt (by linarith)
  · rw [add_sub_right_comm]; refine (norm_add_le _ _).trans_lt ?_; rw [norm_mul, norm_I, mul_one]; linarith

private theorem norm_one_sub_I : ‖(1 : ℂ) - I‖ ^ 2 = 2 := by
  rw [Complex.sq_norm, normSq_apply]; norm_num

theorem area_ne_zero {G : ℂ → ℂ} {c κ ρ : ℝ} {z₀ : ℂ} (hc : 0 < c) (hκ : 1 ≤ κ) (h2 : κ ^ 2 < 7 / 5) (hG : Near G c κ (Metric.ball z₀ ρ))
    {p : ℂ × ℝ} (hp : p ∈ Metric.ball z₀ (ρ / 2) ×ˢ Ioo 0 (ρ / 2)) : area G p ≠ 0 := by
  obtain ⟨m0, m1, m2⟩ := legs hp
  have hs : 0 < p.2 := hp.2.1
  have n : ‖(p.2 : ℂ)‖ = p.2 := by rw [Complex.norm_real, Real.norm_of_nonneg hs.le]
  have e1 := hG _ m1 _ m0
  have e2 := hG _ m2 _ m0
  have e3 := hG _ m1 _ m2
  rw [add_sub_cancel_left, n] at e1
  rw [add_sub_cancel_left, norm_mul, norm_I, n, mul_one] at e2
  have e : p.1 + (p.2 : ℂ) - (p.1 + p.2 * I) = p.2 * (1 - I) := by ring
  rw [e, norm_mul, n] at e3
  refine cross_ne_zero (mul_pos hc hs) hκ h2 e1 e2 ?_
  rw [sub_sub_sub_cancel_right]
  have q := norm_one_sub_I
  have g0 : 0 ≤ ‖G (p.1 + p.2) - G (p.1 + p.2 * I)‖ := norm_nonneg _
  constructor
  · have := pow_le_pow_left₀ (by positivity) e3.1 2
    calc 2 * (c * p.2) ^ 2 = (c * (p.2 * ‖(1 : ℂ) - I‖)) ^ 2 := by rw [mul_pow, mul_pow, mul_pow, q]; ring
      _ ≤ _ := this.trans_eq (mul_pow _ _ _)
  · refine (pow_le_pow_left₀ g0 e3.2 2).trans_eq ?_
    rw [mul_pow, mul_pow, mul_pow, q]; ring

theorem Near.continuousOn {G : ℂ → ℂ} {c κ : ℝ} {s : Set ℂ} (hc : 0 ≤ c) (hκ : 0 ≤ κ) (h : Near G c κ s) : ContinuousOn G s := by
  refine (LipschitzOnWith.of_dist_le_mul (K := ⟨κ * c, mul_nonneg hκ hc⟩) fun u hu v hv => ?_).continuousOn
  rw [Complex.dist_eq, Complex.dist_eq]
  exact ((h u hu v hv).2).trans_eq (mul_assoc _ _ _).symm

/-- One sign near each point. -/
theorem local_sign {G : ℂ → ℂ} {c κ ρ : ℝ} {z₀ : ℂ} (hc : 0 < c) (hκ : 1 ≤ κ) (h2 : κ ^ 2 < 7 / 5) (hρ : 0 < ρ)
    (hG : Near G c κ (Metric.ball z₀ ρ)) :
    (∀ᶠ p in 𝓝 z₀ ×ˢ 𝓝[>] (0 : ℝ), 0 < area G p) ∨ ∀ᶠ p in 𝓝 z₀ ×ˢ 𝓝[>] (0 : ℝ), area G p < 0 := by
  let D : Set (ℂ × ℝ) := Metric.ball z₀ (ρ / 2) ×ˢ Ioo 0 (ρ / 2)
  have hD : D ∈ 𝓝 z₀ ×ˢ 𝓝[>] (0 : ℝ) := prod_mem_prod (Metric.ball_mem_nhds _ (by linarith)) (Ioo_mem_nhdsGT (by linarith))
  have pre : IsPreconnected D := ((convex_ball _ _).prod (convex_Ioo _ _)).isPreconnected
  have gc := hG.continuousOn hc.le (by linarith)
  have c0 : ContinuousOn (fun p : ℂ × ℝ => G p.1) D := gc.comp (by fun_prop) fun p hp => (legs hp).1
  have c1 : ContinuousOn (fun p : ℂ × ℝ => G (p.1 + p.2)) D := gc.comp (by fun_prop) fun p hp => (legs hp).2.1
  have c2 : ContinuousOn (fun p : ℂ × ℝ => G (p.1 + p.2 * I)) D := gc.comp (by fun_prop) fun p hp => (legs hp).2.2
  have cont : ContinuousOn (area G) D := by
    have d1 := c1.sub c0
    have d2 := c2.sub c0
    exact ((continuous_re.comp_continuousOn d1).mul (continuous_im.comp_continuousOn d2)).sub
      ((continuous_im.comp_continuousOn d1).mul (continuous_re.comp_continuousOn d2))
  have ne : ∀ p ∈ D, area G p ≠ 0 := fun p hp => area_ne_zero hc hκ h2 hG hp
  by_cases hpos : ∀ p ∈ D, 0 < area G p
  · exact Or.inl (mem_of_superset hD hpos)
  · push Not at hpos
    obtain ⟨p, hp, hle⟩ := hpos
    refine Or.inr (mem_of_superset hD fun q hq => ?_)
    by_contra hn
    obtain ⟨w, hw, h0⟩ := pre.intermediate_value hp hq cont ⟨hle, not_lt.mp hn⟩
    exact ne w hw h0

private theorem isOpen_sign (G : ℂ → ℂ) (P : ℝ → Prop) : IsOpen {z : ℍ | ∀ᶠ p in 𝓝 (z : ℂ) ×ˢ 𝓝[>] (0 : ℝ), P (area G p)} := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  obtain ⟨U, hU, V, hV, h⟩ := mem_prod_iff.mp hz
  have : ∀ᶠ w : ℍ in 𝓝 z, U ∈ 𝓝 (w : ℂ) := (UpperHalfPlane.continuous_coe.tendsto z).eventually (eventually_mem_nhds_iff.mpr hU)
  exact this.mono fun w hw => mem_prod_iff.mpr ⟨U, hw, V, hV, h⟩

private theorem exists_factor {k : ℝ} (h2 : k ^ 2 < 7 / 5) : ∃ κ, k < κ ∧ κ ^ 2 < 7 / 5 := by
  have hc : ContinuousAt (fun x : ℝ => x ^ 2) k := by fun_prop
  obtain ⟨e, he, hb⟩ := Metric.eventually_nhds_iff.mp (hc.eventually_lt_const h2)
  exact ⟨k + e / 2, by linarith, hb (y := k + e / 2) (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos] <;> linarith)⟩

/-- One sign on the whole half-plane. -/
theorem global_sign (hk : 1 ≤ k) (h2 : k ^ 2 < 7 / 5) (h : LocalBound k f) :
    (∀ z : ℍ, ∀ᶠ p in 𝓝 (z : ℂ) ×ˢ 𝓝[>] (0 : ℝ), 0 < area (upperExpression f) p) ∨
      ∀ z : ℍ, ∀ᶠ p in 𝓝 (z : ℂ) ×ˢ 𝓝[>] (0 : ℝ), area (upperExpression f) p < 0 := by
  obtain ⟨κ, hκ, hκ2⟩ := exists_factor h2
  let A : Set ℍ := {z | ∀ᶠ p in 𝓝 (z : ℂ) ×ˢ 𝓝[>] (0 : ℝ), 0 < area (upperExpression f) p}
  let B : Set ℍ := {z | ∀ᶠ p in 𝓝 (z : ℂ) ×ˢ 𝓝[>] (0 : ℝ), area (upperExpression f) p < 0}
  have hAB : ∀ z, z ∈ A ∨ z ∈ B := fun z => by
    obtain ⟨ρ, hρ, _, hN⟩ := exists_near hk h z hκ
    exact local_sign (div_pos (f z).im_pos z.im_pos) (by linarith) hκ2 hρ hN
  have hdis : ∀ z, z ∈ A → z ∉ B := fun z ha hb => by
    have ha' : ∀ᶠ p in 𝓝 (z : ℂ) ×ˢ 𝓝[>] (0 : ℝ), 0 < area (upperExpression f) p := ha
    have hb' : ∀ᶠ p in 𝓝 (z : ℂ) ×ˢ 𝓝[>] (0 : ℝ), area (upperExpression f) p < 0 := hb
    obtain ⟨p, h1, h2⟩ := (ha'.and hb').exists
    exact lt_asymm h1 h2
  have hA : IsClopen A := by
    refine ⟨⟨?_⟩, isOpen_sign _ (0 < ·)⟩
    have : Aᶜ = B := by ext z; exact ⟨fun h => (hAB z).resolve_left h, fun hb ha => hdis z ha hb⟩
    rw [this]; exact isOpen_sign _ (· < 0)
  rcases isClopen_iff.mp hA with h0 | h1
  · exact Or.inr fun z => (hAB z).resolve_left (by rw [h0]; exact notMem_empty z)
  · exact Or.inl fun z => (h1 ▸ mem_univ z : z ∈ A)

/-! ### The derivative -/

private theorem tendsto_slope {G : ℂ → ℂ} {L : ℂ →L[ℝ] ℂ} {z : ℂ} (h : HasFDerivAt G L z) (v : ℂ) :
    Tendsto (fun t : ℝ => t⁻¹ • (G (z + t * v) - G z)) (𝓝[>] 0) (𝓝 (L v)) := by
  have g : HasDerivAt (fun t : ℝ => z + t * v) v 0 := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const v).const_add z
  have h' : HasFDerivAt G L (z + ((0 : ℝ) : ℂ) * v) := by simpa using h
  simpa using (h'.comp_hasDerivAt (0 : ℝ) g).tendsto_slope_zero_right

/-- **The derivative has the stretch bounds of the metric.** -/
theorem stretch (hk : 1 ≤ k) (h : LocalBound k f) {z : ℍ} {L : ℂ →L[ℝ] ℂ} (hL : HasFDerivAt (upperExpression f) L z) (v : ℂ) :
    (f z).im / z.im * ‖v‖ ≤ k * ‖L v‖ ∧ ‖L v‖ ≤ k * ((f z).im / z.im * ‖v‖) := by
  set c := (f z).im / z.im
  have key : ∀ κ, k < κ → c * ‖v‖ ≤ κ * ‖L v‖ ∧ ‖L v‖ ≤ κ * (c * ‖v‖) := by
    intro κ hκ
    obtain ⟨ρ, hρ, _, hN⟩ := exists_near hk h z hκ
    have lim := (tendsto_slope hL v).norm
    have small : ∀ᶠ t : ℝ in 𝓝[>] 0, (z : ℂ) + t * v ∈ Metric.ball (z : ℂ) ρ := by
      have hc : Continuous fun t : ℝ => (z : ℂ) + t * v := by fun_prop
      refine (hc.tendsto' 0 (z : ℂ) (by simp)).mono_left nhdsWithin_le_nhds |>.eventually (Metric.ball_mem_nhds _ hρ)
    have both : ∀ᶠ t : ℝ in 𝓝[>] 0, c * ‖v‖ ≤ κ * ‖t⁻¹ • (upperExpression f (z + t * v) - upperExpression f z)‖ ∧
        ‖t⁻¹ • (upperExpression f (z + t * v) - upperExpression f z)‖ ≤ κ * (c * ‖v‖) := by
      filter_upwards [small, self_mem_nhdsWithin] with t ht (h0 : 0 < t)
      obtain ⟨b1, b2⟩ := hN _ ht _ (Metric.mem_ball_self hρ)
      rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg h0.le] at b1 b2
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h0.le)]
      constructor
      · rw [← mul_le_mul_iff_right₀ h0]
        calc t * (c * ‖v‖) = c * (t * ‖v‖) := by ring
          _ ≤ _ := b1
          _ = _ := by field_simp
      · rw [inv_mul_le_iff₀ h0]
        exact b2.trans_eq (by ring)
    exact ⟨ge_of_tendsto (lim.const_mul κ) (both.mono fun _ h => h.1), le_of_tendsto lim (both.mono fun _ h => h.2)⟩
  have lim : Tendsto (fun κ : ℝ => κ) (𝓝[>] k) (𝓝 k) := tendsto_id.mono_left nhdsWithin_le_nhds
  exact ⟨ge_of_tendsto (lim.mul_const _) (eventually_mem_nhdsWithin.mono fun κ hκ => (key κ hκ).1),
    ge_of_tendsto (lim.mul_const _) (eventually_mem_nhdsWithin.mono fun κ hκ => (key κ hκ).2)⟩

private theorem det_ne_zero (hk : 1 ≤ k) (h2 : k ^ 2 < 7 / 5) (h : LocalBound k f) {z : ℍ} {L : ℂ →L[ℝ] ℂ}
    (hL : HasFDerivAt (upperExpression f) L z) : cross (L 1) (L I) ≠ 0 := by
  have hc : 0 < (f z).im / z.im := div_pos (f z).im_pos z.im_pos
  have e1 := stretch hk h hL 1
  have e2 := stretch hk h hL I
  have e3 := stretch hk h hL (1 - I)
  rw [norm_one, mul_one] at e1
  rw [norm_I, mul_one] at e2
  rw [map_sub] at e3
  have q := norm_one_sub_I
  refine cross_ne_zero hc hk h2 e1 e2 ⟨?_, ?_⟩
  · have := pow_le_pow_left₀ (by positivity) e3.1 2
    rw [mul_pow, q, mul_pow] at this; linarith
  · have := pow_le_pow_left₀ (norm_nonneg _) e3.2 2
    rw [mul_pow, mul_pow, q] at this; rw [mul_pow]; linarith

private theorem tendsto_area {G : ℂ → ℂ} {L : ℂ →L[ℝ] ℂ} {z : ℂ} (h : HasFDerivAt G L z) :
    Tendsto (fun t : ℝ => (t⁻¹) ^ 2 * area G (z, t)) (𝓝[>] 0) (𝓝 (cross (L 1) (L I))) := by
  have a := tendsto_slope h 1
  have b := tendsto_slope h I
  have re := fun {g : ℝ → ℂ} {w : ℂ} (h : Tendsto g (𝓝[>] 0) (𝓝 w)) => (continuous_re.tendsto w).comp h
  have im := fun {g : ℝ → ℂ} {w : ℂ} (h : Tendsto g (𝓝[>] 0) (𝓝 w)) => (continuous_im.tendsto w).comp h
  refine (((re a).mul (im b)).sub ((im a).mul (re b))).congr fun t => ?_
  simp only [Function.comp_apply, area, cross, Complex.smul_re, Complex.smul_im, smul_eq_mul, mul_one]
  ring

/-- **One orientation.** The Jacobian is positive at each point of differentiability, or negative at each one. -/
theorem orientation (hk : 1 ≤ k) (h2 : k ^ 2 < 7 / 5) (h : LocalBound k f) :
    (∀ (z : ℍ) (L : ℂ →L[ℝ] ℂ), HasFDerivAt (upperExpression f) L z → 0 < realDet L) ∨
      ∀ (z : ℍ) (L : ℂ →L[ℝ] ℂ), HasFDerivAt (upperExpression f) L z → realDet L < 0 := by
  have at_zero : ∀ z : ℂ, Tendsto (fun t : ℝ => (z, t)) (𝓝[>] 0) (𝓝 z ×ˢ 𝓝[>] 0) := fun z => tendsto_const_nhds.prodMk tendsto_id
  refine (global_sign hk h2 h).imp (fun hs z L hL => ?_) fun hs z L hL => ?_ <;> rw [realDet_eq]
  · refine lt_of_le_of_ne (ge_of_tendsto (tendsto_area hL) ?_) (det_ne_zero hk h2 h hL).symm
    exact ((at_zero z).eventually (hs z)).mono fun t ht => mul_nonneg (sq_nonneg _) ht.le
  · refine lt_of_le_of_ne (le_of_tendsto (tendsto_area hL) ?_) (det_ne_zero hk h2 h hL)
    exact ((at_zero z).eventually (hs z)).mono fun t ht => mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) ht.le

end Bolza.PaperSkeleton.ThetaChart.MarkingSign

#print axioms Bolza.PaperSkeleton.ThetaChart.MarkingSign.stretch
#print axioms Bolza.PaperSkeleton.ThetaChart.MarkingSign.orientation
