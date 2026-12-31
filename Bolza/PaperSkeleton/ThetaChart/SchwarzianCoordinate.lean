/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.ThetaChart.SmallSchwarzian
import Bolza.PaperSkeleton.ThetaChart.ProjectiveDeck
import Bolza.PaperSkeleton.ThetaChart.QCAffinePremises
import Bolza.PaperSkeleton.ThetaChart.Variational.Reproducing

/-! The coordinate `c(μ) = y² S(f_μ)` on the lower half-plane: Lipschitz in the supremum norm of
`μ`, continuous on a ball of harmonic fields and on the path `s ↦ c(s μ)`, with a Lipschitz
section near `0`. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.ThetaChart.SchwarzianCoordinate

open Complex Filter Metric MeasureTheory Set Topology Model RiemannDynamics SmallSchwarzian
open QCLocalWeyl (differentiableOn_of_coefficient_zero)
open Variational.AffineFamily (exists_affine_solution_family)
open Variational (exists_reproducing_constant)
open WPNativeReflectedBanach WPNativeReflectedDeckAction
open WPNativeReflectedHarmonic (Lower)
open scoped ComplexConjugate UpperHalfPlane

attribute [local instance] lowerTopology reflectedComplete

local notation "S" => KYBall.KYRatioSchwarzian.schwarzian
local notation "M" => BoundaryAgreement.real

/-- `g` is the normalized plane solution for the coefficient `μ`, which counts almost everywhere. -/
def Normal (μ : ℂ → ℂ) (g : ℂ → ℂ) : Prop := ∃ b : BeltramiCoeff, (∀ᵐ z : ℂ, b.μ z = μ z) ∧ IsQCAnalytic g b ∧ g 0 = 0 ∧ g 1 = 1

theorem normal_of_solves {Q : BoundedContinuousFunction Lower ℂ} {g : ℂ → ℂ} (h : Solves Q g) : Normal (coef Q) g := by
  obtain ⟨b, hb, h⟩ := h
  exact ⟨b, Eventually.of_forall hb, h⟩

theorem Normal.unique {μ ν f g : ℂ → ℂ} (hf : Normal μ f) (hg : Normal ν g) (h : ∀ᵐ z : ℂ, μ z = ν z) : f = g := by
  obtain ⟨a, ha, hf, hf'⟩ := hf
  obtain ⟨b, hb, hg⟩ := hg
  have e : ∀ᵐ z : ℂ, a.μ z = b.μ z := by
    filter_upwards [ha, hb, h] with z h1 h2 h3
    rw [h1, h2, h3]
  exact (mrmt_unique_normalized b).unique ⟨QCAffineTransport.IsQCAnalytic.congr_coeff hf e, hf'⟩ hg

theorem exists_normal {μ : ℂ → ℂ} {k : ℝ} (hμ : Measurable μ) (hk : k < 1) (h : ∀ᵐ z : ℂ, ‖μ z‖ ≤ k) : ∃ g, Normal μ g := by
  let b : BeltramiCoeff := ⟨μ, hμ, (eLpNormEssSup_le_of_ae_bound h).trans_lt (ENNReal.ofReal_lt_one.mpr hk)⟩
  obtain ⟨g, hg⟩ := (mrmt_unique_normalized b).exists
  exact ⟨g, b, Eventually.of_forall fun _ => rfl, hg⟩

theorem Normal.low {μ g : ℂ → ℂ} (h : Normal μ g) (h0 : ∀ᵐ z : ℂ, z.im ≤ 0 → μ z = 0) :
    DifferentiableOn ℂ g Low ∧ InjOn g Low ∧ ∀ z ∈ Low, deriv g z ≠ 0 := by
  obtain ⟨b, hb, hg, -⟩ := h
  have hd : DifferentiableOn ℂ g Low := differentiableOn_of_coefficient_zero hg low_open (by
    filter_upwards [hb, h0] with z h1 h2 hz
    rw [h1, h2 (le_of_lt hz)])
  exact ⟨hd, hg.1.1.injective.injOn, fun z hz => HolomorphicDerivative.deriv_ne_zero_of_injOn low_open hd hg.1.1.injective.injOn hz⟩

/-- The weighted Schwarzian at a point below. -/
def value (g : ℂ → ℂ) (v : Lower) : ℂ := ((v.val.im ^ 2 : ℝ) : ℂ) * S g v.val

theorem Normal.bound {μ g : ℂ → ℂ} (h : Normal μ g) (h0 : ∀ᵐ z : ℂ, z.im ≤ 0 → μ z = 0) (v : Lower) : ‖value g v‖ ≤ 3 / 2 := by
  obtain ⟨hd, hi, hne⟩ := h.low h0
  have hN : (2 * v.val.im) ^ 2 * ‖S g v.val‖ ≤ 6 := by
    rw [QCSchwarzianFormula.schwarzian_eq_iterated
      (hd.analyticOnNhd low_open _ v.property) (hne _ v.property)]
    exact QCAffinePremises.lowerNehari g hd hi v.val v.property
  rw [value, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  linarith

/-- A representative with the bound at each point. -/
theorem exists_bounded {μ : ℂ → ℂ} {k : ℝ} (hk : 0 ≤ k) (hμ : Measurable μ) (h : ∀ᵐ z : ℂ, ‖μ z‖ ≤ k) (h0 : ∀ᵐ z : ℂ, z.im ≤ 0 → μ z = 0) :
    ∃ ν : ℂ → ℂ, Measurable ν ∧ (∀ z, ‖ν z‖ ≤ k) ∧ (∀ z : ℂ, z.im ≤ 0 → ν z = 0) ∧ ∀ᵐ z : ℂ, ν z = μ z := by
  classical
  refine ⟨fun z => if 0 < z.im ∧ ‖μ z‖ ≤ k then μ z else 0, ?_, fun z => ?_, fun z hz => ite_eq_right fun h => not_lt.mpr hz h.1, ?_⟩
  · have hIm : MeasurableSet {z : ℂ | (0 : ℝ) < z.im} :=
      measurableSet_lt measurable_const continuous_im.measurable
    have hNorm : MeasurableSet {z : ℂ | ‖μ z‖ ≤ k} :=
      measurableSet_le hμ.norm measurable_const
    exact Measurable.ite (hIm.inter hNorm) hμ measurable_const
  · dsimp only
    split_ifs with h
    · exact h.2
    · rwa [norm_zero]
  · filter_upwards [h, h0] with z h1 h2
    by_cases hz : 0 < z.im
    · exact ite_eq_left ⟨hz, h1⟩
    · rw [h2 (not_lt.mp hz)]; exact ite_self _

set_option maxHeartbeats 1000000 in
/-- **The coordinate is Lipschitz in the supremum norm.** `‖c(μ) − c(ν)‖ ≤ 3 δ / (1 − m)` if `‖μ‖ ≤ m < 1` and `‖ν − μ‖ ≤ δ`. -/
theorem dist_le {μ ν f g : ℂ → ℂ} {m δ : ℝ} (hμ : Measurable μ) (hν : Measurable ν) (hm0 : 0 ≤ m) (hm : m < 1) (hδ : 0 < δ)
    (h1 : ∀ᵐ z : ℂ, ‖μ z‖ ≤ m) (h2 : ∀ᵐ z : ℂ, ‖ν z - μ z‖ ≤ δ) (z1 : ∀ᵐ z : ℂ, z.im ≤ 0 → μ z = 0) (z2 : ∀ᵐ z : ℂ, z.im ≤ 0 → ν z = 0)
    (hf : Normal μ f) (hg : Normal ν g) (v : Lower) : ‖value g v - value f v‖ ≤ 3 * δ / (1 - m) := by
  have hm' : 0 < 1 - m := by linarith
  by_cases hδm : 1 - m ≤ δ
  · have a := norm_sub_le (value g v) (value f v)
    have b := hf.bound z1 v
    have c := hg.bound z2 v
    have : 3 ≤ 3 * δ / (1 - m) := (le_div_iff₀ hm').mpr (by linarith)
    linarith
  rw [not_le] at hδm
  obtain ⟨κ, κm, κb, κ0, κe⟩ := exists_bounded hm0 hμ h1 z1
  obtain ⟨η, ηm, ηb, η0, ηe⟩ := exists_bounded hδ.le (hν.sub hμ) h2 (by
    filter_upwards [z1, z2] with z a b hz
    rw [Pi.sub_apply, a hz, b hz, sub_zero])
  obtain ⟨c₁, -, hfam⟩ := exists_affine_solution_family
  obtain ⟨W, hW, -, hS, -⟩ := hfam κ η m δ κm ηm κb ηb κ0 η0 hm hδ
  let R := (1 - m) / δ
  have R1 : 1 < R := (one_lt_div hδ).mpr hδm
  have hN : ∀ t : ℂ, ‖t‖ < R → Normal (fun z => κ z + t * η z) (W t) := fun t ht => by
    obtain ⟨b, hb, h⟩ := hW t ht
    exact ⟨b, Eventually.of_forall hb, h⟩
  have hz (t : ℂ) : ∀ᵐ z : ℂ, z.im ≤ 0 → κ z + t * η z = 0 := Eventually.of_forall fun z hz => by rw [κ0 z hz, η0 z hz, mul_zero, add_zero]
  have e0 : W 0 = f := (hN 0 (by rw [norm_zero]; exact one_pos.trans R1)).unique hf (by
    filter_upwards [κe] with z h
    rw [h, zero_mul, add_zero])
  have e1 : W 1 = g := (hN 1 (by rwa [norm_one])).unique hg (by
    filter_upwards [κe, ηe] with z h h'
    rw [h, h', one_mul, Pi.sub_apply, add_sub_cancel])
  have hd : DifferentiableOn ℂ (fun t => value (W t) v) (ball 0 R) := by
    have := ((hS v.val v.property).differentiableOn).const_mul ((v.val.im ^ 2 : ℝ) : ℂ)
    refine (this.mono fun t ht => mem_ball_zero_iff.mp ht).congr fun t ht => ?_
    obtain ⟨hd, -, hne⟩ := (hN t (mem_ball_zero_iff.mp ht)).low (hz t)
    rw [value, QCSchwarzianFormula.schwarzian_eq_iterated
      (hd.analyticOnNhd low_open _ v.property) (hne _ v.property)]
    <;> rfl
  have key := dist_le_div_mul_dist_of_mapsTo_ball (f := fun t => value (W t) v) (c := 0) (R₁ := R) (R₂ := 3) (z := 1) hd (fun t ht => by
    rw [mem_closedBall, dist_eq_norm]
    have a := norm_sub_le (value (W t) v) (value (W 0) v)
    have b := (hN t (mem_ball_zero_iff.mp ht)).bound (hz t) v
    have c := (hN 0 (by rw [norm_zero]; exact one_pos.trans R1)).bound (hz 0) v
    linarith) (by simpa using R1)
  rw [e0, e1, dist_eq_norm, dist_zero_right, norm_one, mul_one] at key
  refine key.trans_eq ?_
  simp only [R]
  field_simp

/-- The norm in the space is the supremum of the values. -/
theorem space_le {Γ : Subgroup (ℍ ≃ᵢ ℍ)} {P Q : reflectedSpace Γ} {C : ℝ} (hC : 0 ≤ C) (h : ∀ v : Lower, ‖P.val v - Q.val v‖ ≤ C) : ‖P - Q‖ ≤ C :=
  (BoundedContinuousFunction.norm_le (f := (P - Q).val) hC).mpr h

/-- **Statement 1, supremum form.** `Ψ` is Lipschitz near each `Q` whose coefficient has the bound `2 ‖Q‖ < 1`. -/
theorem image_dist_le {Γ : Subgroup (ℍ ≃ᵢ ℍ)} {Ψ : reflectedSpace Γ → reflectedSpace Γ} (h : IsImage Ψ) {P Q : reflectedSpace Γ}
    (hP : 2 * ‖P‖ < 1) (hQ : 2 * ‖Q‖ < 1) : ‖Ψ P - Ψ Q‖ ≤ 6 * ‖P - Q‖ / (1 - 2 * ‖Q‖) := by
  by_cases e : P = Q
  · rw [e, sub_self, sub_self, norm_zero, mul_zero, zero_div]
  have p : 0 < ‖P - Q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr e)
  have q : 0 < 1 - 2 * ‖Q‖ := by linarith
  obtain ⟨f, hf⟩ := exists_solves (Q := Q.val) hQ
  obtain ⟨g, hg⟩ := exists_solves (Q := P.val) hP
  refine space_le (by positivity) fun v => ?_
  rw [h P g hg v, h Q f hf v]
  refine (dist_le (coef_measurable _) (coef_measurable _) (by positivity) hQ (mul_pos two_pos p) (Eventually.of_forall (coef_le Q.val))
    (Eventually.of_forall fun z => ?_) (Eventually.of_forall fun z hz => coef_off _ hz) (Eventually.of_forall fun z hz => coef_off _ hz)
    (normal_of_solves hf) (normal_of_solves hg) v).trans_eq (by ring)
  have : coef P.val z - coef Q.val z = coef (P - Q).val z := by
    change _ = coef (P.val - Q.val) z
    simp only [coef, map_sub, Pi.sub_apply]; ring
  rw [this]
  exact coef_le _ z

theorem image_continuousOn {Γ : Subgroup (ℍ ≃ᵢ ℍ)} {Ψ : reflectedSpace Γ → reflectedSpace Γ} (h : IsImage Ψ) :
    ContinuousOn Ψ {Q | 2 * ‖Q‖ < 1} := by
  intro Q hQ
  have q : 0 < 1 - 2 * ‖Q‖ := by have : 2 * ‖Q‖ < 1 := hQ; linarith
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have hc : Continuous fun P : reflectedSpace Γ => 6 * ‖P - Q‖ / (1 - 2 * ‖Q‖) := by fun_prop
  have h0 : Tendsto (fun P : reflectedSpace Γ => 6 * ‖P - Q‖ / (1 - 2 * ‖Q‖)) (𝓝[{Q | 2 * ‖Q‖ < 1}] Q) (𝓝 0) := by
    have := hc.tendsto Q
    rw [sub_self, norm_zero, mul_zero, zero_div] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h0
  filter_upwards [self_mem_nhdsWithin] with P hP
  exact image_dist_le h hP hQ

theorem scalar {a t : ℝ} (ha : a ^ 2 ≤ 0.298793) (h0 : 0 ≤ t) (ht : t ≤ 0.30) : a * t ≤ 0.164 := by
  have h2 : a ≤ 0.54665 := by nlinarith
  calc a * t ≤ 0.54665 * 0.30 := mul_le_mul h2 ht h0 (by norm_num)
    _ ≤ 0.164 := by norm_num

/-- **Statement 1.** `V` is the space of harmonic fields with the WP norm, `J` its inclusion and `a` the constant of the supremum bound.
On the closed ball of radius `.30` the coefficient is at most `.164`, and `Ψ ∘ J` is continuous. -/
theorem ball_continuousOn {Γ : Subgroup (ℍ ≃ᵢ ℍ)} {Ψ : reflectedSpace Γ → reflectedSpace Γ} (h : IsImage Ψ) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (J : V →L[ℂ] reflectedSpace Γ) {a : ℝ} (ha : a ^ 2 ≤ 0.298793) (hJ : ∀ F, 2 * ‖J F‖ ≤ a * ‖F‖) :
    (∀ F ∈ closedBall (0 : V) 0.30, ∀ z, ‖coef (J F).val z‖ ≤ 0.164) ∧ ContinuousOn (fun F => Ψ (J F)) (closedBall 0 0.30) := by
  have small : ∀ F ∈ closedBall (0 : V) 0.30, 2 * ‖J F‖ ≤ 0.164 := fun F hF =>
    (hJ F).trans (scalar ha (norm_nonneg F) (mem_closedBall_zero_iff.mp hF))
  have hc : ContinuousOn J (closedBall 0 0.30) := J.continuous.continuousOn
  have hm : MapsTo J (closedBall 0 0.30) {Q : reflectedSpace Γ | 2 * ‖Q‖ < 1} := by
    intro F hF
    exact (small F hF).trans_lt (by norm_num : (0.164 : ℝ) < 1)
  exact ⟨fun F hF z => (coef_le _ z).trans (small F hF), ContinuousOn.comp (g := Ψ) (image_continuousOn h) hc hm⟩

/-- The coefficient is invariant almost everywhere. -/
def Invariant (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (μ : ℂ → ℂ) : Prop :=
  ∀ (g : Γ) (p q r s : ℝ), p * s - q * r = 1 → (∀ z : ℍ, (((g : ℍ ≃ᵢ ℍ) z : ℍ) : ℂ) = M p q r s z) →
    ∀ᵐ z : ℂ, μ (M p q r s z) * ((r : ℂ) * z + s) ^ 2 = μ z * conj ((r : ℂ) * z + s) ^ 2

/-- The coordinate of an invariant coefficient is in the space. -/
theorem exists_coordinate (B : Reference.BolzaWitness) {μ : ℂ → ℂ} {k : ℝ} (hμ : Measurable μ) (hk : k < 1) (hb : ∀ᵐ z : ℂ, ‖μ z‖ ≤ k)
    (h0 : ∀ᵐ z : ℂ, z.im ≤ 0 → μ z = 0) (hinv : Invariant B.geometry.group μ) :
    ∃ P : reflectedSpace B.geometry.group, ∀ g, Normal μ g → ∀ v, P.val v = value g v := by
  let b : BeltramiCoeff := ⟨μ, hμ, (eLpNormEssSup_le_of_ae_bound hb).trans_lt (ENNReal.ofReal_lt_one.mpr hk)⟩
  obtain ⟨g, hq, g0, g1⟩ := (mrmt_unique_normalized b).exists
  have hg : Normal μ g := ⟨b, Eventually.of_forall fun _ => rfl, hq, g0, g1⟩
  obtain ⟨hd, -, hne⟩ := hg.low h0
  obtain ⟨P, -, hP⟩ := exists_quadratic B.geometry.group (schwarzian_differentiable hd hne)
    (QCComparisonSchwarzian.deck_covariance B.geometry g (hd.analyticOnNhd low_open) (fun v => hne _ v.property)
      (ProjectiveDeck.projective (X := Reference.surface B) hq g0 g1 hinv)) (by norm_num : (0 : ℝ) ≤ 3 / 2) fun v => by
        have := hg.bound h0 v
        rwa [value, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at this
  exact ⟨P, fun f hf => by rw [hf.unique hg (Eventually.of_forall fun _ => rfl)]; exact hP⟩

/-- **Statement 2.** The path `s ↦ c(s μ)` on `[0, 1]` for an invariant coefficient with supremum `k < 1`. -/
theorem exists_path (B : Reference.BolzaWitness) {μ : ℂ → ℂ} {k : ℝ} (hμ : Measurable μ) (hk0 : 0 < k) (hk : k < 1) (hb : ∀ᵐ z : ℂ, ‖μ z‖ ≤ k)
    (h0 : ∀ᵐ z : ℂ, z.im ≤ 0 → μ z = 0) (hinv : Invariant B.geometry.group μ) :
    ∃ y : ℝ → reflectedSpace B.geometry.group, y 0 = 0 ∧ ContinuousOn y (Icc 0 1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ‖y t - y s‖ ≤ 3 * k / (1 - k) * |t - s|) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, (∃ g, Normal (fun z => s * μ z) g) ∧ ∀ g, Normal (fun z => s * μ z) g → ∀ v, (y s).val v = value g v := by
  have hm (s : ℝ) : Measurable fun z => (s : ℂ) * μ z := hμ.const_mul _
  have hn {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : ∀ᵐ z : ℂ, ‖(s : ℂ) * μ z‖ ≤ k := by
    filter_upwards [hb] with z hz
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans hz
  have hz (s : ℝ) : ∀ᵐ z : ℂ, z.im ≤ 0 → (s : ℂ) * μ z = 0 := by
    filter_upwards [h0] with z h hz
    rw [h hz, mul_zero]
  have hi (s : ℝ) : Invariant B.geometry.group fun z => (s : ℂ) * μ z := fun g p q r s' h hγ => by
    filter_upwards [hinv g p q r s' h hγ] with z hz
    linear_combination (s : ℂ) * hz
  have hP : ∀ s : ℝ, ∃ P : reflectedSpace B.geometry.group, s ∈ Icc (0 : ℝ) 1 → ∀ g, Normal (fun z => (s : ℂ) * μ z) g → ∀ v, P.val v = value g v := fun s => by
    by_cases hs : s ∈ Icc (0 : ℝ) 1
    · obtain ⟨P, hP⟩ := exists_coordinate B (hm s) hk (hn hs) (hz s) (hi s)
      exact ⟨P, fun _ => hP⟩
    · exact ⟨0, fun h => absurd h hs⟩
  choose y hy using hP
  have lip : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ‖y t - y s‖ ≤ 3 * k / (1 - k) * |t - s| := by
    intro s hs t ht
    have hk' : 0 < 1 - k := by linarith
    by_cases e : t = s
    · rw [e, sub_self, sub_self, norm_zero, abs_zero, mul_zero]
    have p : 0 < |t - s| := abs_pos.mpr (sub_ne_zero.mpr e)
    obtain ⟨f, hf⟩ := exists_normal (hm s) hk (hn hs)
    obtain ⟨g, hg⟩ := exists_normal (hm t) hk (hn ht)
    refine space_le (by positivity) fun v => ?_
    rw [hy t ht g hg v, hy s hs f hf v]
    refine (dist_le (hm s) (hm t) hk0.le hk (mul_pos p hk0) (hn hs) ?_ (hz s) (hz t) hf hg v).trans_eq (by ring)
    filter_upwards [hb] with z hz
    rw [← sub_mul, ← ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    gcongr
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  refine ⟨y, ?_, ?_, lip, fun s hs => ⟨exists_normal (hm s) hk (hn hs), hy s hs⟩⟩
  · apply Subtype.ext
    ext v
    have : Normal (fun z => ((0 : ℝ) : ℂ) * μ z) id :=
      ⟨QCAffineTransport.BeltramiCoeff.zero, Eventually.of_forall fun z => by simp only [ofReal_zero, zero_mul]; rfl, QCAffineTransport.isQCAnalytic_id, rfl, rfl⟩
    refine (hy 0 i0 id this v).trans ?_
    rw [value, schwarzian_id, mul_zero]; rfl
  · have : LipschitzOnWith (Real.toNNReal (3 * k / (1 - k))) y (Icc 0 1) := LipschitzOnWith.of_dist_le_mul fun t ht s hs => by
      rw [Real.coe_toNNReal _ (by have : 0 < 1 - k := by linarith
                                  positivity), dist_eq_norm, Real.dist_eq]
      exact lip s hs t ht
    exact this.continuousOn

section Section
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- With the hypotheses of `FieldInverse.exists_small_preimage`, `Ψ` expands distances near `0`. -/
theorem exists_lower_bound (e : ι → E →ₗ[ℂ] ℂ) {C D : ℝ} (hC : ∀ i x, ‖e i x‖ ≤ C * ‖x‖)
    (hD0 : 0 < D) (hD : ∀ x b, 0 ≤ b → (∀ i, ‖e i x‖ ≤ b) → ‖x‖ ≤ D * b) {Ψ : E → E} {ρ b : ℝ} (hρ : 0 < ρ)
    (hb : ∀ i x, ‖x‖ < ρ → ‖e i (Ψ x)‖ ≤ b) (h0 : Ψ 0 = 0) {c : ℂ} (hc : c ≠ 0)
    (hd : ∀ i x v, DifferentiableOn ℂ (fun t : ℂ => e i (Ψ (x + t • v))) {t | ‖x + t • v‖ < ρ})
    (h1 : ∀ i v, HasDerivAt (fun t : ℂ => e i (Ψ (t • v))) (e i (c • v)) 0) :
    ∃ ε, 0 < ε ∧ ∀ x y, ‖x‖ ≤ ε → ‖y‖ ≤ ε → ‖c‖ / 2 * ‖x - y‖ ≤ ‖Ψ x - Ψ y‖ := by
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
  let ε := min (ρ / 8) (‖c‖ * ρ ^ 2 / (64 * D * m))
  have ε0 : 0 < ε := by positivity
  have e1 : 4 * ε < ρ := by
    have : ε ≤ ρ / 8 := min_le_left _ _
    linarith
  have e3 : D * (32 * m * ε / ρ ^ 2) ≤ ‖c‖ / 2 := by
    have : ε ≤ ‖c‖ * ρ ^ 2 / (64 * D * m) := min_le_right _ _
    calc _ ≤ D * (32 * m * (‖c‖ * ρ ^ 2 / (64 * D * m)) / ρ ^ 2) := by gcongr
      _ = ‖c‖ / 2 := by field_simp; norm_num
  refine ⟨ε, ε0, fun x y hx hy => ?_⟩
  have lip : ‖N x - N y‖ ≤ ‖c‖ / 2 * ‖x - y‖ := by
    have := hD (N x - N y) (32 * m * ε / ρ ^ 2 * ‖x - y‖) (by positivity) fun i => by
      rw [map_sub]
      exact FieldInverse.scalar_bounds hρ (hN i) (hNd i) (by rw [hN0, map_zero]) (hN1 i) ε0 e1 hx hy
    refine this.trans ?_
    rw [← mul_assoc]
    gcongr
  have h2 : c • (x - y) = (Ψ x - Ψ y) - (N x - N y) := by simp only [N, smul_sub]; abel
  have h3 := norm_sub_le (Ψ x - Ψ y) (N x - N y)
  rw [← h2, norm_smul] at h3
  linarith

end Section

theorem image_differentiableOn {Γ : Subgroup (ℍ ≃ᵢ ℍ)}
    {Ψ : reflectedSpace Γ → reflectedSpace Γ} (hI : IsImage Ψ)
    (v : Lower) (x w : reflectedSpace Γ) :
    DifferentiableOn ℂ (fun t : ℂ => reading Γ v (Ψ (x + t • w)))
      {t | ‖x + t • w‖ < 1 / 4} := by
  refine (hI.differentiableOn exists_affine_solution_family v x w).mono ?_
  intro t ht
  apply (subunitCoefficient_iff _).mpr
  change 2 * ‖x + t • w‖ < 1
  change ‖x + t • w‖ < 1 / 4 at ht
  linarith

/-- **Statement 3.** `Ψ` has a Lipschitz section on a ball about `0`, with values in a given ball. -/
theorem exists_section (B : Reference.BolzaWitness) {Ψ : reflectedSpace B.geometry.group → reflectedSpace B.geometry.group} (hI : IsImage Ψ) {r : ℝ} (hr : 0 < r) :
    ∃ s, 0 < s ∧ ∃ (h : reflectedSpace B.geometry.group → reflectedSpace B.geometry.group) (L : NNReal), h 0 = 0 ∧ LipschitzOnWith L h (closedBall 0 s) ∧
      ∀ y ∈ closedBall (0 : reflectedSpace B.geometry.group) s, ‖h y‖ < r ∧ Ψ (h y) = y := by
  obtain ⟨c, hc, hder⟩ := exists_derivative (Γ := B.geometry.group)
    exists_affine_solution_family exists_reproducing_constant
  have hc0 : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have small {Q : reflectedSpace B.geometry.group} (h : ‖Q‖ < 1 / 4) : 2 * ‖Q.val‖ < 1 := by
    have : ‖Q.val‖ = ‖Q‖ := rfl
    rw [this]; linarith
  have a1 : ∀ (v : Lower) (Q : reflectedSpace B.geometry.group), ‖reading B.geometry.group v Q‖ ≤ 1 * ‖Q‖ := fun v Q => by rw [one_mul]; exact Q.val.norm_coe_le_norm v
  have a2 : ∀ (Q : reflectedSpace B.geometry.group) (b : ℝ), 0 ≤ b → (∀ v, ‖reading B.geometry.group v Q‖ ≤ b) → ‖Q‖ ≤ 1 * b := fun Q b hb h => by
    rw [one_mul]; exact (BoundedContinuousFunction.norm_le hb).mpr h
  have a3 : ∀ (v : Lower) (Q : reflectedSpace B.geometry.group), ‖Q‖ < 1 / 4 → ‖reading B.geometry.group v (Ψ Q)‖ ≤ 3 / 2 := fun v Q hQ => by
    obtain ⟨g, hg⟩ := exists_solves (small hQ)
    rw [show reading _ v (Ψ Q) = _ from hI Q g hg v]
    exact (normal_of_solves hg).bound (Eventually.of_forall fun z hz => coef_off _ hz) v
  obtain ⟨ε, ε0, low⟩ := exists_lower_bound (reading B.geometry.group) a1 one_pos a2 (by norm_num) a3 hI.zero hc (image_differentiableOn hI) (hder Ψ hI)
  obtain ⟨s, hs, key⟩ := FieldInverse.exists_small_preimage (reading B.geometry.group) a1 one_pos a2 (by norm_num) a3 hI.zero hc (image_differentiableOn hI) (hder Ψ hI)
    (lt_min hr ε0)
  have hh : ∀ y : reflectedSpace B.geometry.group, ∃ x : reflectedSpace B.geometry.group, y ∈ closedBall (0 : reflectedSpace B.geometry.group) s → ‖x‖ < min r ε ∧ Ψ x = y := fun y => by
    by_cases hy : y ∈ closedBall (0 : reflectedSpace B.geometry.group) s
    · obtain ⟨x, hx⟩ := key y (mem_closedBall_zero_iff.mp hy)
      exact ⟨x, fun _ => hx⟩
    · exact ⟨0, fun h => absurd h hy⟩
  choose h hh using hh
  have bound : ∀ x ∈ closedBall (0 : reflectedSpace B.geometry.group) s, ∀ y ∈ closedBall (0 : reflectedSpace B.geometry.group) s, ‖h x - h y‖ ≤ 2 / ‖c‖ * ‖x - y‖ := fun x hx y hy => by
    have := low (h x) (h y) ((hh x hx).1.trans_le (min_le_right _ _)).le ((hh y hy).1.trans_le (min_le_right _ _)).le
    rw [(hh x hx).2, (hh y hy).2] at this
    rw [div_mul_eq_mul_div, le_div_iff₀ hc0]
    linarith
  refine ⟨s, hs, h, Real.toNNReal (2 / ‖c‖), ?_, LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_, fun y hy => ⟨(hh y hy).1.trans_le (min_le_left _ _), (hh y hy).2⟩⟩
  · have z0 := hh 0 (mem_closedBall_self hs.le)
    have := low (h 0) 0 (z0.1.trans_le (min_le_right _ _)).le (by rw [norm_zero]; exact ε0.le)
    rw [z0.2, hI.zero, sub_self, norm_zero, sub_zero] at this
    exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right this (half_pos hc0))
  · rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, dist_eq_norm]
    exact bound x hx y hy

end Bolza.PaperSkeleton.ThetaChart.SchwarzianCoordinate

#print axioms Bolza.PaperSkeleton.ThetaChart.SchwarzianCoordinate.dist_le
#print axioms Bolza.PaperSkeleton.ThetaChart.SchwarzianCoordinate.ball_continuousOn
#print axioms Bolza.PaperSkeleton.ThetaChart.SchwarzianCoordinate.exists_path
#print axioms Bolza.PaperSkeleton.ThetaChart.SchwarzianCoordinate.exists_lower_bound
#print axioms Bolza.PaperSkeleton.ThetaChart.SchwarzianCoordinate.exists_section
