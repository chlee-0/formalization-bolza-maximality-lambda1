/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.BranchTrial
import Bolza.KYBall.WeakRadialCutoff
import Bolza.KYBall.RadialCoordinates
import Bolza.SpectralTrace.EigenfunctionMultiplierDisk
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The annular test as a smooth function of squared Cayley radius. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.CayleyRadialTest

open Filter Metric Set
open scoped ContDiff Topology UpperHalfPlane
open RadialCoordinates (diskRadius radius_pos radius_mono abs_radius_lt_one)
open WeakRadialCutoff (cutoff cutoff_of_le cutoff_of_add_le cutoff_contDiff)
open ThinPartCayleySchwarz (fromDisk)

/-- The cutoff expressed in the squared Euclidean radius. -/
def squareProfile (r ε x : ℝ) : ℝ :=
  cutoff r ε (2 * Real.artanh (Real.sqrt x))

theorem squareProfile_radius {r ε s : ℝ} (hs : 0 ≤ s) :
    squareProfile r ε (diskRadius s ^ 2) = cutoff r ε s := by
  have ht : 0 ≤ diskRadius s := by
    simpa only [RadialCoordinates.radius_zero] using radius_mono hs
  rw [squareProfile, Real.sqrt_sq ht, diskRadius, Real.artanh_tanh]
  congr 1
  ring

theorem squareProfile_germ {r ε s : ℝ} (hs : 0 < s) :
    (fun t => squareProfile r ε (diskRadius t ^ 2)) =ᶠ[𝓝 s] cutoff r ε := by
  filter_upwards [isOpen_Ioi.mem_nhds (show s ∈ Ioi 0 from hs)] with t ht
  exact squareProfile_radius ht.le

theorem squareProfile_fromDisk (z : ℍ) {r ε : ℝ} {u : ℂ} (hu : ‖u‖ < 1) :
    squareProfile r ε (Complex.normSq u) = cutoff r ε (dist (fromDisk z u) z) := by
  rw [squareProfile, Complex.normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg u), dist_comm,
    SpectralTrace.EigenfunctionMultiplierDisk.fromDisk_dist z hu]

private theorem artanh_contDiffAt {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) {n : ENat} :
    ContDiffAt ℝ (n : ℕ∞ω) Real.artanh x := by
  have h₁ : ContDiffAt ℝ (n : ℕ∞ω) (fun u : ℝ => (1 + u) / (1 - u)) x :=
    (contDiffAt_const.add contDiffAt_id).div (contDiffAt_const.sub contDiffAt_id)
      (sub_pos.mpr hx.2).ne'
  have h₂ : (1 + x) / (1 - x) ≠ 0 :=
    (div_pos (by linarith [hx.1]) (sub_pos.mpr hx.2)).ne'
  have hlog : ContDiffAt ℝ (n : ℕ∞ω)
      (fun u : ℝ => (1 / 2) * Real.log ((1 + u) / (1 - u))) x :=
    contDiffAt_const.mul (h₁.log h₂)
  apply hlog.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hx] with u hu
  exact Real.artanh_eq_half_log (Ioo_subset_Icc_self hu)

theorem squareProfile_contDiffAt {r ε x : ℝ} (hr : 0 < r) (hε : 0 < ε)
    (hx : x < 1) {n : ENat} : ContDiffAt ℝ (n : ℕ∞ω) (squareProfile r ε) x := by
  by_cases hpos : 0 < x
  · have hrange : Real.sqrt x ∈ Ioo (-1 : ℝ) 1 :=
      ⟨by linarith [Real.sqrt_nonneg x], by simpa using Real.sqrt_lt_sqrt hpos.le hx⟩
    have hsqrt : ContDiffAt ℝ (n : ℕ∞ω) Real.sqrt x := contDiffAt_id.sqrt hpos.ne'
    have hdist : ContDiffAt ℝ (n : ℕ∞ω) (fun u : ℝ => 2 * Real.artanh (Real.sqrt u)) x :=
      contDiffAt_const.mul ((artanh_contDiffAt hrange (n := n)).comp x hsqrt)
    exact (cutoff_contDiff r ε).contDiffAt.comp x hdist
  · have ht := radius_pos hr
    have t₁ := (le_abs_self (diskRadius r)).trans_lt (abs_radius_lt_one r)
    have he : squareProfile r ε =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
      filter_upwards [isOpen_Iio.mem_nhds (show x ∈ Iio (diskRadius r ^ 2) from
        (le_of_not_gt hpos).trans_lt (pow_pos ht 2))] with y hy
      have hys : Real.sqrt y ≤ diskRadius r := by
        rw [← Real.sqrt_sq ht.le]
        exact Real.sqrt_le_sqrt hy.le
      have hdom : Real.sqrt y ∈ Ioo (-1 : ℝ) 1 :=
        ⟨by linarith [Real.sqrt_nonneg y], hys.trans_lt t₁⟩
      apply cutoff_of_le hε
      have hart := (Real.artanh_lt_artanh_iff hdom ⟨by linarith, t₁⟩)
      have hle : Real.artanh (Real.sqrt y) ≤ Real.artanh (diskRadius r) :=
        (lt_or_eq_of_le hys).elim (fun h => (hart.mpr h).le) (fun h => by rw [h])
      rw [diskRadius, Real.artanh_tanh] at hle
      linarith
    exact (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq he

/-- Smoothness on the unit disk includes the center because the
cutoff is constant on a neighborhood of it. -/
theorem diskProfile_contDiffOn {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    ContDiffOn ℝ ∞ (squareProfile r ε ∘ Complex.normSq) (ball 0 1) := by
  intro u hu
  have hn : Complex.normSq u < 1 := by
    rw [Complex.normSq_eq_norm_sq]
    simpa only [one_pow] using
      (sq_lt_sq₀ (norm_nonneg u) zero_le_one).mpr (mem_ball_zero_iff.mp hu)
  exact ((squareProfile_contDiffAt hr hε hn (n := ⊤)).comp u
    ((BranchTrial.smooth_normSq.of_le (by simp : (∞ : ℕ∞ω) ≤ ω)).contDiffAt)).contDiffWithinAt

theorem diskProfile_eq_zero (z : ℍ) {r ε : ℝ} (hε : 0 < ε) {u : ℂ}
    (hu : ‖u‖ < 1) (hout : u ∉ closedBall (0 : ℂ) (diskRadius (r + ε))) :
    squareProfile r ε (Complex.normSq u) = 0 := by
  rw [squareProfile_fromDisk z hu]
  apply cutoff_of_add_le hε
  by_contra hne
  have hball : fromDisk z u ∈ ball z (r + ε) := mem_ball.mpr (lt_of_not_ge hne)
  have hnorm := (WPDiskEmbedding.fromDisk_ball_iff z u hu (r + ε)).mp hball
  exact hout (mem_closedBall.mpr (by simpa only [dist_zero_right, diskRadius] using hnorm.le))

end Bolza.KYBall.CayleyRadialTest

#print axioms Bolza.KYBall.CayleyRadialTest.squareProfile_germ
#print axioms Bolza.KYBall.CayleyRadialTest.squareProfile_fromDisk
#print axioms Bolza.KYBall.CayleyRadialTest.squareProfile_contDiffAt
#print axioms Bolza.KYBall.CayleyRadialTest.diskProfile_contDiffOn
#print axioms Bolza.KYBall.CayleyRadialTest.diskProfile_eq_zero
