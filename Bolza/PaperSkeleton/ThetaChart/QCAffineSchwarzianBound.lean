/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.ThetaChart.QCAffineTransport
import Bolza.PaperSkeleton.ThetaChart.HolomorphicDerivative
import Bolza.PaperSkeleton.ThetaChart.QCLocalWeyl
import Bolza.PaperSkeleton.ThetaChart.QCSchwarzianDiskBound
import Bolza.PaperSkeleton.ThetaChart.QCSchwarzianFormula
import RiemannDynamics.QC.MRMT.Uniqueness

/-! Assemble the weighted Schwarzian estimate from a normalized solution
disk and the half-plane Nehari bound. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.ThetaChart.QCAffineSchwarzianBound

open Filter MeasureTheory Metric Set RiemannDynamics
open KYBall.KYRatioSchwarzian (schwarzian)
open QCSchwarzianFormula (iterated schwarzian_eq_iterated)
open scoped Topology

/-- The part of the provider affine family on the unit disk needed for the
Schwarz lemma. The point `k` of the disk has coefficient `μ`. -/
def AffineSolutionDisk (μ : ℂ → ℂ) (k : ℝ) : Prop :=
  ∃ W : ℂ → ℂ → ℂ,
    (∀ s : ℂ, ‖s‖ < 1 → ∃ b : BeltramiCoeff,
      (∀ z, b.μ z = s * (μ z / (k : ℂ))) ∧ IsQCAnalytic (W s) b ∧
        W s 0 = 0 ∧ W s 1 = 1) ∧
    ∀ z : ℂ, z.im < 0 →
      AnalyticOnNhd ℂ (fun s => iterated (W s) z) (ball 0 1)

/-- The half-plane Nehari theorem in the iterated-derivative convention. -/
def LowerNehari : Prop :=
  ∀ F : ℂ → ℂ, DifferentiableOn ℂ F {z : ℂ | z.im < 0} →
    InjOn F {z : ℂ | z.im < 0} → ∀ z : ℂ, z.im < 0 →
      (2 * z.im) ^ 2 * ‖iterated F z‖ ≤ 6

/-- The bound holds for the given normalized solution, by uniqueness at the
origin and at the comparison point of the affine disk. -/
theorem normalized_schwarzian_le {b : BeltramiCoeff} {F : ℂ → ℂ}
    (hF : IsQCAnalytic F b) (hF₀ : F 0 = 0) (hF₁ : F 1 = 1)
    (hSupport : ∀ z : ℂ, z.im ≤ 0 → b.μ z = 0) {k : ℝ} (hk : 0 < k) (hk₁ : k < 1)
    (hDisk : AffineSolutionDisk b.μ k) (nehari : LowerNehari) (z : ℂ) (hz : z.im < 0) :
    z.im ^ 2 * ‖schwarzian F z‖ ≤ (3 / 2 : ℝ) * k := by
  obtain ⟨W, hSolve, hSchwarzian⟩ := hDisk
  have hOpen : IsOpen {w : ℂ | w.im < 0} := isOpen_lt Complex.continuous_im continuous_const
  have hLower (s : ℂ) (hs : ‖s‖ < 1) :
      DifferentiableOn ℂ (W s) {w : ℂ | w.im < 0} ∧ Function.Injective (W s) := by
    obtain ⟨b', hb', hQC, _, _⟩ := hSolve s hs
    refine ⟨QCLocalWeyl.differentiableOn_of_coefficient_zero hQC hOpen ?_,
      (hQC.1.1.homeomorph (W s)).injective⟩
    exact Eventually.of_forall fun w hw => by simp [hb' w, hSupport w hw.le]
  have hEq (s : ℂ) (hs : ‖s‖ < 1) : schwarzian (W s) z = iterated (W s) z := by
    obtain ⟨hDiff, hInj⟩ := hLower s hs
    exact schwarzian_eq_iterated (hDiff.analyticAt (hOpen.mem_nhds hz))
      (HolomorphicDerivative.deriv_ne_zero_of_injOn hOpen hDiff hInj.injOn hz)
  have hW₀ : W 0 = id := by
    obtain ⟨b₀, hb₀, hQC, h₀, h₁⟩ := hSolve 0 (by simp)
    have hQC₀ : IsQCAnalytic (W 0) QCAffineTransport.BeltramiCoeff.zero :=
      QCAffineTransport.IsQCAnalytic.congr_coeff hQC
        (Eventually.of_forall fun w => by simp [hb₀ w, QCAffineTransport.BeltramiCoeff.zero])
    exact (mrmt_unique_normalized QCAffineTransport.BeltramiCoeff.zero).unique
      ⟨hQC₀, h₀, h₁⟩ ⟨QCAffineTransport.isQCAnalytic_id, rfl, rfl⟩
  have hK : ‖(k : ℂ)‖ < 1 := by simpa [Complex.norm_real, abs_of_pos hk] using hk₁
  obtain ⟨bK, hbK, hQC, h₀, h₁⟩ := hSolve (k : ℂ) hK
  have hQCK : IsQCAnalytic (W (k : ℂ)) b := by
    apply QCAffineTransport.IsQCAnalytic.congr_coeff hQC
    exact Eventually.of_forall fun w => by
      rw [hbK]
      field_simp [Complex.ofReal_ne_zero.mpr hk.ne']
  have hWK := (mrmt_unique_normalized b).unique ⟨hQCK, h₀, h₁⟩ ⟨hF, hF₀, hF₁⟩
  have hAnalytic : AnalyticOnNhd ℂ (fun s => schwarzian (W s) z) (ball 0 1) := by
    intro s hs
    exact (hSchwarzian z hz s hs).congr (by
      filter_upwards [isOpen_ball.mem_nhds hs] with w hw
      exact (hEq w (mem_ball_zero_iff.mp hw)).symm)
  have hZero : schwarzian (W 0) z = 0 := by
    rw [hEq 0 (by simp), hW₀]
    simp [iterated, iteratedDeriv_succ, deriv_id']
  have hBound (s : ℂ) (hs : ‖s‖ < 1) : (2 * z.im) ^ 2 * ‖schwarzian (W s) z‖ ≤ 6 := by
    obtain ⟨hDiff, hInj⟩ := hLower s hs
    simpa only [hEq s hs] using nehari (W s) hDiff hInj.injOn z hz
  simpa [hWK, Complex.norm_real, abs_of_pos hk] using
    QCSchwarzianDiskBound.weighted_schwarzian_le W z hz hAnalytic hZero hBound (k : ℂ) hK

end Bolza.PaperSkeleton.ThetaChart.QCAffineSchwarzianBound

#print axioms Bolza.PaperSkeleton.ThetaChart.QCAffineSchwarzianBound.normalized_schwarzian_le
