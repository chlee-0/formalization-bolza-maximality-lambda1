/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.ThetaChart.QCAffineSchwarzianBound
import Bolza.PaperSkeleton.ThetaChart.Variational.AffineFamily
import Bolza.PaperSkeleton.ThetaChart.Variational.Nehari

/-! The two premises of `normalized_schwarzian_le` from the cut of the provider modules. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.ThetaChart.QCAffinePremises

open Metric RiemannDynamics
open QCAffineSchwarzianBound (AffineSolutionDisk LowerNehari)

/-- The half-plane Nehari bound. The two Schwarzian formulas have the same text. -/
theorem lowerNehari : LowerNehari := fun _ hF hInj _ hz =>
  Variational.schwarzian_le_of_injOn_lower hF hInj hz

/-- The affine family with base point zero and direction `μ / k`, on the unit disk. -/
theorem affineSolutionDisk (b : BeltramiCoeff) {k : ℝ} (hk : 0 < k)
    (hBound : ∀ z, ‖b.μ z‖ ≤ k) (hSupport : ∀ z : ℂ, z.im ≤ 0 → b.μ z = 0) :
    AffineSolutionDisk b.μ k := by
  obtain ⟨_, _, h⟩ := Variational.AffineFamily.exists_affine_solution_family
  obtain ⟨W, hSolve, _, hSchwarzian, _⟩ := h (fun _ => 0) (fun z => b.μ z / (k : ℂ)) 0 1
    measurable_const (b.measurable.div_const _) (by simp)
    (fun z => by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hk.le]
      exact (div_le_one hk).2 (hBound z))
    (fun _ _ => rfl) (fun z hz => by simp [hSupport z hz]) one_pos one_pos
  refine ⟨W, fun s hs => ?_, fun z hz s hs => ?_⟩
  · obtain ⟨c, hc, hRest⟩ := hSolve s (by simpa using hs)
    exact ⟨c, fun z => by simp [hc z], hRest⟩
  · exact hSchwarzian z hz s (by simpa using hs)

/-- The lower-plane Schwarzian bound for a normalized solution of a
pointwise bounded coefficient supported in the upper half-plane. -/
theorem normalized_schwarzian_le {b : BeltramiCoeff} {F : ℂ → ℂ}
    (hF : IsQCAnalytic F b) (hF₀ : F 0 = 0) (hF₁ : F 1 = 1)
    {k : ℝ} (hk : 0 < k) (hk₁ : k < 1)
    (hBound : ∀ z, ‖b.μ z‖ ≤ k) (hSupport : ∀ z : ℂ, z.im ≤ 0 → b.μ z = 0)
    (z : ℂ) (hz : z.im < 0) :
    z.im ^ 2 * ‖KYBall.KYRatioSchwarzian.schwarzian F z‖ ≤ (3 / 2 : ℝ) * k :=
  QCAffineSchwarzianBound.normalized_schwarzian_le hF hF₀ hF₁ hSupport hk hk₁
    (affineSolutionDisk b hk hBound hSupport) lowerNehari z hz

end Bolza.PaperSkeleton.ThetaChart.QCAffinePremises
