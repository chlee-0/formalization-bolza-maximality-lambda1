/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.EnergySymmetry
import Bolza.NativeBeltramiBounds

noncomputable section

namespace Bolza.KYBall.IntegralRegularity

open GluedCurve MeasureTheory WPNativeBolzaEvaluation
open scoped ENNReal

variable {G : Geometry} {A : ThinPartAmbientL2.Cover G.group G.disjoint}
local notation "μ" => BolzaSpectralInput.nativeVolume G

theorem gradient_memLp (A : ThinPartAmbientL2.Cover G.group G.disjoint)
    (f : Space → ℝ) (hf : Reference.Smooth f) :
    MemLp (Reference.gradient G f) 2 μ := by
  obtain ⟨_, hg, _, _⟩ := T3NativeH1Coefficient.quotient_admission G A
  exact MemLp.ae_eq (T3NativeH1Coefficient.smooth_raw_ae G A f hf)
    (hg (Reference.lift G A f hf))

theorem mu_measurable (G : Geometry) (k : Fin 3) : Measurable (Inputs.mu G k) := by
  rw [Inputs.mu_eq_nativeMu]
  exact T3NativeAnalyticInputsBoundEq.measurable G _ _

theorem mu_bound (P : Inputs.Frame G A) (inp : Inputs.Bounds P) (k : Fin 3) :
    ∀ᵐ p ∂μ, ‖Inputs.mu G k p‖ ≤ 1 := by
  filter_upwards [inp.beltrami] with p hp
  have h : ‖Inputs.mu G k p‖ ^ 2 ≤ Inputs.S G p :=
    Finset.single_le_sum (f := fun j => ‖Inputs.mu G j p‖ ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ k)
  have hs : ‖Inputs.mu G k p‖ ^ 2 ≤ (1 : ℝ) ^ 2 :=
    (h.trans hp).trans (by norm_num)
  simpa only [abs_of_nonneg (norm_nonneg _)] using abs_le_of_sq_le_sq hs zero_le_one

theorem axis_top (P : Inputs.Frame G A) (inp : Inputs.Bounds P) (k : Fin 3) :
    MemLp (Inputs.mu G k) ∞ μ :=
  memLp_top_of_bound (mu_measurable G k).aestronglyMeasurable 1 (mu_bound P inp k)

end Bolza.KYBall.IntegralRegularity
