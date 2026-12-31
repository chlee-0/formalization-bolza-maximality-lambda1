/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.ResidualUniformError
import Bolza.KYBall.Inputs
import Bolza.KYBall.AreaNormalizationDensity

/-! Transfer native L² errors to the squares used in the KY corrector. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.NativeTrialSquareError

open GluedCurve MeasureTheory WPNativeBolzaEvaluation
open ResidualUniformError (diskL2_eq_norm)
open NativeDiskTransfer (nativeL2)

variable (G : Geometry)

local notation "μ" => BolzaSpectralInput.nativeVolume G

private theorem continuous_memLp (f : Space → ℝ) (hf : Continuous f) : MemLp f 2 μ := by
  letI : IsFiniteMeasure μ := AreaNormalizationDensity.reference_finite G
  exact ContinuousMap.memLp (p := 2) μ ℝ (⟨f, hf⟩ : C(Space, ℝ))

set_option maxHeartbeats 600000 in
/-- The scalar square error is controlled by the old and new column caps
times the column error on the same native measure. -/
theorem square_diff_norm (f g : Space → ℝ) (hf : Continuous f) (hg : Continuous g)
    (B : ℝ) (hB : ∀ᵐ p ∂μ, ‖f p + g p‖ ≤ B) :
    nativeL2 G (fun p => f p ^ 2 - g p ^ 2) ≤ B * nativeL2 G (fun p => f p - g p) := by
  let sqDiff : Space → ℝ := fun p => f p ^ 2 - g p ^ 2
  let diff : Space → ℝ := fun p => f p - g p
  have hs : MemLp sqDiff 2 μ := continuous_memLp G sqDiff ((hf.pow 2).sub (hg.pow 2))
  have hd : MemLp diff 2 μ := continuous_memLp G diff (hf.sub hg)
  change nativeL2 G sqDiff ≤ B * nativeL2 G diff
  rw [diskL2_eq_norm G sqDiff hs, diskL2_eq_norm G diff hd]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hs.coeFn_toLp, hd.coeFn_toLp, hB] with p hp hdp hcap
  rw [hp, hdp]
  change ‖f p ^ 2 - g p ^ 2‖ ≤ B * ‖f p - g p‖
  rw [show f p ^ 2 - g p ^ 2 = (f p + g p) * (f p - g p) by ring, norm_mul]
  exact mul_le_mul_of_nonneg_right hcap (norm_nonneg _)

private theorem nativeL2_sub (f g : Space → ℝ) (hf : Continuous f) (hg : Continuous g) :
    nativeL2 G (fun p => f p - g p) ≤ nativeL2 G f + nativeL2 G g := by
  have hF := continuous_memLp G f hf
  have hG := continuous_memLp G g hg
  have hD := continuous_memLp G _ (hf.sub hg)
  change nativeL2 G (f - g) ≤ nativeL2 G f + nativeL2 G g
  rw [diskL2_eq_norm G _ hD, diskL2_eq_norm G _ hF, diskL2_eq_norm G _ hG]
  have he : hD.toLp (f - g) = hF.toLp f - hG.toLp g := by
    apply Lp.ext
    filter_upwards [hD.coeFn_toLp, hF.coeFn_toLp, hG.coeFn_toLp, Lp.coeFn_sub (hF.toLp f)
      (hG.toLp g)] with p hd hf hg hs
    simp only [hd, hs, Pi.sub_apply, hf, hg]
  rw [he]
  exact norm_sub_le _ _

/-- The corrector in slot i uses the same two column errors as KY. -/
theorem corrector_diff_norm {A : ThinPartAmbientL2.Cover G.group G.disjoint}
    (P : Inputs.Frame G A) (t : Fin 3 → Space → ℝ)
    (ht : ∀ j, Continuous (t j)) (B : Fin 3 → ℝ)
    (hB : ∀ j, ∀ᵐ p ∂μ, ‖P.phi j p + t j p‖ ≤ B j) (i : Fin 3) :
    nativeL2 G (fun p => Inputs.Z P i p - (t (i + 1) p ^ 2 - t (i + 2) p ^ 2)) ≤
      B (i + 1) * nativeL2 G (fun p => P.phi (i + 1) p - t (i + 1) p) +
      B (i + 2) * nativeL2 G (fun p => P.phi (i + 2) p - t (i + 2) p) := by
  let d (j : Fin 3) (p : Space) := P.phi j p ^ 2 - t j p ^ 2
  have hd (j : Fin 3) : Continuous (d j) := ((P.smooth j).continuous.pow 2).sub ((ht j).pow 2)
  have he : (fun p => Inputs.Z P i p - (t (i + 1) p ^ 2 - t (i + 2) p ^ 2)) =
      fun p => d (i + 1) p - d (i + 2) p := by
    funext p
    unfold Inputs.Z d
    ring
  rw [he]
  refine (nativeL2_sub G _ _ (hd (i + 1)) (hd (i + 2))).trans ?_
  exact add_le_add
    (square_diff_norm G _ _ (P.smooth _).continuous (ht _) _ (hB _))
    (square_diff_norm G _ _ (P.smooth _).continuous (ht _) _ (hB _))

end Bolza.KYBall.NativeTrialSquareError

#print axioms Bolza.KYBall.NativeTrialSquareError.square_diff_norm
#print axioms Bolza.KYBall.NativeTrialSquareError.corrector_diff_norm
