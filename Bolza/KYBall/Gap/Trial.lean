/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.HLineTrial

/-! Detect a first-space component using only the gap on the trial's sector. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.Gap.Trial

open MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace
open BolzaSpectralInput (eigenspace nativeVolume)

variable (G : WPNativeBolzaEvaluation.Geometry)
  (A : ThinPartAmbientL2.Cover G.group G.disjoint)

/-- Complementary energy bound on the native rotation sector. The orthogonality
condition is to the entire actual first eigenspace, with no assertion about its type. -/
def RotationGap (b : ℝ) : Prop :=
  ∀ u : Reference.H1 G A, u ∈ NativeRotationSector.rhoSector G A →
    (∫ p, Reference.value G A u p ∂nativeVolume G) = 0 →
    Reference.value G A u ∈ (eigenspace G A)ᗮ →
    b * ‖Reference.value G A u‖ ^ 2 ≤ Reference.energy G A u u

/-- The bound on total energy over total mass forces a component below any
cutoff strictly above the numerical Rayleigh upper endpoint. -/
theorem exists_low_trial {b : ℝ} (hb : (38388872818 / 10000000000 : ℝ) < b)
    (hTrial : HLineTrial.TrialRayleighBound G A) :
    ∃ i : Fin 3, Reference.energy G A (HLineTrial.trial G A i) (HLineTrial.trial G A i) <
      b * ‖Reference.value G A (HLineTrial.trial G A i)‖ ^ 2 := by
  by_contra hn
  have hsum :
      (∑ i : Fin 3, b * ‖Reference.value G A (HLineTrial.trial G A i)‖ ^ 2) ≤
        ∑ i, Reference.energy G A (HLineTrial.trial G A i) (HLineTrial.trial G A i) :=
    Finset.sum_le_sum (fun i _ => le_of_not_gt (not_exists.mp hn i))
  rw [← Finset.mul_sum] at hsum
  unfold HLineTrial.TrialRayleighBound at hTrial
  have hstrict := hTrial.trans_lt
    (mul_lt_mul_of_pos_right hb (HLineTrial.trial_mass_pos G A))
  have hmass (i : Fin 3) : Reference.mass G A (HLineTrial.trial G A i) (HLineTrial.trial G A i) =
      ‖Reference.value G A (HLineTrial.trial G A i)‖ ^ 2 := by
    change inner ℝ (Reference.value G A (HLineTrial.trial G A i))
      (Reference.value G A (HLineTrial.trial G A i)) = _
    exact real_inner_self_eq_norm_sq _
  simp only [hmass] at hstrict
  exact (not_le_of_gt hstrict) hsum

/-- Only the chosen trial component needs to belong to the rotation sector. -/
theorem exists_trial_not_orthogonal {b : ℝ} (hb : (38388872818 / 10000000000 : ℝ) < b)
    (hgap : RotationGap G A b) (hTrial : HLineTrial.TrialRayleighBound G A) :
    ∃ i : Fin 3, Reference.value G A (HLineTrial.trial G A i) ∉ (eigenspace G A)ᗮ := by
  obtain ⟨i, hi⟩ := exists_low_trial G A hb hTrial
  refine ⟨i, fun ho => (not_le_of_gt hi) ?_⟩
  exact hgap _ (HLineTrial.trial_mem_sector G A i) (HLineTrial.trial_mean_zero G A i) ho

end Bolza.KYBall.Gap.Trial
