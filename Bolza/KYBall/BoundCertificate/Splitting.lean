/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.BoundCertificate.NativeVariation
import Bolza.KYBall.BoundCertificate.Beltrami

/-! The signed splitting row of the KY inputs. The trial can use the
weak H1 extension across octagon seams. Its enclosure and
approximation to the ordered eigenframe are explicit premises. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.BoundCertificate.Splitting

open GluedCurve MeasureTheory WPNativeBolzaEvaluation
open NativeVariation Beltrami

variable {G : Geometry} {A : ThinPartAmbientL2.Cover G.group G.disjoint}

/-- The trial of the single entry `Q₁^{I μ₂}(φ₀,φ₁)`, without any change of sign
or replacement by its absolute value. -/
def trialAlpha (h : Fin 3 → Reference.H1 G A) : ℝ :=
  q1 (G := G) (A := A) (splittingDirection G) (h 0) (h 1)

private theorem alpha_error (P : Inputs.Frame G A) (h : Fin 3 → Reference.H1 G A)
    (hS : ∀ᵐ p ∂BolzaSpectralInput.nativeVolume G, Inputs.S G p ≤ 2 * (0.378 : ℝ) ^ 2)
    (E0 E1 : ℝ)
    (herr0 : Reference.energy G A (column P 0 - h 0) (column P 0 - h 0) ≤ E0)
    (herr1 : Reference.energy G A (column P 1 - h 1) (column P 1 - h 1) ≤ E1) :
    |Inputs.alpha P - trialAlpha (G := G) (A := A) h| ≤ (2 * (0.378 : ℝ)) *
      (Real.sqrt E0 * Real.sqrt (Reference.energy G A (h 1) (h 1)) +
        Real.sqrt (Reference.energy G A (h 0) (h 0)) * Real.sqrt E1 +
        Real.sqrt E0 * Real.sqrt E1) := by
  have he := q1_error (G := G) (A := A) (splittingDirection G) 0.378 (by norm_num)
    (splitting_measurable G).aestronglyMeasurable (splitting_cap G hS)
    (h 0) (h 1) (column P 0) (column P 1) E0 E1 herr0 herr1
  have ha : q1 (G := G) (A := A) (splittingDirection G) (column P 0) (column P 1) =
      Inputs.alpha P :=
    q1_lift (G := G) (A := A) (splittingDirection G) (P.phi 0) (P.phi 1)
      (P.smooth 0) (P.smooth 1)
  rw [ha] at he
  exact he

private theorem alpha_budget (a b : ℝ) (ha : a ≤ 4) (hb : b ≤ 4) :
    (2 * (0.378 : ℝ)) *
      ((7 / 100000000) * Real.sqrt b + Real.sqrt a * (7 / 100000000) +
        (7 / 100000000) * (7 / 100000000)) ≤ 3 / 10000000 := by
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  have ha' := (Real.sqrt_le_sqrt ha).trans_eq h4
  have hb' := (Real.sqrt_le_sqrt hb).trans_eq h4
  have hε : 0 ≤ (7 / 100000000 : ℝ) := by norm_num
  have hx := mul_le_mul_of_nonneg_left hb' hε
  have hy := mul_le_mul_of_nonneg_right ha' hε
  linarith only [hx, hy]

/-- The signed splitting conclusion follows from the interval needed by
the forward quadrature and the same Dirichlet error budget. -/
theorem splitting_of_trial_interval (P : Inputs.Frame G A) (h : Fin 3 → Reference.H1 G A)
    (hS : ∀ᵐ p ∂BolzaSpectralInput.nativeVolume G, Inputs.S G p ≤ 2 * (0.378 : ℝ) ^ 2)
    (h0 : Reference.energy G A (h 0) (h 0) ≤ 4)
    (h1 : Reference.energy G A (h 1) (h 1) ≤ 4)
    (herr0 : Reference.energy G A (column P 0 - h 0) (column P 0 - h 0) ≤
      (7 / 100000000 : ℝ) ^ 2)
    (herr1 : Reference.energy G A (column P 1 - h 1) (column P 1 - h 1) ≤
      (7 / 100000000 : ℝ) ^ 2)
    (htrial : -2.0009 < trialAlpha (G := G) (A := A) h ∧
      trialAlpha (G := G) (A := A) h < -2.0001) :
    -2.001 < Inputs.alpha P ∧ Inputs.alpha P < -2 := by
  have he := alpha_error P h hS _ _ herr0 herr1
  rw [Real.sqrt_sq (by norm_num : 0 ≤ (7 / 100000000 : ℝ))] at he
  have he' := abs_le.mp (he.trans (alpha_budget _ _ h0 h1))
  constructor <;> linarith only [he'.1, he'.2, htrial.1, htrial.2]

/-- The original narrow enclosure is sufficient for the same splitting conclusion. -/
theorem splitting_of_trial (P : Inputs.Frame G A) (h : Fin 3 → Reference.H1 G A)
    (hS : ∀ᵐ p ∂BolzaSpectralInput.nativeVolume G, Inputs.S G p ≤ 2 * (0.378 : ℝ) ^ 2)
    (h0 : Reference.energy G A (h 0) (h 0) ≤ 4)
    (h1 : Reference.energy G A (h 1) (h 1) ≤ 4)
    (herr0 : Reference.energy G A (column P 0 - h 0) (column P 0 - h 0) ≤
      (7 / 100000000 : ℝ) ^ 2)
    (herr1 : Reference.energy G A (column P 1 - h 1) (column P 1 - h 1) ≤
      (7 / 100000000 : ℝ) ^ 2)
    (htrial : |trialAlpha (G := G) (A := A) h - (-2.000803 : ℝ)| ≤ 1 / 1000000) :
    -2.001 < Inputs.alpha P ∧ Inputs.alpha P < -2 := by
  apply splitting_of_trial_interval P h hS h0 h1 herr0 herr1
  have ht := abs_le.mp htrial
  constructor <;> linarith only [ht.1, ht.2]

end Bolza.KYBall.BoundCertificate.Splitting

#print axioms Bolza.KYBall.BoundCertificate.Splitting.splitting_of_trial_interval
#print axioms Bolza.KYBall.BoundCertificate.Splitting.splitting_of_trial
