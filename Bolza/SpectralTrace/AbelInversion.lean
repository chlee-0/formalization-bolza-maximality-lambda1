/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.AbelInversionBeta
import Bolza.SpectralTrace.AbelInversionHorocycle
import Bolza.SpectralTrace.AbelInversionPrimitive
import Bolza.SpectralTrace.AbelInversionTest
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Support
import TauCeti.Analysis.Calculus.IteratedDeriv.Within

/-!
# Hejhal's Abel inversion for the compact trace test

Hejhal I (1976), §3, pp. 8–12, uses `k(z,w) = Φ(|z-w|²/(Im z Im w))`.
Proposition 4.1(i), (ii), (d), pp. 15–17, has `Q = A Φ`,
`g(s) = Q(exp s + exp (-s) - 2)` and `Φ = -A(Q')/π`.
In §§5–6, pp. 22–28, Proposition 6.3 uses `g(log N)` with the denominator
`sqrt N - 1/sqrt N`. On p. 27 the identity term uses
`Φ(0) = -(1/π) ∫₀^∞ g'(s)/(2 sinh(s/2)) ds`, which with area `π/12` and
representation dimension three gives the manuscript's coefficient `-1/8`.
Proposition 6.4 has `Φ(0) = (1/(4π)) ∫ r h(r) tanh(π r) dr` over the real line.
Hejhal uses `exp(i r s)` for the forward Fourier transform. Evenness gives
the same integral with `exp(-i r s)` in the manuscript.

The compact test uses the fourth convolution power at `d = 3/10`, with
cutoff `4*d = 6/5`. The heat test is a separate spectral estimate.
-/

noncomputable section

open MeasureTheory Set
open Bolza.SpectralTrace.AbelInversionBasic (abel abel_const_mul phi)
open Bolza.SpectralTrace.AbelInversionBeta (abel_twice)
open Bolza.SpectralTrace.AbelInversionHorocycle (integral_sq_eq_abel)
open Bolza.SpectralTrace.AbelInversionPrimitive (integral_derivWithin_eq_neg phi_eq_zero_of_le)
open Bolza.SpectralTrace.AbelInversionTest
  (pointPairArg pointPairArg_nonneg testQ testQ_contDiffOn testQ_eq_zero_of_lt testQ_pointPairArg)

namespace Bolza.SpectralTrace.AbelInversion

/-- The inverse formula produces a kernel whose Abel transform is `Q` at every `u ≥ 0`. -/
theorem abel_phi {Q : ℝ → ℝ} {M u : ℝ} (hQ : ContDiffOn ℝ 1 Q (Ici 0))
    (hQM : ∀ w, M < w → Q w = 0) (hu : 0 ≤ u) : abel (phi Q) u = Q u := by
  have hQ' := hQ.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl
  have hsupport : ∀ w, M < w → derivWithin Q (Ici 0) w = 0 :=
    fun _ hw => TauCeti.derivWithin_eq_zero_of_lt hQM (Ici 0) hw
  have hphi : phi Q = fun w => (-Real.pi⁻¹) * abel (derivWithin Q (Ici 0)) w := by
    funext w
    unfold phi
    rw [div_eq_mul_inv]
    ring
  rw [hphi, abel_const_mul, abel_twice hQ' hsupport hu, integral_derivWithin_eq_neg hQ hQM hu]
  field_simp [Real.pi_ne_zero] <;> ring

/-- Supply the evenness, `C²` regularity and support of the actual convolution
test to obtain its inverse kernel. The support hypothesis is the conclusion
of `CompactTest.rotationCutoff_tsupport` on the upstream test. -/
theorem compactTest_inverse_of_upstream {g : ℝ → ℝ} (hg : g.Even) (hC : ContDiff ℝ 2 g)
    (hS : tsupport g = Icc (-(6 / 5)) (6 / 5)) :
    (∀ s, (∫ x : ℝ, phi (testQ g) (x ^ 2 + pointPairArg s)) = g s) ∧
    (∀ u, 2 * (Real.cosh (6 / 5) - 1) ≤ u → phi (testQ g) u = 0) ∧
    (∀ s, 6 / 5 ≤ |s| → phi (testQ g) (pointPairArg s) = 0) := by
  have hgzero : ∀ s, (6 / 5 : ℝ) < |s| → g s = 0 := by
    intro s hs
    by_contra hne
    have hmem : s ∈ tsupport g := subset_tsupport g hne
    rw [hS] at hmem
    exact (not_le_of_gt hs) (abs_le.mpr hmem)
  have hQ := testQ_contDiffOn hg hC
  have hQM : ∀ w, pointPairArg (6 / 5) < w → testQ g w = 0 :=
    fun _ hw => testQ_eq_zero_of_lt hgzero hw
  refine ⟨fun s => ?_, fun _ hu => phi_eq_zero_of_le hQM hu, fun s hs => ?_⟩
  · rw [integral_sq_eq_abel, abel_phi hQ hQM (pointPairArg_nonneg s), testQ_pointPairArg hg]
  · apply phi_eq_zero_of_le hQM
    have hcosh : Real.cosh (6 / 5) ≤ Real.cosh s :=
      Real.cosh_le_cosh.mpr (by rwa [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6 / 5)])
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right hcosh 1) zero_le_two

end Bolza.SpectralTrace.AbelInversion
