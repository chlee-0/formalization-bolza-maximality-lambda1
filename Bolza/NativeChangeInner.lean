/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.FormPullback

/-! Pointwise real inner products under a `Change`.

`Change.beltrami` multiplies by the unit factor `conj (phase)²` after an optional complex
conjugation, and `Change.covector` multiplies by the unit `phase`. Both keep the pointwise real
inner product on `ℂ`. So, a.e.,

* `beltrami_inner`: `⟪g.beltrami μ x, g.beltrami ν x⟫_ℝ = ⟪μ (g.map x), ν (g.map x)⟫_ℝ`;
* `covector_inner`: `⟪g.covector a x, g.covector b x⟫_ℝ = ⟪a (g.map x), b (g.map x)⟫_ℝ`.

With an `Action` coefficient law `g.beltrami (μ q) = μ (f q)`, `beltrami_inner` gives the
polarized law `⟪μ (f q), μ (f r)⟫ = ⟪μ q, μ r⟫ ∘ map` for `sqForm (muLin G)` (terms 1 and 3)
and for `weightPair`/`defectForm` (terms 4 and 6). `covector_inner` gives the polarized law for
the gradient factor. The proofs do not depend on the factor order in `Complex.inner`. -/

@[expose] public section
noncomputable section

namespace Bolza.NativeChangeInner

open Complex MeasureTheory FormPullback
open scoped ComplexConjugate

/-- Multiplication by a unit complex number keeps the real inner product. -/
theorem inner_mul_unit (a b c : ℂ) (hc : conj c * c = 1) :
    inner ℝ (a * c) (b * c) = inner ℝ a b := by
  simp only [Complex.inner, map_mul]
  congr 1
  linear_combination (b * conj a) * hc

/-- Complex conjugation keeps the real inner product. -/
theorem inner_twist (s : Bool) (z w : ℂ) :
    inner ℝ (twist s z) (twist s w) = inner ℝ z w := by
  cases s
  · rfl
  · show inner ℝ (conj z) (conj w) = inner ℝ z w
    simp only [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.conj_conj]
    ring

variable {X : Type*} [MeasurableSpace X] {vol : Measure X}

/-- The Beltrami transport keeps the pointwise real inner product. -/
theorem beltrami_inner (g : Change vol) (mu nu : X → ℂ) :
    ∀ᵐ x ∂vol, inner ℝ (g.beltrami mu x) (g.beltrami nu x) =
      inner ℝ (mu (g.map x)) (nu (g.map x)) := by
  filter_upwards [g.unit] with x hx
  have hc : conj (conj (g.phase x) ^ 2) * conj (g.phase x) ^ 2 = 1 := by
    rw [map_pow, Complex.conj_conj, mul_comm]
    exact phase_cancel _ hx
  show inner ℝ (twist g.anti (mu (g.map x)) * conj (g.phase x) ^ 2)
      (twist g.anti (nu (g.map x)) * conj (g.phase x) ^ 2) = _
  rw [inner_mul_unit _ _ _ hc, inner_twist]

/-- The covector transport keeps the pointwise real inner product. -/
theorem covector_inner (g : Change vol) (a b : X → ℂ) :
    ∀ᵐ x ∂vol, inner ℝ (g.covector a x) (g.covector b x) =
      inner ℝ (a (g.map x)) (b (g.map x)) := by
  filter_upwards [g.unit] with x hx
  have hc : conj (g.phase x) * g.phase x = 1 := by
    rw [← normSq_eq_conj_mul_self, hx]
    rfl
  show inner ℝ (twist g.anti (a (g.map x)) * g.phase x)
      (twist g.anti (b (g.map x)) * g.phase x) = _
  rw [inner_mul_unit _ _ _ hc, inner_twist]

/-- The polarized coefficient law from a coefficient transport law. -/
theorem coefficient_inner (g : Change vol) {K : Type*} (mu : K → X → ℂ) (f : K → K)
    (hmu : ∀ q, g.beltrami (mu q) = mu (f q)) (q r : K) :
    ∀ᵐ x ∂vol, inner ℝ (mu (f q) x) (mu (f r) x) =
      inner ℝ (mu q (g.map x)) (mu r (g.map x)) := by
  rw [← hmu q, ← hmu r]
  exact beltrami_inner g (mu q) (mu r)

end Bolza.NativeChangeInner

#print axioms Bolza.NativeChangeInner.inner_mul_unit
#print axioms Bolza.NativeChangeInner.inner_twist
#print axioms Bolza.NativeChangeInner.beltrami_inner
#print axioms Bolza.NativeChangeInner.covector_inner
#print axioms Bolza.NativeChangeInner.coefficient_inner
