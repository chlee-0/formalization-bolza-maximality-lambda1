/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Mathlib.Analysis.Complex.UpperHalfPlane.Topology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.ThetaChart.QCPlanarDomains

open Set
open scoped UpperHalfPlane

private theorem closure_lower :
    closure {z : ℂ | z.im < 0} = {z : ℂ | z.im ≤ 0} := by
  apply Subset.antisymm
  · refine closure_minimal ?_ (isClosed_le Complex.continuous_im continuous_const)
    intro z hz
    change z.im < 0 at hz
    change z.im ≤ 0
    exact hz.le
  · intro z hz
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    let w := z - ((ε / 2 : ℝ) : ℂ) * Complex.I
    refine ⟨w, ?_, ?_⟩
    · change w.im < 0
      simp only [w, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero]
      change z.im ≤ 0 at hz
      linarith
    · rw [dist_eq_norm, show z - w = ((ε / 2 : ℝ) : ℂ) * Complex.I by dsimp [w]; ring]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hε),
        Complex.norm_I, mul_one]
      exact half_lt_self hε

/-- Agreement of the two planar solutions on the lower half-plane
identifies their upper image domains. -/
theorem upper_image_eq_of_eqOn_lower (f g : ℂ ≃ₜ ℂ)
    (h : EqOn f g {z : ℂ | z.im < 0}) :
    f '' range (fun z : ℍ => (z : ℂ)) = g '' range (fun z : ℍ => (z : ℂ)) := by
  have hClosed : EqOn f g {z : ℂ | z.im ≤ 0} := by
    rw [← closure_lower]
    exact closure_minimal h (isClosed_eq f.continuous g.continuous)
  have hLowerImage : f '' {z : ℂ | z.im ≤ 0} = g '' {z : ℂ | z.im ≤ 0} := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, hz, (hClosed hz).symm⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, hz, hClosed hz⟩
  have hUpper : range (fun z : ℍ => (z : ℂ)) = {z : ℂ | z.im ≤ 0}ᶜ := by
    ext z
    simp only [mem_range, mem_compl_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨w, rfl⟩
      exact w.im_pos.not_ge
    · intro hz
      exact ⟨⟨z, lt_of_not_ge hz⟩, rfl⟩
  rw [hUpper, image_compl_eq f.bijective, image_compl_eq g.bijective, hLowerImage]

/-- Lower agreement after a planar change of normalization transports
the upper domains by that same change. -/
theorem image_upper_image_eq_of_eqOn_lower (f g A : ℂ ≃ₜ ℂ)
    (h : EqOn (A ∘ f) g {z : ℂ | z.im < 0}) :
    A '' (f '' range (fun z : ℍ => (z : ℂ))) = g '' range (fun z : ℍ => (z : ℂ)) := by
  rw [image_image]
  exact upper_image_eq_of_eqOn_lower (f.trans A) g h

set_option pp.fullNames true in
#print axioms upper_image_eq_of_eqOn_lower
set_option pp.fullNames true in
#print axioms image_upper_image_eq_of_eqOn_lower

end Bolza.PaperSkeleton.ThetaChart.QCPlanarDomains
