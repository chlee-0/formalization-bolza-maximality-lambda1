/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.AreaResponseVarianceAlgebra
import Bolza.KYBall.Direction

namespace Bolza.KYBall.AreaResponseVariancePointwise

open scoped BigOperators ComplexConjugate
open AreaResponseVarianceAlgebra

def combine (v : Fin 3 → ℂ) (x : Triple) : ℂ := ∑ i, (x i : ℂ) * v i

def Gram (v : Fin 3 → ℂ) (n : Triple) : Prop :=
  ∀ i j, 2 * (v i * conj (v j)).re =
    (∑ k, ‖v k‖ ^ 2) * ((if i = j then 1 else 0) - n i * n j)

private theorem covariance (v : Fin 3 → ℂ) (n x y : Triple) (hGram : Gram v n) :
    2 * (combine v x * conj (combine v y)).re =
      (∑ i, ‖v i‖ ^ 2) * (dot x y - dot x n * dot y n) := by
  let S : ℝ := ∑ i, ‖v i‖ ^ 2
  let entry (i j : Fin 3) : ℝ := 2 * ((v i).re * (v j).re + (v i).im * (v j).im)
  have h (i j : Fin 3) : entry i j = S * ((if i = j then 1 else 0) - n i * n j) := by
    simpa [entry, S, Complex.mul_re, Complex.conj_re, Complex.conj_im] using
      hGram i j
  calc
    _ = ∑ i, ∑ j, x i * y j * entry i j := by
      simp only [combine, entry, Fin.sum_univ_three, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_add, sub_zero]
      ring
    _ = _ := by
      change _ = S * (dot x y - dot x n * dot y n)
      simp only [h, dot, Fin.sum_univ_three]
      norm_num [Fin.ext_iff] <;> ring

private theorem norm_identity (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

theorem direction_sq_of_gram (v : Fin 3 → ℂ) (n x : Triple) (hGram : Gram v n) :
    2 * ‖combine v x‖ ^ 2 =
      (∑ i, ‖v i‖ ^ 2) * (AreaResponseVarianceAlgebra.sq x - dot x n ^ 2) := by
  have hnorm : 2 * (combine v x * conj (combine v x)).re = 2 * ‖combine v x‖ ^ 2 := by
    rw [norm_identity, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  rw [← hnorm, covariance v n x x hGram] <;>
    simp only [dot, AreaResponseVarianceAlgebra.sq, pow_two]

theorem pointwise_parts_of_gram (v : Fin 3 → ℂ) (n x y : Triple)
    (hGram : Gram v n) (hn : AreaResponseVarianceAlgebra.sq n = 1) :
    let S := ∑ i, ‖v i‖ ^ 2
    let u := combine v x
    let z := combine v y
    ‖u + Complex.I * z‖ ^ 2 = ‖u‖ ^ 2 + ‖z‖ ^ 2 + 2 * (u * conj z).im ∧
    ‖u‖ ^ 2 + ‖z‖ ^ 2 = S / 2 * dot n (kernelApply x y n) ∧
    (2 * (u * conj z).im) ^ 2 = S ^ 2 * dot n (cross x y) ^ 2 := by
  dsimp only
  let S : ℝ := ∑ i, ‖v i‖ ^ 2
  let u := combine v x
  let z := combine v y
  have hu := direction_sq_of_gram v n x hGram
  have hz := direction_sq_of_gram v n y hGram
  change ‖u + Complex.I * z‖ ^ 2 = _ ∧ ‖u‖ ^ 2 + ‖z‖ ^ 2 = S / 2 * _ ∧ _
  refine ⟨?_, ?_, ?_⟩
  · simp only [norm_identity, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im]
    ring
  · rw [kernel_quad x y n hn]
    linear_combination (1 / 2 : ℝ) * hu + (1 / 2 : ℝ) * hz
  · change (2 * (u * conj z).im) ^ 2 = S ^ 2 * dot n (cross x y) ^ 2
    have hComplex : (2 * (u * conj z).im) ^ 2 =
        (2 * ‖u‖ ^ 2) * (2 * ‖z‖ ^ 2) - (2 * (u * conj z).re) ^ 2 := by
      simp only [norm_identity, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
    have hre : 2 * (u * conj z).re = S * (dot x y - dot x n * dot y n) :=
      covariance v n x y hGram
    calc
      _ = S ^ 2 * ((AreaResponseVarianceAlgebra.sq x - dot x n ^ 2) * (AreaResponseVarianceAlgebra.sq y - dot y n ^ 2) -
          (dot x y - dot x n * dot y n) ^ 2) := by
        rw [hComplex, hu, hz, hre]
        ring
      _ = _ := by rw [projected_gram_det x y n hn]

theorem gram_of_isotropy (v : Fin 3 → ℂ) (n : Triple)
    (hv : ∑ i, v i ^ 2 = 0) (hvn : ∑ i, (n i : ℂ) * v i = 0) (hn : AreaResponseVarianceAlgebra.sq n = 1) :
    Gram v n :=
  Direction.pointwise_entry v n hv hvn hn

end Bolza.KYBall.AreaResponseVariancePointwise
