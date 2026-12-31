/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionFrames
import Bolza.PaperSkeleton.IntegratedChart.ReflectedLengthDensity
import Mathlib.Tactic.Ring

/-! Differentiate the seam equivariance of the length lift. Only the
source reflection uses a Fermi frame. The target reflection may act on
the whole pant containing the image. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionReflectionDerivative

open Complex Filter
open WPNativeBeltramiDifferential (antiPart linearPart realDet)
open AC0070ThetaDistortionFrames (mirror shearMap)
open scoped ComplexConjugate Topology

local notation "DMap" => ℂ →L[ℝ] ℂ

private theorem mirror_involutive : mirror.comp mirror = ContinuousLinearMap.id ℝ ℂ := by
  apply ContinuousLinearMap.ext
  intro v
  change -conj (-conj v) = v
  simp

/-- Reverse the tangential axis before shearing, then read the shear
with the opposite sign in the reflected frame. -/
theorem reflection_shear_comm (b : ℝ) :
    mirror.comp (shearMap b) = (shearMap (-b)).comp mirror := by
  apply ContinuousLinearMap.ext
  intro v
  have h (c : ℝ) (z : ℂ) : shearMap c z = z + (c * z.im : ℝ) := by
    simp [shearMap, Complex.real_smul]
  change -conj (shearMap b v) = shearMap (-b) (-conj v)
  apply Complex.ext <;> simp [h] <;> ring

/-- For the same length map in fixed charts, differentiate the
source-to-target seam-reflection identity. The output reflection is
differentiated at L(x) in the target pant chart. -/
theorem equivariant_derivative {L σ R : ℂ → ℂ} {x : ℂ} {A A' B : DMap}
    (hA : HasFDerivAt L A x) (hA' : HasFDerivAt L A' (σ x))
    (hσ : HasFDerivAt σ mirror x) (hR : HasFDerivAt R B (L x))
    (h : L ∘ σ =ᶠ[𝓝 x] R ∘ L) :
    A' = B.comp (A.comp mirror) := by
  have he : A'.comp mirror = B.comp A := by
    exact (hA'.comp x hσ).fderiv.symm.trans
      ((hR.comp x hA).congr_of_eventuallyEq h).fderiv
  apply ContinuousLinearMap.ext
  intro v
  have hv := congrArg (fun D : DMap => D (mirror v)) he
  have hinv : mirror (mirror v) = v :=
    congrArg (fun D : DMap => D v) mirror_involutive
  change A' (mirror (mirror v)) = B (A (mirror v)) at hv
  rw [hinv] at hv
  exact hv

/-- The physical expression at the reflected point has the opposite
shear after removing the two orthogonal changes of frame. -/
theorem equivariant_sheared_derivative {L σ R : ℂ → ℂ} {x : ℂ} {A A' B : DMap}
    (hA : HasFDerivAt L A x) (hA' : HasFDerivAt L A' (σ x))
    (hσ : HasFDerivAt σ mirror x) (hR : HasFDerivAt R B (L x))
    (h : L ∘ σ =ᶠ[𝓝 x] R ∘ L) (b : ℝ) :
    A'.comp (shearMap b) = B.comp ((A.comp (shearMap (-b))).comp mirror) := by
  have hEq := equivariant_derivative hA hA' hσ hR h
  apply ContinuousLinearMap.ext
  intro v
  rw [hEq]
  change B (A (mirror (shearMap b v))) = B (A (shearMap (-b) (mirror v)))
  exact congrArg (fun u => B (A u))
    (congrArg (fun D : DMap => D v) (reflection_shear_comm b))

/-- A pair of reversing orthogonal factors leaves distortion
invariant. The scalar in the output chart absorbs its orientation-
preserving factor, including a change of conformal scale. -/
theorem distortion_of_paired_reflections (A B E : DMap) {β : ℂ} (hβ : β ≠ 0)
    (hB : ∀ v, B v = β * mirror v)
    (hE : E = B.comp (A.comp mirror)) :
    LengthMap.distortion E = LengthMap.distortion A := by
  let M := mirror.comp (A.comp mirror)
  have hFrame (v : ℂ) : E v = β * M (1 * v) := by
    rw [one_mul, hE]
    change B (A (mirror v)) = β * mirror (A (mirror v))
    exact hB _
  have hNorm := (LengthMap.conformal_change (D := M) (D' := E) one_ne_zero hβ hFrame).2
  obtain ⟨hLinear, hAnti⟩ := ReflectedLengthDensity.reflected_parts A
  change linearPart M = conj (linearPart A) at hLinear
  change antiPart M = conj (antiPart A) at hAnti
  unfold LengthMap.distortion
  rw [hNorm, hLinear, hAnti, ← map_div₀ (starRingEnd ℂ), Complex.norm_conj]

/-- The collar pair inequality follows from equivariance of the same
length map, with the target reflection differentiated in the pant. -/
theorem pair_of_seam_equivariance {L σ R : ℂ → ℂ} {x : ℂ} {A A' B : DMap} {β : ℂ}
    (hA : HasFDerivAt L A x) (hA' : HasFDerivAt L A' (σ x))
    (hσ : HasFDerivAt σ mirror x) (hR : HasFDerivAt R B (L x))
    (h : L ∘ σ =ᶠ[𝓝 x] R ∘ L) (hDet : 0 < realDet A)
    (hβ : β ≠ 0) (hB : ∀ v, B v = β * mirror v) (b : ℝ) :
    let d := LengthMap.distortion A
    LengthMap.distortion (A.comp (shearMap b)) +
      LengthMap.distortion (A'.comp (shearMap b)) ≤
        2 * (d + b ^ 2 / 4 * (11 / 10 * (1 + d) + 11 * d)) := by
  dsimp only
  have hEq := equivariant_sheared_derivative hA hA' hσ hR h b
  rw [distortion_of_paired_reflections _ _ _ hβ hB hEq]
  exact AC0070ThetaDistortionFrames.shear_pair_distortion A b hDet

end Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionReflectionDerivative
