/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.Straightening.AnnulusDiskDilation
public import Bolza.PaperSkeleton.Straightening.CrosscutBridge

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.Straightening.AnnulusLift

open Set Filter Metric Function
open Model ClosedGeodesics CrosscutCoordinates CrosscutAxisDisk CrosscutLimits
open CrosscutCompactification CrosscutBridge AnnulusDiskDilation
open ThinPartUniformizingAction ThinPartCayleySchwarz
open scoped UpperHalfPlane Topology

variable {X : Surface} {h : X.group}

/-- The root-axis Cayley chart on the universal cover. -/
def rootChart (a : AxisData X h) (w : ℍ) : ℂ :=
  toDisk UpperHalfPlane.I ((nativeSL2 a.matrix).symm w)

theorem rootChart_injective (a : AxisData X h) : Injective (rootChart a) :=
  (R2EOctagonBelyiSide.CayleyRotation.toDisk_injective _).comp (nativeSL2 a.matrix).symm.injective

private theorem normalized_power (a : AxisData X h) (w : ℍ) (n : ℕ) :
    (((nativeSL2 a.matrix).symm (((h ^ n : X.group) : ℍ ≃ᵢ ℍ) w)) : ℂ) =
      (Real.exp ((n : ℝ) * translationLength X h) : ℂ) * ((nativeSL2 a.matrix).symm w : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, Real.exp_add, Complex.ofReal_mul, pow_succ']
    change (((nativeSL2 a.matrix).symm ((h : ℍ ≃ᵢ ℍ) (((h ^ n : X.group) : ℍ ≃ᵢ ℍ) w))) : ℂ) = _
    rw [axis_coordinate_dilation a, ih, ← mul_assoc, mul_comm (Real.exp (translationLength X h) : ℂ)]

/-- The real disk shift for the deck root agrees on every lifted point. -/
theorem rootChart_shift (a : AxisData X h) :
    ∃ r : ℝ, |r| < 1 ∧
      ∀ w : ℍ, diskShift r (rootChart a w) = rootChart a ((h : ℍ ≃ᵢ ℍ) w) := by
  let l := Real.exp (translationLength X h)
  have hl : 0 < l := Real.exp_pos _
  let r := (1 - l) / (1 + l)
  have hd : 0 < 1 + l := by linarith
  have hr : |r| < 1 := by
    apply abs_lt.mpr
    exact ⟨(lt_div_iff₀ hd).mpr (by linarith), (div_lt_iff₀ hd).mpr (by linarith)⟩
  have he : (1 - r) / (1 + r) = l := by
    have hn : 1 + r ≠ 0 := (by linarith [(abs_lt.mp hr).1] : 0 < 1 + r).ne'
    apply (div_eq_iff hn).mpr
    dsimp only [r]
    field_simp [hd.ne']
    <;> ring
  refine ⟨r, hr, fun w => ?_⟩
  change diskShift r (rootChart a w) = toDisk UpperHalfPlane.I
    (((nativeSL2 a.matrix).symm ((h : ℍ ≃ᵢ ℍ) w)) : ℂ)
  rw [rootChart, diskShift_cayley hr, he, axis_coordinate_dilation a]

/-- Compactify the whole lifted real line in the root-axis disk chart. The
open trace is exactly the image of the real lift. -/
theorem exists_root_crosscut (a : AxisData X h) {n : ℕ} (hn : 0 < n)
    (G : C(ℝ, ℍ)) (hi : Injective G)
    (hG : ∀ t, G (t + 1) = ((h ^ n : X.group) : ℍ ≃ᵢ ℍ) (G t)) :
    ∃ A : Path (-1 : ℂ) 1, A.IsCrosscut (ball (0 : ℂ) 1) ∧
      range A ∩ ball (0 : ℂ) 1 = range (rootChart a ∘ G) := by
  let W : ℝ → ℍ := (nativeSL2 a.matrix).symm ∘ G
  have hW : Continuous W := (nativeSL2 a.matrix).symm.continuous.comp G.continuous
  have hw (t : ℝ) : (W t : ℂ) ≠ 0 := by
    intro he
    exact (W t).im_pos.ne' (by simpa using congrArg Complex.im he)
  have hP (t : ℝ) : (W (t + 1) : ℂ) =
      (Real.exp ((n : ℝ) * translationLength X h) : ℂ) * (W t : ℂ) := by
    change (((nativeSL2 a.matrix).symm (G (t + 1))) : ℂ) = _
    rw [hG]
    exact normalized_power a (G t) n
  obtain ⟨h₀, h₁⟩ := dilation_limits (mul_pos (Nat.cast_pos.mpr hn) a.positive)
    (UpperHalfPlane.continuous_coe.comp hW) hw hP
  let F : C(ℝ, ℂ) := ⟨rootChart a ∘ G, (toDisk_analytic UpperHalfPlane.I).continuous.comp hW⟩
  have hF₀ : Tendsto F atBot (𝓝 (-1)) := by
    change Tendsto (fun t => toDisk UpperHalfPlane.I (W t : ℂ)) atBot (𝓝 (-1))
    exact cayley_limit_neg (Z := fun t => (W t : ℂ)) h₀ UpperHalfPlane.I
      (show Complex.I.re = 0 from Complex.I_re)
  have hF₁ : Tendsto F atTop (𝓝 1) := by
    change Tendsto (fun t => toDisk UpperHalfPlane.I (W t : ℂ)) atTop (𝓝 1)
    exact cayley_limit_pos (W := W) h₁ UpperHalfPlane.I
  obtain ⟨A, ha₀, ha₁, hiA, hA⟩ := exists_compactification_image F hF₀ hF₁
  have hinside (t : unitInterval) (ht₀ : t ≠ 0) (ht₁ : t ≠ 1) : ‖A t‖ < 1 := by
    have ht : t ∈ Ioo (0 : unitInterval) 1 :=
      ⟨lt_of_le_of_ne (show (0 : unitInterval) ≤ t from t.property.1) ht₀.symm,
       lt_of_le_of_ne (show t ≤ (1 : unitInterval) from t.property.2) ht₁⟩
    have hm : A t ∈ range F := hA ▸ mem_image_of_mem A ht
    obtain ⟨s, hs⟩ := hm
    rw [← hs]
    exact toDisk_lt _ _
  let P : Path (-1 : ℂ) 1 := ⟨A, ha₀, ha₁⟩
  have hPcut : P.IsCrosscut (ball (0 : ℂ) 1) := by
    exact crosscut_of_compactified (u := (1 : ℂ)) (by simp) A ha₀ ha₁
      (hiA ((rootChart_injective a).comp hi)) hinside
  exact ⟨P, hPcut, (hPcut.range_inter_eq_image_Ioo isOpen_ball).trans hA⟩

end Bolza.PaperSkeleton.Straightening.AnnulusLift
