/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.Straightening.CrosscutCompactification
public import Bolza.PaperSkeleton.Straightening.CrosscutCoordinates
public import Bolza.PaperSkeleton.Straightening.CrosscutLimits

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.Straightening.CrosscutAxisDisk

open Filter Set Model ClosedGeodesics Carriers
open CrosscutCompactification CrosscutCoordinates CrosscutLimits
open ThinPartUniformizingAction ThinPartCayleySchwarz
open scoped Topology UpperHalfPlane ComplexConjugate Manifold ContDiff

private theorem imaginary_coe (z : ℍ) (hz : z.re = 0) :
    (z : ℂ) = (z.im : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [hz, Complex.mul_re, Complex.mul_im]

private theorem conj_of_imaginary (z : ℍ) (hz : z.re = 0) :
    conj (z : ℂ) = -(z : ℂ) := by
  apply Complex.ext <;> simp [hz]

private theorem cayley_imaginary (z w : ℍ) (hz : z.re = 0) (hw : w.re = 0) :
    toDisk z w = ((w.im - z.im) / (w.im + z.im) : ℝ) := by
  rw [toDisk, conj_of_imaginary z hz, sub_neg_eq_add,
    imaginary_coe z hz, imaginary_coe w hw, ← sub_mul, ← add_mul,
    mul_div_mul_right _ _ Complex.I_ne_zero, Complex.ofReal_div,
    Complex.ofReal_sub, Complex.ofReal_add]

private theorem diameter_range (z : ℍ) (hz : z.re = 0) :
    (fun w : ℍ => toDisk z w) '' {w : ℍ | w.re = 0} =
      (fun r : ℝ => (r : ℂ)) '' Ioo (-1 : ℝ) 1 := by
  ext v
  constructor
  · rintro ⟨w, hw, rfl⟩
    have h := add_pos w.im_pos z.im_pos
    refine ⟨(w.im - z.im) / (w.im + z.im), ⟨?_, ?_⟩, (cayley_imaginary z w hz hw).symm⟩
    · apply (lt_div_iff₀ h).mpr
      linarith [w.im_pos]
    · apply (div_lt_iff₀ h).mpr
      linarith [z.im_pos]
  · rintro ⟨r, hr, rfl⟩
    have h₀ : 0 < 1 + r := by linarith [hr.1]
    have h₁ : 0 < 1 - r := by linarith [hr.2]
    let y := z.im * (1 + r) / (1 - r)
    have hyp : 0 < y := div_pos (mul_pos z.im_pos h₀) h₁
    let w : ℍ := ⟨(y : ℂ) * Complex.I, by simpa [Complex.mul_im] using hyp⟩
    have hw : w.re = 0 := by change ((y : ℂ) * Complex.I).re = 0; simp [Complex.mul_re]
    have hwi : w.im = y := by change ((y : ℂ) * Complex.I).im = y; simp [Complex.mul_im]
    refine ⟨w, hw, ?_⟩
    change toDisk z (w : ℂ) = (r : ℂ)
    rw [cayley_imaginary z w hz hw, hwi]
    congr 1
    apply (div_eq_iff (add_pos hyp z.im_pos).ne').mpr
    dsimp only [y]
    field_simp [h₁.ne']
    <;> ring

private theorem normalized_chart_data {X : Surface} {g : X.group} (a : AxisData X g)
    (z : ℍ) :
    ∃ u : ℂ, ‖u‖ = 1 ∧
      ∀ w : ℍ, toDisk z w =
        u * toDisk ((nativeSL2 a.matrix).symm z) ((nativeSL2 a.matrix).symm w) := by
  let E := nativeSL2 a.matrix
  have hE : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω E := by
    change ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (fun w : ℍ => Matrix.SpecialLinearGroup.mapGL ℝ a.matrix • w)
    exact UpperHalfPlane.contMDiff_smul (by simp)
  obtain ⟨u, hu, h⟩ := centered_cayley_covariance E hE (E.symm z)
  refine ⟨u, hu, fun w => ?_⟩
  change toDisk z w = u * toDisk (E.symm z) (E.symm w)
  simpa only [E.apply_symm_apply] using h (E.symm w)

private theorem diameter_of_chart {X : Surface} {g : X.group} (a : AxisData X g) {z : ℍ}
    (hz : z ∈ carrier g) (u : ℂ)
    (hchart : ∀ w : ℍ, toDisk z w =
      u * toDisk ((nativeSL2 a.matrix).symm z) ((nativeSL2 a.matrix).symm w)) :
    (fun w : ℍ => toDisk z w) '' carrier g =
      (fun r : ℝ => u * (r : ℂ)) '' Ioo (-1 : ℝ) 1 := by
  let E := nativeSL2 a.matrix
  have hz₀ : (E.symm z).re = 0 := by
    apply (mem_axisCarrier_iff a z).mp
    rwa [axisCarrier_eq_carrier a]
  have hcarrier : E.symm '' carrier g = {w : ℍ | w.re = 0} := by
    ext w
    constructor
    · rintro ⟨v, hv, rfl⟩
      apply (mem_axisCarrier_iff a v).mp
      rwa [axisCarrier_eq_carrier a]
    · intro hw
      refine ⟨E w, ?_, E.symm_apply_apply w⟩
      rw [← axisCarrier_eq_carrier a, mem_axisCarrier_iff, E.symm_apply_apply]
      exact hw
  change (fun w : ℍ => toDisk z w) '' carrier g = _
  exact calc
    _ = (fun v : ℂ => u * v) '' ((fun w : ℍ => toDisk (E.symm z) w) '' (E.symm '' carrier g)) := by
      simp only [Set.image_image, Function.comp_def, hchart] <;> rfl
    _ = _ := by rw [hcarrier, diameter_range (E.symm z) hz₀, Set.image_image]

theorem cayley_limit_neg {Z : ℝ → ℂ} (h : Tendsto Z atBot (𝓝 0))
    (z : ℍ) (hz : z.re = 0) :
    Tendsto (fun t => toDisk z (Z t)) atBot (𝓝 (-1)) := by
  have hz_ne : (z : ℂ) ≠ 0 := by
    intro he
    have him := congrArg Complex.im he
    exact z.im_pos.ne' (by simpa using him)
  have hd : (0 : ℂ) - conj (z : ℂ) ≠ 0 := by
    rw [conj_of_imaginary z hz, sub_neg_eq_add, zero_add]
    exact hz_ne
  have he : ((0 : ℂ) - (z : ℂ)) / (0 - conj (z : ℂ)) = -1 := by
    rw [conj_of_imaginary z hz, sub_neg_eq_add, zero_add, zero_sub, neg_div,
      div_self hz_ne]
  rw [← he]
  exact (h.sub tendsto_const_nhds).div (h.sub tendsto_const_nhds) hd

theorem cayley_limit_pos {W : ℝ → ℍ}
    (h : Tendsto (fun t => (W t : ℂ)⁻¹) atTop (𝓝 0)) (z : ℍ) :
    Tendsto (fun t => toDisk z (W t)) atTop (𝓝 1) := by
  have he (t : ℝ) : toDisk z (W t) =
      (1 - (z : ℂ) * (W t : ℂ)⁻¹) / (1 - conj (z : ℂ) * (W t : ℂ)⁻¹) := by
    have hw : (W t : ℂ) ≠ 0 := by
      intro he
      have him := congrArg Complex.im he
      exact (W t).im_pos.ne' (by simpa using him)
    have hcancel (v : ℂ) : ((W t : ℂ) - v) * (W t : ℂ)⁻¹ = 1 - v * (W t : ℂ)⁻¹ := by
      rw [sub_mul, mul_inv_cancel₀ hw]
    rw [← hcancel, ← hcancel, mul_div_mul_right _ _ (inv_ne_zero hw)]
    rfl
  have hnum : Tendsto (fun t => 1 - (z : ℂ) * (W t : ℂ)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℂ))).sub (tendsto_const_nhds.mul h :
      Tendsto (fun t => (z : ℂ) * (W t : ℂ)⁻¹) atTop (𝓝 ((z : ℂ) * 0)))
  have hden : Tendsto (fun t => 1 - conj (z : ℂ) * (W t : ℂ)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℂ))).sub (tendsto_const_nhds.mul h :
      Tendsto (fun t => conj (z : ℂ) * (W t : ℂ)⁻¹) atTop (𝓝 (conj (z : ℂ) * 0)))
  have hlim := hnum.div hden (one_ne_zero : (1 : ℂ) ≠ 0)
  change Tendsto (fun t => (1 - (z : ℂ) * (W t : ℂ)⁻¹) /
    (1 - conj (z : ℂ) * (W t : ℂ)⁻¹)) atTop (𝓝 ((1 : ℂ) / 1)) at hlim
  rw [div_one] at hlim
  exact hlim.congr (fun t => (he t).symm)

/-- A lifted period in the centered chart extends to the two endpoints of
the diameter of its own axis. Interior values are images of actual lift points. -/
theorem compactified_lift_diameter {X : Surface} {g : X.group} (a : AxisData X g) {z : ℍ}
    (hz : z ∈ carrier g) (G : C(ℝ, ℍ))
    (hG : ∀ t, G (t + 1) = (g : ℍ ≃ᵢ ℍ) (G t)) :
    ∃ (u : ℂ) (A : C(unitInterval, ℂ)), ‖u‖ = 1 ∧ A 0 = -u ∧ A 1 = u ∧
      (fun w : ℍ => toDisk z w) '' carrier g = (fun r : ℝ => u * (r : ℂ)) '' Ioo (-1 : ℝ) 1 ∧
      (Function.Injective G → InjOn A (Ioo (0 : unitInterval) 1)) ∧
      ∀ t : unitInterval, t ≠ 0 → t ≠ 1 → ∃ s : ℝ, toDisk z (G s) = A t := by
  obtain ⟨u, hu, hchart⟩ := normalized_chart_data a z
  let E := nativeSL2 a.matrix
  let W : ℝ → ℍ := E.symm ∘ G
  have hc : Continuous W := E.symm.continuous.comp G.continuous
  have hz₀ : (E.symm z).re = 0 := by
    apply (mem_axisCarrier_iff a z).mp
    rwa [axisCarrier_eq_carrier a]
  have hn (t : ℝ) : (W t : ℂ) ≠ 0 := by
    intro he
    have hi := congrArg Complex.im he
    exact (W t).im_pos.ne' (by simpa using hi)
  have hd (t : ℝ) : (W (t + 1) : ℂ) = (Real.exp (translationLength X g) : ℂ) * (W t : ℂ) := by
    change (E.symm (G (t + 1)) : ℂ) = _
    rw [hG]
    exact axis_coordinate_dilation a (G t)
  obtain ⟨h₀, h₁⟩ := dilation_limits a.positive (UpperHalfPlane.continuous_coe.comp hc) hn hd
  let F : C(ℝ, ℂ) := ⟨fun t => toDisk z (G t), (toDisk_analytic z).continuous.comp G.continuous⟩
  have hF₀ : Tendsto F atBot (𝓝 (-u)) := by
    change Tendsto (fun t => toDisk z (G t)) atBot (𝓝 (-u))
    simp only [hchart]
    change Tendsto (fun t => u * toDisk (E.symm z) (W t : ℂ)) atBot (𝓝 (-u))
    have hlim := (tendsto_const_nhds (x := u)).mul
      (cayley_limit_neg (Z := fun t => (W t : ℂ)) h₀ (E.symm z) hz₀)
    simpa only [mul_neg, mul_one] using hlim
  have hF₁ : Tendsto F atTop (𝓝 u) := by
    change Tendsto (fun t => toDisk z (G t)) atTop (𝓝 u)
    simp only [hchart]
    change Tendsto (fun t => u * toDisk (E.symm z) (W t : ℂ)) atTop (𝓝 u)
    simpa only [mul_one] using
      (tendsto_const_nhds (x := u)).mul (cayley_limit_pos (W := W) h₁ (E.symm z))
  obtain ⟨A, hA₀, hA₁, hAi, hA⟩ := exists_compactification F hF₀ hF₁
  refine ⟨u, A, hu, hA₀, hA₁, diameter_of_chart a hz u hchart, ?_, hA⟩
  intro hinj
  exact hAi ((R2EOctagonBelyiSide.CayleyRotation.toDisk_injective z).comp hinj)

end Bolza.PaperSkeleton.Straightening.CrosscutAxisDisk
