/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.NativeTrialSquareGradient

/-! The square-gradient product rule controls the Dirichlet error of the
actual admitted squares. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.NativeTrialSquareEnergy

open GluedCurve MeasureTheory WPNativeBolzaEvaluation
open scoped ENNReal ContDiff Manifold
open BoundCertificate.NativeVariation (coefficient)

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

variable (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint)

local notation "μ" => BolzaSpectralInput.nativeVolume G
local notation "H" => Reference.H1 G A
local notation "E" => Reference.energy G A
local notation "P" => 𝓘(ℝ, ThinPartFermi.Plane)
local notation "IR" => 𝓘(ℝ, ℝ)

/-- A pointwise domination of half-gradients gives the corresponding
triangle estimate in the native Dirichlet seminorm. -/
private theorem energy_le_of_domination (w u v : H) {b c : ℝ}
    (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hBound : ∀ᵐ p ∂μ, ‖coefficient (G := G) (A := A) w p‖ ≤
      b * ‖coefficient (G := G) (A := A) u p‖ +
      c * ‖coefficient (G := G) (A := A) v p‖) :
    √(E w w) ≤ b * √(E u u) + c * √(E v v) := by
  obtain ⟨L, hL, hRaw, hE, _, _, _, _, _⟩ := T3NativeFullEnergy.admission G A
  have hEnergy (x : H) : GradientForm.energy μ (L x) = E x x := hE x
  have hCoef (x : H) : L x =ᵐ[μ] coefficient (G := G) (A := A) x := hRaw x
  let m (x : H) (p : Space) := ‖L x p‖
  have hM (x : H) : MemLp (m x) 2 μ := (hL x).norm
  let v₂ (x : H) := (hM x).toLp (m x)
  have hNorm (x : H) : √(E x x) = 2 * ‖v₂ x‖ := by
    rw [← hEnergy x, GradientForm.energy, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num
    rw [← ResidualUniformError.diskL2_eq_norm G _ (hM x)]
    rfl
  have hL2 : ‖v₂ w‖ ≤ 1 * ‖b • v₂ u + c • v₂ v‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hBound, hCoef w, hCoef u, hCoef v, (hM w).coeFn_toLp,
      (hM u).coeFn_toLp, (hM v).coeFn_toLp,
      Lp.coeFn_smul b (v₂ u), Lp.coeFn_smul c (v₂ v),
      Lp.coeFn_add (b • v₂ u) (c • v₂ v)] with p hp hw hu hv hw₂ hu₂ hv₂ hb₂ hc₂ hs
    change L w p = _ at hw
    change L u p = _ at hu
    change L v p = _ at hv
    have h : m w p ≤ b * m u p + c * m v p := by
      simpa only [m, hw, hu, hv] using hp
    change v₂ w p = m w p at hw₂
    change v₂ u p = m u p at hu₂
    change v₂ v p = m v p at hv₂
    rw [hw₂, hs]
    simp only [Pi.add_apply, hb₂, hc₂, Pi.smul_apply, smul_eq_mul, hu₂, hv₂, one_mul]
    rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg
      (add_nonneg (mul_nonneg hb (norm_nonneg _)) (mul_nonneg hc (norm_nonneg _)))]
    exact h
  have hTriangle := norm_add_le (b • v₂ u) (c • v₂ v)
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hb, Real.norm_of_nonneg hc] at hTriangle
  have hTransfer := (by simpa only [one_mul] using hL2 :
    ‖v₂ w‖ ≤ ‖b • v₂ u + c • v₂ v‖).trans hTriangle
  rw [hNorm w, hNorm u, hNorm v]
  exact (mul_le_mul_of_nonneg_left hTransfer (by norm_num)).trans_eq (by ring)

/-- Transfer the energy norm from a trial column to an eigenfunction
column by the two pointwise bounds in the square product rule. -/
theorem square_diff_energy {φ t : Space → ℝ} (hφ : ContMDiff P IR 1 φ) (ht : ContMDiff P IR 1 t)
    (u v uSq vSq : H)
    (hu : ∀ᵐ p ∂μ, Reference.value G A u p = φ p)
    (hv : ∀ᵐ p ∂μ, Reference.value G A v p = t p)
    (huSq : ∀ᵐ p ∂μ, Reference.value G A uSq p = φ p ^ 2)
    (hvSq : ∀ᵐ p ∂μ, Reference.value G A vSq p = t p ^ 2)
    {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (hφBound : ∀ᵐ p ∂μ, |φ p| ≤ B)
    (hErr : ∀ᵐ p ∂μ, |φ p - t p| ≤ ε) :
    √(E (uSq - vSq) (uSq - vSq)) ≤
      2 * B * √(E (u - v) (u - v)) + 2 * ε * √(E v v) := by
  let C := fun x : H => coefficient (G := G) (A := A) x
  obtain ⟨L, _, hRaw, _, _, _, _, _, _⟩ := T3NativeFullEnergy.admission G A
  have hCoef (x : H) : L x =ᵐ[μ] C x := hRaw x
  have hSub (x y : H) : ∀ᵐ p ∂μ, C (x - y) p = C x p - C y p := by
    filter_upwards [hCoef (x - y), hCoef x, hCoef y] with p h₀ h₁ h₂
    change L (x - y) p = C (x - y) p at h₀
    change L x p = C x p at h₁
    change L y p = C y p at h₂
    rw [← h₀, map_sub, Pi.sub_apply, h₁, h₂]
  have h₁ := NativeTrialSquareGradient.coefficient_sq_ae G A hφ u uSq hu huSq
  have h₂ := NativeTrialSquareGradient.coefficient_sq_ae G A ht v vSq hv hvSq
  apply energy_le_of_domination G A (uSq - vSq) (u - v) v (by positivity) (by positivity)
  filter_upwards [hSub uSq vSq, hSub u v, h₁, h₂, hφBound, hErr] with p hS hD ha hb hp hq
  change C (uSq - vSq) p = C uSq p - C vSq p at hS
  change C (u - v) p = C u p - C v p at hD
  change C uSq p = (2 * φ p) • C u p at ha
  change C vSq p = (2 * t p) • C v p at hb
  have hProd : C (uSq - vSq) p =
      (2 * φ p) • C (u - v) p + (2 * (φ p - t p)) • C v p := by
    rw [hS, hD, ha, hb]
    simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_sub]
    ring
  change ‖C (uSq - vSq) p‖ ≤ _
  rw [hProd]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by norm_num)) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq (by norm_num)) (norm_nonneg _))

end Bolza.KYBall.NativeTrialSquareEnergy

#print axioms Bolza.KYBall.NativeTrialSquareEnergy.square_diff_energy
