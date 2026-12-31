/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.NativeMemberBeltramiComposition
import Bolza.NativeMemberCoverBersChart
import Bolza.ThinPartCayleySchwarz
import Bolza.WPDiskRealHolomorphy

/-! Recognition of the native MRMT deck conjugates from pointwise regularity. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

namespace Bolza.NativeMemberDeckRecognition

open Bundle Complex Filter Set WPNativeBeltramiDifferential WPNativeBolzaEvaluation
open GluedCurve
open WPNativeQuadraticPullback (upperExpression upperExpression_apply)
open scoped ComplexConjugate ContDiff Manifold Topology UpperHalfPlane

local notation "CC" => 𝓘(ℂ, ℂ)
local notation "nativeDirection" => T3NativeWPUnits.normalizedDirection
local notation "frameCover" => MeasurableFrame.canonicalCover

/-- Postcomposition with the conformal chart preserves the Beltrami equation
and multiplies the complex-linear part by the chart derivative. -/
theorem beltrami_postcompose (f g : ℂ → ℂ) (z μ : ℂ) (L : ℂ →L[ℝ] ℂ)
    (hf : HasFDerivAt f L z) (hg : DifferentiableAt ℂ g (f z))
    (hμ : antiPart L = μ * linearPart L) :
    let D := fderiv ℝ (g ∘ f) z
    linearPart D = deriv g (f z) * linearPart L ∧ antiPart D = μ * linearPart D :=
  NativeMemberBeltramiComposition.beltrami_postcompose f g z μ L hf hg hμ

/-- A chain-rule identity through two Beltrami differentials turns a
covariant deck multiplier into the complex differential of the conjugate. -/
theorem deck_differential (Lz Lw D : ℂ →L[ℝ] ℂ) (μz μw a : ℂ)
    (hz : antiPart Lz = μz * linearPart Lz) (hw : antiPart Lw = μw * linearPart Lw)
    (hCov : μw * conj a = a * μz) (hsmall : ‖μz‖ < 1)
    (hne : linearPart Lz ≠ 0)
    (hChain : ∀ v, D (Lz v) = Lw (a * v)) (u : ℂ) :
    D u = (linearPart Lw * a / linearPart Lz) * u := by
  obtain ⟨v, rfl⟩ := (beltrami_bijective Lz μz ‖μz‖ hz le_rfl hsmall hne).2 u
  have hLz : Lz v = linearPart Lz * (v + μz * conj v) := by
    rw [decomposition, hz]
    ring
  have hLw : Lw (a * v) = linearPart Lw * a * (v + μz * conj v) := by
    rw [decomposition, hw, map_mul]
    calc
      _ = linearPart Lw * a * v + linearPart Lw * (μw * conj a) * conj v := by ring
      _ = _ := by rw [hCov] <;> ring
  rw [hChain, hLw, hLz]
  field_simp [hne] <;> ring

/-- The same pointwise calculation eliminates the anti-linear coefficient. -/
theorem antiPart_deck_eq_zero (Lz Lw D : ℂ →L[ℝ] ℂ) (μz μw a : ℂ)
    (hz : antiPart Lz = μz * linearPart Lz) (hw : antiPart Lw = μw * linearPart Lw)
    (hCov : μw * conj a = a * μz) (hsmall : ‖μz‖ < 1)
    (hne : linearPart Lz ≠ 0) (hChain : ∀ v, D (Lz v) = Lw (a * v)) :
    antiPart D = 0 :=
  (coefficients_unique D _ 0 fun u => by
    simpa only [zero_mul, add_zero] using
      deck_differential Lz Lw D μz μw a hz hw hCov hsmall hne hChain u).2

/-- Vanishing anti-linear coefficients at every point of an open
complex chart give holomorphicity of the real differentiable map. -/
theorem analyticOnNhd_of_antiPart_zero (f : ℂ → ℂ) (s : Set ℂ) (hs : IsOpen s)
    (hd : ∀ z ∈ s, DifferentiableAt ℝ f z)
    (ha : ∀ z ∈ s, antiPart (fderiv ℝ f z) = 0) : AnalyticOnNhd ℂ f s := by
  have hDiff : DifferentiableOn ℂ f s := by
    intro z hz
    let L := fderiv ℝ f z
    have hI : L Complex.I = Complex.I * L 1 := by
      rw [decomposition L Complex.I, decomposition L 1, show antiPart L = 0 from ha z hz]
      simp [mul_comm]
    have hC : DifferentiableAt ℂ f z :=
      differentiableAt_complex_iff_differentiableAt_real.mpr
        ⟨hd z hz, by simpa only [smul_eq_mul] using hI⟩
    exact hC.differentiableWithinAt
  exact hDiff.analyticOnNhd hs

theorem upperExpression_comp (g f : ℍ → ℍ) :
    upperExpression (g ∘ f) = upperExpression g ∘ upperExpression f :=
  NativeMemberBeltramiComposition.upperExpression_comp g f

/-- The reparametrization conjugates the base deck map on the same half-plane. -/
def conjugatedDeck (U : ℍ ≃ₜ ℍ) (g : ℍ ≃ᵢ ℍ) : ℍ ≃ ℍ :=
  (U.symm.toEquiv.trans g.toEquiv).trans U.toEquiv

set_option maxHeartbeats 1000000 in
/-- Pointwise Beltrami covariance makes the actual conjugated deck map holomorphic. -/
theorem conjugatedDeck_holomorphic (U : ℍ ≃ₜ ℍ) (g : ℍ ≃ᵢ ℍ)
    (μ : ℂ → ℂ)
    (hU : ∀ z : ℍ, DifferentiableAt ℝ (upperExpression U) (z : ℂ))
    (hUi : ∀ z : ℍ, DifferentiableAt ℝ (upperExpression U.symm) (z : ℂ))
    (hg : ∀ z : ℍ, DifferentiableAt ℂ (upperExpression g) (z : ℂ))
    (hμ : ∀ z : ℍ, antiPart (fderiv ℝ (upperExpression U) (z : ℂ)) =
      μ (z : ℂ) * linearPart (fderiv ℝ (upperExpression U) (z : ℂ)))
    (hsmall : ∀ z : ℍ, ‖μ (z : ℂ)‖ < 1)
    (hCov : ∀ z : ℍ, μ (g z : ℂ) * conj (deriv (upperExpression g) (z : ℂ)) =
      deriv (upperExpression g) (z : ℂ) * μ (z : ℂ)) :
    ContMDiff CC CC ω (conjugatedDeck U g) := by
  let F := upperExpression (conjugatedDeck U g)
  have hEq : (conjugatedDeck U g : ℍ → ℍ) ∘ U = (U : ℍ → ℍ) ∘ g := by
    funext z
    change U (g (U.symm (U z))) = U (g z)
    rw [U.symm_apply_apply]
  have hChain : F ∘ upperExpression U = upperExpression U ∘ upperExpression g := by
    calc
      _ = upperExpression ((conjugatedDeck U g : ℍ → ℍ) ∘ U) :=
        (upperExpression_comp _ _).symm
      _ = upperExpression ((U : ℍ → ℍ) ∘ g) := congrArg upperExpression hEq
      _ = _ := upperExpression_comp _ _
  have hF (z : ℍ) : DifferentiableAt ℝ F (z : ℂ) := by
    have hEq : F = upperExpression U ∘ (upperExpression g ∘ upperExpression U.symm) := by
      rw [← upperExpression_comp, ← upperExpression_comp] <;> rfl
    rw [hEq]
    have hgi : DifferentiableAt ℝ (upperExpression g)
        (upperExpression U.symm (z : ℂ)) := by
      rw [upperExpression_apply]
      exact (hg (U.symm z)).restrictScalars ℝ
    apply DifferentiableAt.comp (z : ℂ) _ (hgi.comp _ (hUi z))
    simpa only [Function.comp_apply, upperExpression_apply] using hU (g (U.symm z))
  have hAnti (z : ℍ) : antiPart (fderiv ℝ F (U z : ℂ)) = 0 := by
    let L := fderiv ℝ (upperExpression U) (z : ℂ)
    have hL : linearPart L ≠ 0 :=
      NativeMemberBeltramiComposition.linearPart_ne_zero U z _ (hU z) (hUi (U z)) (hμ z)
    apply antiPart_deck_eq_zero L (fderiv ℝ (upperExpression U) (g z : ℂ)) _
      _ _ _ (hμ z) (hμ (g z)) (hCov z) (hsmall z) hL
    intro v
    have h := DFunLike.congr_fun
      (congrArg (fun f : ℂ → ℂ => fderiv ℝ f (z : ℂ)) hChain) v
    rw [fderiv_comp (z : ℂ) (by simpa only [upperExpression_apply] using hF (U z)) (hU z),
      fderiv_comp (z : ℂ) (by simpa only [upperExpression_apply] using hU (g z))
        ((hg z).restrictScalars ℝ),
      (hg z).fderiv_restrictScalars ℝ] at h
    simp only [ContinuousLinearMap.comp_apply, upperExpression_apply] at h
    change fderiv ℝ F (U z : ℂ) (L v) =
      fderiv ℝ (upperExpression U) (g z : ℂ)
        (fderiv ℂ (upperExpression g) (z : ℂ) v) at h
    rw [fderiv_eq_deriv_mul] at h
    exact h
  intro z
  have hHol : AnalyticOnNhd ℂ F UpperHalfPlane.ofComplex.source := by
    apply analyticOnNhd_of_antiPart_zero F _ UpperHalfPlane.ofComplex.open_source
    · intro v hv
      rw [← UpperHalfPlane.ofComplex.left_inv hv]
      exact hF (UpperHalfPlane.ofComplex v)
    · intro v hv
      obtain ⟨w, hw⟩ := U.surjective (UpperHalfPlane.ofComplex v)
      rw [← UpperHalfPlane.ofComplex.left_inv hv, ← hw]
      exact hAnti w
  let coeH : ℍ → ℂ := fun w => w
  have hFanalytic : ContMDiffAt CC CC ω F (z : ℂ) :=
    (hHol (z : ℂ) (WPNativeQuadraticPullback.upper_source_mem z)).contDiffAt.contMDiffAt
  have hCoe : ContMDiffAt CC CC ω coeH z := UpperHalfPlane.contMDiff_coe z
  have hPlane : ContMDiffAt CC CC ω (F ∘ coeH) z := hFanalytic.comp z hCoe
  have hp : 0 < (F (z : ℂ)).im := by
    rw [show F = upperExpression (conjugatedDeck U g) from rfl, upperExpression_apply]
    exact (conjugatedDeck U g z).im_pos
  have hLift : ContMDiffAt CC CC ω (UpperHalfPlane.ofComplex : ℂ → ℍ) (F (coeH z)) :=
    UpperHalfPlane.contMDiffAt_ofComplex (n := ω) hp
  have hMap : (UpperHalfPlane.ofComplex : ℂ → ℍ) ∘ (F ∘ coeH) =
      (conjugatedDeck U g : ℍ → ℍ) := by
    funext w
    change UpperHalfPlane.ofComplex (upperExpression (conjugatedDeck U g) (w : ℂ)) =
      conjugatedDeck U g w
    rw [upperExpression_apply, UpperHalfPlane.ofComplex_apply]
  have hResult := hLift.comp z hPlane
  rw [hMap] at hResult
  exact hResult

/-- A holomorphic conjugate with holomorphic inverse is a hyperbolic isometry. -/
def conjugatedDeckIsometry (U : ℍ ≃ₜ ℍ) (g : ℍ ≃ᵢ ℍ)
    (hf : ContMDiff CC CC ω (conjugatedDeck U g))
    (hi : ContMDiff CC CC ω (conjugatedDeck U g).symm) : ℍ ≃ᵢ ℍ :=
  ThinPartCayleySchwarz.nativeIsometry {
    toEquiv := conjugatedDeck U g
    contMDiff_toFun := hf
    contMDiff_invFun := hi }

set_option maxHeartbeats 1000000 in
/-- The preferred member coefficient satisfies the original MRMT
smallness bound at every point of the plane. -/
theorem member_coefficient_small (G : Geometry) (x y : Fin 3 → ℝ) (hSB : S_B)
    (hsmall : T3NativeAnalyticInputsBoundEq.bound x y < 1) (z : ℂ) :
    ‖NativeMemberCoverBers.memberCoefficient G x y hSB z‖ < 1 := by
  letI := normedGroup hSB G
  letI := normedSpace hSB G
  apply lt_of_le_of_lt _ (NativeMemberCoverBers.member_mrmt_small G x y hSB hsmall)
  unfold NativeMemberCoverBers.memberCoefficient
  exact WPNativePlanarBeltramiRepresentatives.native_preferred_bound frameCover G.rho
    G.compatible G.positive G.measurable G.metric G.assembled G.group G.disjoint G.analytic
    G.projection G.quotient G.projection_eq G.localDiffeo G.pullback systole systole_pos
    (c1_systole_lower hSB G) G.signBase G.signPositive
    (T3QuadraticDictionary.field G (nativeDirection G x y)) z

/-- The actual base deck action is complex differentiable at every upper point. -/
theorem member_base_deck_differentiable (G : Geometry) (γ : G.group) (z : ℍ) :
    DifferentiableAt ℂ (upperExpression (γ : ℍ ≃ᵢ ℍ)) (z : ℂ) :=
  (WPNativeQuadraticPullback.actual_deck_hasDerivAt G.projection G.localDiffeo
    G.group G.quotient G.projection_eq frameCover G.rho G.compatible G.positive G.metric
    G.assembled G.pullback G.signBase G.signPositive γ z).differentiableAt

set_option maxHeartbeats 1000000 in
/-- For a regular reparametrization, the existing member covariance and smallness
identify the actual conjugated deck point map with a hyperbolic isometry. -/
theorem native_conjugatedDeck_holomorphic_isometry (G : Geometry) (x y : Fin 3 → ℝ) (hSB : S_B)
    (hsmall : T3NativeAnalyticInputsBoundEq.bound x y < 1) (U : ℍ ≃ₜ ℍ)
    (hU : ∀ z : ℍ, DifferentiableAt ℝ (upperExpression U) (z : ℂ))
    (hUi : ∀ z : ℍ, DifferentiableAt ℝ (upperExpression U.symm) (z : ℂ))
    (hμ : ∀ z : ℍ, antiPart (fderiv ℝ (upperExpression U) (z : ℂ)) =
      NativeMemberCoverBers.memberCoefficient G x y hSB (z : ℂ) *
        linearPart (fderiv ℝ (upperExpression U) (z : ℂ)))
    (γ : G.group) :
    ∃ g : ℍ ≃ᵢ ℍ, (∀ z : ℍ, g (U z) = U ((γ : ℍ ≃ᵢ ℍ) z)) ∧
      ∀ z : ℍ, DifferentiableAt ℂ (upperExpression g) (z : ℂ) := by
  let μ := NativeMemberCoverBers.memberCoefficient G x y hSB
  have hBound (z : ℍ) : ‖μ (z : ℂ)‖ < 1 :=
    member_coefficient_small G x y hSB hsmall z
  have hHol (δ : G.group) : ContMDiff CC CC ω (conjugatedDeck U (δ : ℍ ≃ᵢ ℍ)) := by
    let g : ℍ ≃ᵢ ℍ := δ
    have hd (z : ℍ) : DifferentiableAt ℂ (upperExpression g) (z : ℂ) :=
      member_base_deck_differentiable G δ z
    have hc (z : ℍ) :
        μ (g z : ℂ) * conj (deriv (upperExpression g) (z : ℂ)) =
          deriv (upperExpression g) (z : ℂ) * μ (z : ℂ) := by
      have ha := WPNativeQuadraticPullback.actual_deck_derivative_ne_zero G.projection
        G.localDiffeo G.group G.quotient G.projection_eq frameCover G.rho G.compatible
        G.positive G.metric G.assembled G.pullback G.signBase G.signPositive δ z
      have h := (div_eq_iff ha).mp
        (NativeMemberCoverBers.member_coefficient_covariance G x y hSB δ z)
      exact h.trans (mul_comm _ _)
    exact conjugatedDeck_holomorphic U g μ hU hUi hd hμ hBound hc
  have hi : ContMDiff CC CC ω (conjugatedDeck U (γ : ℍ ≃ᵢ ℍ)).symm := by
    change ContMDiff CC CC ω (fun z : ℍ => U ((γ : ℍ ≃ᵢ ℍ).symm (U.symm z)))
    exact hHol γ⁻¹
  refine ⟨conjugatedDeckIsometry U (γ : ℍ ≃ᵢ ℍ) (hHol γ) hi, ?_, ?_⟩
  · intro z
    change U ((γ : ℍ ≃ᵢ ℍ) (U.symm (U z))) = U ((γ : ℍ ≃ᵢ ℍ) z)
    rw [U.symm_apply_apply]
  · intro z
    exact (WPNativeQuadraticPullback.upper_expression_analytic _ (hHol γ) z).differentiableAt (by simp)

set_option maxHeartbeats 1000000 in
/-- For a regular reparametrization, the existing member covariance and smallness
identify the actual conjugated deck point map with a hyperbolic isometry. -/
theorem native_conjugatedDeck_isometry (G : Geometry) (x y : Fin 3 → ℝ) (hSB : S_B)
    (hsmall : T3NativeAnalyticInputsBoundEq.bound x y < 1) (U : ℍ ≃ₜ ℍ)
    (hU : ∀ z : ℍ, DifferentiableAt ℝ (upperExpression U) (z : ℂ))
    (hUi : ∀ z : ℍ, DifferentiableAt ℝ (upperExpression U.symm) (z : ℂ))
    (hμ : ∀ z : ℍ, antiPart (fderiv ℝ (upperExpression U) (z : ℂ)) =
      NativeMemberCoverBers.memberCoefficient G x y hSB (z : ℂ) *
        linearPart (fderiv ℝ (upperExpression U) (z : ℂ)))
    (γ : G.group) :
    ∃ g : ℍ ≃ᵢ ℍ, ∀ z : ℍ, g (U z) = U ((γ : ℍ ≃ᵢ ℍ) z) := by
  obtain ⟨g, hg, _⟩ :=
    native_conjugatedDeck_holomorphic_isometry G x y hSB hsmall U hU hUi hμ γ
  exact ⟨g, hg⟩

set_option maxHeartbeats 1000000 in
/-- Recognize the deck isometry for the actual normalized MRMT solution and
the chosen conformal chart of its image. The regularity of this specific
reparametrization in both directions and its pointwise equation are inputs. -/
theorem member_conjugatedDeck_isometry (G : Geometry) (x y : Fin 3 → ℝ) (hSB : S_B)
    (hsmall : T3NativeAnalyticInputsBoundEq.bound x y < 1) :
    let U := NativeMemberCoverBersChart.memberReparametrize G x y hSB hsmall
    (∀ z : ℍ, DifferentiableAt ℝ (upperExpression U) (z : ℂ)) →
    (∀ z : ℍ, DifferentiableAt ℝ (upperExpression U.symm) (z : ℂ)) →
    (∀ z : ℍ, antiPart (fderiv ℝ (upperExpression U) (z : ℂ)) =
      NativeMemberCoverBers.memberCoefficient G x y hSB (z : ℂ) *
        linearPart (fderiv ℝ (upperExpression U) (z : ℂ))) →
    ∀ γ : G.group, ∃ g : ℍ ≃ᵢ ℍ, ∀ z : ℍ, g (U z) = U ((γ : ℍ ≃ᵢ ℍ) z) := by
  dsimp only
  exact native_conjugatedDeck_isometry G x y hSB hsmall _

end Bolza.NativeMemberDeckRecognition
