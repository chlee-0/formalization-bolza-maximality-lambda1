/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.ThetaChart.QCNativeCoefficient
import Bolza.WPNativeHarmonicDescent

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.ThetaChart.QCReflectedQuadratic

open WPNativeBolzaEvaluation WPNativeReflectedBanach
open WPNativeReflectedHarmonic (Lower)
open WPNativeReflectedDeckAction (deckEquiv mirrorDerivative lowerTopology mirrorLower)
open WPNativeReflectedCoverCoefficient (coefficient coefficient_apply)
open scoped UpperHalfPlane ComplexConjugate ENNReal

attribute [local instance] lowerTopology

/-- A holomorphic deck-covariant lower-half-plane quadratic with a weighted
bound supplies the native harmonic field and its preferred coefficient. -/
theorem exists_coverCoefficient (G : Geometry) (hS : S_B)
    (φ : ℂ → ℂ) (hφ : DifferentiableOn ℂ φ {v : ℂ | v.im < 0})
    (hDeck : ∀ (g : G.group) (v : Lower),
      φ (deckEquiv (g : ℍ ≃ᵢ ℍ) v).val * mirrorDerivative (g : ℍ ≃ᵢ ℍ) v ^ 2 = φ v.val)
    (b : ℝ) (hb : ∀ v : Lower, v.val.im ^ 2 * ‖φ v.val‖ ≤ b) :
    ∃ F : WPNativeBeltramiComplex.fields G.rho,
      (∀ z : ℍ, QCNativeCoefficient.coverCoefficient G hS F z =
        (-2 : ℂ) * ((z.im ^ 2 : ℝ) : ℂ) * φ (conj (z : ℂ))) ∧
      ∀ z : ℍ, ‖QCNativeCoefficient.coverCoefficient G hS F z‖ ≤ 2 * b := by
  let ψ : Lower → ℂ := fun v => φ v.val
  have hψ : Continuous ψ :=
    continuousOn_iff_continuous_domRestrict.mp hφ.continuousOn
  let Q := weightedBCF ψ hψ b hb
  have hRecovery (v : Lower) : recoverLinear Q v.val = φ v.val :=
    recover_weightedBCF ψ hψ b hb v
  have hQ : Q ∈ reflectedSpace G.group := by
    apply (mem_reflectedSpace G.group Q).mpr
    refine ⟨hφ.congr (fun v hv => hRecovery ⟨v, hv⟩), ?_⟩
    intro g v
    rw [hRecovery, hRecovery]
    exact hDeck g v
  let F := WPNativeHarmonicDescent.admit G.projection G.localDiffeo G.group
    G.quotient G.projection_eq MeasurableFrame.canonicalCover G.rho G.compatible G.positive
    G.metric G.assembled G.pullback G.signBase G.signPositive ⟨Q, hQ⟩
  have hCoefficient (z : ℍ) : QCNativeCoefficient.coverCoefficient G hS F z =
      (-2 : ℂ) * ((z.im ^ 2 : ℝ) : ℂ) * φ (conj (z : ℂ)) := by
    have h := WPNativeHarmonicDescent.coefficient_admit MeasurableFrame.canonicalCover
      G.rho G.compatible G.positive G.measurable G.metric G.assembled G.group G.disjoint
      G.analytic G.projection G.quotient G.projection_eq G.localDiffeo G.pullback systole
      systole_pos (c1_systole_lower hS G) G.signBase G.signPositive ⟨Q, hQ⟩ z
    change QCNativeCoefficient.coverCoefficient G hS F z =
      coefficient G.group ⟨Q, hQ⟩ z at h
    calc
      QCNativeCoefficient.coverCoefficient G hS F z =
          (-2 : ℂ) * Q (mirrorLower z) := h.trans (coefficient_apply G.group ⟨Q, hQ⟩ z)
      _ = _ := by
        change (-2 : ℂ) * weightedBCF ψ hψ b hb (mirrorLower z) = _
        rw [weightedBCF_apply]
        simp only [ψ, mirrorLower, Complex.conj_im, UpperHalfPlane.coe_im, neg_sq, mul_assoc]
  refine ⟨F, hCoefficient, fun z => ?_⟩
  rw [hCoefficient, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  simpa only [mirrorLower, Complex.conj_im, UpperHalfPlane.coe_im, neg_sq] using hb (mirrorLower z)

set_option pp.fullNames true in
#print axioms exists_coverCoefficient

end Bolza.PaperSkeleton.ThetaChart.QCReflectedQuadratic
