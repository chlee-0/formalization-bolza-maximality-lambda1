/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.SmoothHyperbolicDeck
import Bolza.ThinPartNativeClassification

open Bundle Function Manifold
open scoped ContDiff Manifold MatrixGroups UpperHalfPlane

namespace Bolza.PaperSkeleton.SmoothHyperbolicOrientation

open ThinPartFermi (Plane lift inverse inverse_right)
open ThinPartFermiCovering (lift_analytic liftTangent)
open ThinPartNativeClassification (fermiMap fermiMap_analytic positive_classification)
open ThinPartSourceOrientation (TangentPair formEvaluation pairAlong constant_section
  coefficient coefficient_same_sign pulledForm alternating_formula jacobian)

noncomputable section

local notation "P" => 𝓘(ℝ, Plane)
local notation "C" => 𝓘(ℝ, ℂ)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold P ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace P x)]
    (pr : ℍ → M) (cov : IsCoveringMap pr) (surj : Function.Surjective pr)
    (hpr : TauCeti.IsLocalRiemannianIsometry C P pr)

private theorem coefficient_ne_zero_of_surjective (f : Plane → M)
    (Ω : ∀ x : M, TangentSpace P x →ₗ[ℝ] TangentSpace P x →ₗ[ℝ] ℝ)
    (ha : ∀ x v, Ω x v v = 0) (hn : ∀ x, Ω x ≠ 0)
    (p : Plane) (hs : Surjective (mfderiv P P f p)) : coefficient f Ω p ≠ 0 := by
  intro hzero
  apply hn (f p)
  ext v w
  obtain ⟨a, rfl⟩ := hs v
  obtain ⟨b, rfl⟩ := hs w
  have h := alternating_formula (pulledForm f Ω p) (fun u => ha (f p) (mfderiv P P f p u)) a b
  change pulledForm f Ω p (1, 0) (0, 1) = 0 at hzero
  rw [hzero, mul_zero] at h
  exact h

private theorem jacobian_pos_of_comp_eq (f : Plane → M) (hf : ContMDiff P P ∞ f)
    (d : Plane → Plane) (hd : ContDiff ℝ ω d) (he : f ∘ d = f)
    (hs : ∀ p, Surjective (mfderiv P P f p))
    (Ω : ∀ x : M, TangentSpace P x →ₗ[ℝ] TangentSpace P x →ₗ[ℝ] ℝ)
    (hc : Continuous (formEvaluation Ω)) (ha : ∀ x v, Ω x v v = 0) (hn : ∀ x, Ω x ≠ 0)
    (p : Plane) : 0 < jacobian d p := by
  have hdiff (p v : Plane) :
      mfderiv P P f (d p) (fderiv ℝ d p v) = mfderiv P P f p v := by
    have h := congrArg (fun F : Plane → M => mfderiv P P F p v) he
    have hcomp := mfderiv_comp_apply p (hf.mdifferentiable (by simp) (d p))
      (hd.contMDiff.mdifferentiable (by simp) p) v
    rw [mfderiv_eq_fderiv] at hcomp
    exact hcomp.symm.trans h
  have hcont : Continuous (coefficient f Ω) := by
    have hv := (hf.continuous_tangentMap (by simp)).comp (constant_section (1, 0))
    have hw := (hf.continuous_tangentMap (by simp)).comp (constant_section (0, 1))
    have hpair : Continuous (pairAlong f (1, 0) (0, 1)) :=
      (hv.prodMk hw).subtype_mk _
    exact hc.comp hpair
  have hsign (p : Plane) : 0 < coefficient f Ω p * coefficient f Ω (d p) :=
    coefficient_same_sign (coefficient f Ω) hcont
      (fun q => coefficient_ne_zero_of_surjective f Ω ha hn q (hs q)) p (d p)
  have hdet (p : Plane) : coefficient f Ω (d p) * jacobian d p = coefficient f Ω p := by
    have h := alternating_formula (pulledForm f Ω (d p))
      (fun u => ha (f (d p)) (mfderiv P P f (d p) u))
      (fderiv ℝ d p (1, 0)) (fderiv ℝ d p (0, 1))
    change Ω (f (d p)) (mfderiv P P f (d p) (fderiv ℝ d p (1, 0)))
      (mfderiv P P f (d p) (fderiv ℝ d p (0, 1))) =
        jacobian d p * coefficient f Ω (d p) at h
    rw [hdiff, hdiff, show f (d p) = f p from congrFun he p] at h
    exact (mul_comm _ _).trans h.symm
  have h := hsign p
  rw [← hdet p] at h
  have h' : 0 < (coefficient f Ω (d p))^2 * jacobian d p := by
    rw [pow_two, mul_assoc, mul_comm (coefficient f Ω (d p)) (jacobian d p), ← mul_assoc]
    exact h
  exact (mul_pos_iff.mp h').resolve_right
    (fun H => (not_lt_of_ge (sq_nonneg _)) H.1) |>.2

/-- A continuous nowhere-zero alternating form on the original surface forces
every native deck isometry to preserve orientation. -/
theorem nativeGroup_orientation
    (Ω : ∀ x : M, TangentSpace P x →ₗ[ℝ] TangentSpace P x →ₗ[ℝ] ℝ)
    (hc : Continuous (formEvaluation Ω)) (ha : ∀ x v, Ω x v v = 0) (hn : ∀ x, Ω x ≠ 0)
    (g : SmoothHyperbolicDeck.nativeGroup pr cov surj hpr) :
    ∃ a : SL(2, ℝ), ThinPartUniformizingAction.nativeSL2 a = (g : ℍ ≃ᵢ ℍ) := by
  let f : Plane → M := pr ∘ lift 1
  let d : Plane → Plane := fermiMap g
  have hfg : ∀ z : ℍ, pr ((g : ℍ ≃ᵢ ℍ) z) = pr z := by
    rcases g with ⟨_, ⟨k, rfl⟩⟩
    exact deck.proj_smul k
  have he : f ∘ d = f := by
    funext p
    change pr (lift 1 (inverse 1 ((g : ℍ ≃ᵢ ℍ) (lift 1 p)))) = pr (lift 1 p)
    rw [inverse_right 1 (by norm_num)]
    exact hfg _
  have hl : ContMDiff P C ∞ (lift 1) := (lift_analytic 1).of_le (by simp)
  have hf : ContMDiff P P ∞ f := hpr.contMDiff.comp hl
  have hs (p : Plane) : Function.Surjective (mfderiv P P f p) := by
    rw [mfderiv_comp p (hpr.mdifferentiableAt (lift 1 p)) (hl.mdifferentiable (by simp) p)]
    exact (hpr.isInvertible_mfderiv (lift 1 p)).surjective.comp (liftTangent 1 p).surjective
  exact positive_classification g (0, 0)
    (jacobian_pos_of_comp_eq f hf d (fermiMap_analytic g) he hs Ω hc ha hn (0, 0))

end
end Bolza.PaperSkeleton.SmoothHyperbolicOrientation

#print axioms Bolza.PaperSkeleton.SmoothHyperbolicOrientation.nativeGroup_orientation
