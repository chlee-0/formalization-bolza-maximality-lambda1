/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.SpectralTrace.EigenRegularityCoordinates
public import TauCeti.Analysis.Sobolev.W1p.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Calculus.Gradient

@[expose] public section

noncomputable section

namespace Bolza.SpectralTrace.EigenRegularitySobolev

open InnerProductSpace Laplacian MeasureTheory Set TopologicalSpace
open scoped Distributions Gradient InnerProductSpace
open EigenRegularityCoordinates

/-- Bundle the local weak gradient and change the compact-test equation from gradient to
Laplacian form. The hypotheses are the scalar and gradient data to transport through a chart. -/
theorem w1p_and_weak_of_gradient {Ω : Opens Plane} {e : ℝ} {u : Plane → ℝ} {d : Plane → Plane}
    (hu : MemLp u 2 (volume.restrict (Ω : Set Plane)))
    (hd : MemLp d 2 (volume.restrict (Ω : Set Plane)))
    (hD : TauCeti.HasWeakFDerivOn volume Ω u (fun x => innerSL ℝ (d x)))
    (he : ∀ φ : 𝓓(Ω, ℝ),
      (∫ x in (Ω : Set Plane), ⟪∇ (φ : Plane → ℝ) x, d x⟫_ℝ) =
        ∫ x in (Ω : Set Plane), (e / height x ^ 2) * u x * φ x) :
    ∃ v : TauCeti.W1p volume Ω 2,
      TauCeti.W1p.value v =ᵐ[volume.restrict (Ω : Set Plane)] u ∧ WeakEigenEquation Ω e u := by
  have hdLp : MemLp (fun x => innerSL ℝ (d x)) 2 (volume.restrict (Ω : Set Plane)) :=
    (innerSL ℝ (E := Plane)).comp_memLp' hd
  obtain ⟨v, hv, _⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hu hdLp hD
  refine ⟨v, hv, fun φ => ?_⟩
  have hl : (∫ x in (Ω : Set Plane), Δ (φ : Plane → ℝ) x * u x) =
      ∫ x, Δ (φ : Plane → ℝ) x * u x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [TauCeti.laplacian_of_notMem_tsupport (fun h => hx (φ.tsupport_subset h)), zero_mul]
  have hr : (∫ x in (Ω : Set Plane), ⟪∇ (φ : Plane → ℝ) x, d x⟫_ℝ) =
      ∫ x, ⟪∇ (φ : Plane → ℝ) x, d x⟫_ℝ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [TauCeti.gradient_of_notMem_tsupport (fun h => hx (φ.tsupport_subset h)), inner_zero_left]
  rw [hl, show (∫ x, Δ (φ : Plane → ℝ) x * u x) =
    -(∫ x, ⟪∇ (φ : Plane → ℝ) x, d x⟫_ℝ) from
      by simpa only [smul_eq_mul] using hD.integral_laplacian_smul_eq_neg_integral_inner φ,
    ← hr, he φ, ← integral_neg]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    simp only [potential, neg_div]
    ring

end Bolza.SpectralTrace.EigenRegularitySobolev
