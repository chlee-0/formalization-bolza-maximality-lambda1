/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.EigenMaximumFrame
import Bolza.KYBall.NativeEigenMaximum

noncomputable section

namespace Bolza.KYBall.NativeEigenFrame

open GluedCurve MeasureTheory
open WPNativeBolzaEvaluation (Geometry)
open BolzaSpectralInput (nativeVolume eigenspace)
open scoped BigOperators

private theorem combination_ae {G : Geometry} {φ : Fin 3 → Lp ℝ 2 (nativeVolume G)}
    {Φ : Fin 3 → Space → ℝ} (hΦ : ∀ i, Φ i =ᵐ[nativeVolume G] (φ i : Space → ℝ))
    (c : Fin 3 → ℝ) :
    (fun p => ∑ i, c i * Φ i p) =ᵐ[nativeVolume G]
      ((∑ i, c i • φ i : Lp ℝ 2 (nativeVolume G)) : Space → ℝ) := by
  rw [Fin.sum_univ_three]
  filter_upwards [hΦ 0, hΦ 1, hΦ 2, Lp.coeFn_smul (c 0) (φ 0),
    Lp.coeFn_smul (c 1) (φ 1), Lp.coeFn_smul (c 2) (φ 2),
    Lp.coeFn_add (c 0 • φ 0) (c 1 • φ 1),
    Lp.coeFn_add (c 0 • φ 0 + c 1 • φ 1) (c 2 • φ 2)] with p h0 h1 h2 hs0 hs1 hs2 ha01 ha012
  simp only [Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at *
  rw [ha012, ha01, hs0, hs1, hs2, h0, h1, h2]

private theorem combination_bound (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint)
    (hodd : NativeEigenMaximum.AntipodalOddOnFirst G A)
    {φ : Fin 3 → Lp ℝ 2 (nativeVolume G)} (hφ : Orthonormal ℝ φ)
    (hE : ∀ i, φ i ∈ eigenspace G A)
    {Φ : Fin 3 → Space → ℝ} (hcΦ : ∀ i, Continuous (Φ i))
    (hΦ : ∀ i, Φ i =ᵐ[nativeVolume G] (φ i : Space → ℝ))
    {c : Fin 3 → ℝ} (hc : ∑ i, c i ^ 2 = 1) (p : Space) :
    Real.pi * (∑ i, c i * Φ i p)^2 / 3 ≤ 1 / 2 := by
  let v := ∑ i, c i • φ i
  have hV : v ∈ eigenspace G A :=
    (eigenspace G A).sum_mem (fun i _ => (eigenspace G A).smul_mem (c i) (hE i))
  have hunit : ‖v‖ = 1 := EigenMaximumFrame.unit_combination hφ hc
  obtain ⟨u, hu, huAE, _, _, _, hbound⟩ :=
    NativeEigenMaximum.exists_maximum G A hodd hV hunit
  have hg : Continuous (fun p => ∑ i, c i * Φ i p) := by
    simp only [Fin.sum_univ_three]
    exact (((hcΦ 0).const_mul (c 0)).add ((hcΦ 1).const_mul (c 1))).add
      ((hcΦ 2).const_mul (c 2))
  have he := FirstEigenRepresentative.eq_of_ae_eq G hg hu
    ((combination_ae hΦ c).trans huAE.symm)
  rw [show (∑ i, c i * Φ i p) = u p from congrFun he p]
  exact hbound p

/-- The smooth representatives of an orthonormal first eigenframe have the KY pointwise bound. -/
theorem frame_bound (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint)
    (hodd : NativeEigenMaximum.AntipodalOddOnFirst G A)
    {φ : Fin 3 → Lp ℝ 2 (nativeVolume G)} (hφ : Orthonormal ℝ φ)
    (hE : ∀ i, φ i ∈ eigenspace G A) :
    ∃ Φ : Fin 3 → Space → ℝ,
      (∀ i, Continuous (Φ i)) ∧
      (∀ i, Φ i =ᵐ[nativeVolume G] (φ i : Space → ℝ)) ∧
      ∀ p, (∑ i, Φ i p ^ 2) ≤ 3 / (2 * Real.pi) ∧ (∑ i, Φ i p ^ 2) < 1 / 2 := by
  have h (i : Fin 3) := FirstEigenRepresentative.exists_representative G A (hE i)
  let Φ := fun i => (h i).choose
  have hcΦ (i : Fin 3) : Continuous (Φ i) := (h i).choose_spec.1
  have hΦ (i : Fin 3) : Φ i =ᵐ[nativeVolume G] (φ i : Space → ℝ) := (h i).choose_spec.2.1
  exact ⟨Φ, hcΦ, hΦ, fun p => EigenMaximumFrame.sum_sq_le
    (fun _ hc => combination_bound G A hodd hφ hE hcΦ hΦ hc p)⟩

end Bolza.KYBall.NativeEigenFrame
