/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TestForms

@[expose] public section
noncomputable section
namespace Bolza.TestForms
variable {U V n : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [AddCommGroup V] [Module ℝ V] [Fintype n] [DecidableEq n] [Nonempty n]
  (b : OrthonormalBasis n ℝ U) (Tc Tk : U →ₗ[ℝ] V)

/-- Connect the uniform scalar mechanism to the actual cone and corrected-triple
trial functions. Spectral, expansion and remainder inputs stay explicit; negative
deficits, positive masses and Rayleigh witnesses are conclusions. -/
theorem two_region_form_witness
    (K Gc Gk L H₂ H₃ H₄ : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (Λ : ℝ)
    (hΛ : 0 < Λ) (hK : ∀ v, 0 ≤ K v v)
    {t X Y η κ a m n₀ d A B C e₂ e₃ W R : ℝ}
    (ht : 0 < t) (htR : t ≤ R) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hunit : X ^ 2 + Y ^ 2 = 1) (hη : 0 ≤ η) (hκ : 0 < κ)
    (hκbound : κ ^ 2 * (1 + η ^ 2) ≤ η ^ 2)
    (ha : 0 ≤ a) (hn : 0 ≤ n₀) (hd : 0 < d)
    (hmargin : d * (1 + η ^ 2) ≤ m - n₀ * η ^ 2)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (he₃ : 0 ≤ e₃) (hW : 0 ≤ W)
    (hconeRadius : A * R + B * R ^ 2 + C * R ^ 3 < a * κ)
    (hkernelRadius : e₂ + e₃ * R + W * R ^ 2 < d)
    (hL : ∀ v w, L v w = L w v)
    (hsmall : ∃ i, (matrix_isHermitian b Tc L hL).eigenvalues i ≤ -(a * Y * t))
    (hdecomp : (K - Λ • Gc).compl₁₂ Tc Tc = (L + H₂ + H₃ + H₄).compl₁₂ Tc Tc)
    (h₂ : ∀ u, ‖u‖ = 1 → H₂ (Tc u) (Tc u) ≤ A * t ^ 2)
    (h₃ : ∀ u, ‖u‖ = 1 → H₃ (Tc u) (Tc u) ≤ B * t ^ 3)
    (h₄ : ∀ u, ‖u‖ = 1 → H₄ (Tc u) (Tc u) ≤ C * t ^ 4)
    (htrace : Y < η * X → (matrix b Tk K - Λ • matrix b Tk Gk).trace ≤
      (-m * X ^ 2 + n₀ * Y ^ 2 + e₂) * t ^ 2 + e₃ * t ^ 3 + W * t ^ 4) :
    (∃ u : U, ‖u‖ = 1 ∧ 0 < Gc (Tc u) (Tc u) ∧ K (Tc u) (Tc u) / Gc (Tc u) (Tc u) < Λ) ∨
      (∃ i : n, 0 < Gk (Tk (b i)) (Tk (b i)) ∧
        K (Tk (b i)) (Tk (b i)) / Gk (Tk (b i)) (Tk (b i)) < Λ) := by
  obtain ⟨u, hu, hcone⟩ := cone_form_deficit b Tc K Gc L H₂ H₃ H₄ Λ
    (a * Y * t) (A * t ^ 2) (B * t ^ 3) (C * t ^ 4) hL hsmall hdecomp h₂ h₃ h₄
  have hc : η * X ≤ Y → K (Tc u) (Tc u) - Λ * Gc (Tc u) (Tc u) ≤
      -a * Y * t + A * t ^ 2 + B * t ^ 3 + C * t ^ 4 := by
    intro _
    nlinarith only [hcone]
  obtain hc | hk := UniformDecrease.two_region ht htR hX hY hunit hη hκ hκbound
    ha hn hd hmargin hA hB hC he₃ hW hconeRadius hkernelRadius hc htrace
  · exact Or.inl ⟨u, hu, UniformDecrease.rayleigh_of_deficit_neg (hK _) hΛ hc.2⟩
  · exact Or.inr (trace_form_witness b Tk K Gk Λ hΛ hK hk.2)

end Bolza.TestForms
