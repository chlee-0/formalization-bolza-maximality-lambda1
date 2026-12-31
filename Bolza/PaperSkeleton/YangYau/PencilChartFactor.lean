/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.YangYau.PencilChartSurjective
import Bolza.PaperSkeleton.YangYau.PencilChartPairing

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.YangYau.PencilChartFactor

open Bundle ComplexConjugate ComplexAtlasCharts PencilChartPairing
open scoped Manifold UpperHalfPlane
open ThinPartFermi (Plane)

local notation "P" => 𝓘(ℝ, Plane)

/-- Choose the native factor pointwise. No continuity of the chart choices
or nonvanishing of the derivative is required. -/
theorem exists_factor (X : Model.Surface)
    (D : ∀ x : X.carrier, TangentSpace P x → ℂ)
    (h : ∀ (z : ℍ) (p : Plane), p ∈ (realChart X z).target →
      ∃ c : ℂ, ∀ u : Plane,
        D ((realChart X z).symm p) (mfderiv P P (realChart X z).symm p u) =
          c * Complex.equivRealProdCLM.symm u) :
    ∃ b : X.carrier → ℝ, ∀ (x : X.carrier) (v w : TangentSpace P x),
      (conj (D x v) * D x w).re = b x * inner ℝ v w := by
  have localFactor (x : X.carrier) : ∃ r : ℝ, ∀ v w : TangentSpace P x,
      (conj (D x v) * D x w).re = r * inner ℝ v w := by
    let z := ComplexAtlasCharts.representative X x
    have hx : x ∈ (realChart X z).source := by
      rw [realChart_source]
      simpa only [projection_representative] using chart_cover X (ComplexAtlasCharts.representative X x)
    let p := realChart X z x
    have hp : p ∈ (realChart X z).target := (realChart X z).map_source hx
    obtain ⟨c, hd⟩ := h z p hp
    have hs := PencilChartSurjective.inverse_surjective X z p hp
    refine ⟨Complex.normSq c * p.2 ^ 2, ?_⟩
    have ht := tangent_pairing X z p hp c (D _) hs hd
    rw [show (realChart X z).symm p = x from (realChart X z).left_inv hx] at ht
    exact ht
  choose b hb using localFactor
  exact ⟨b, hb⟩

#print axioms exists_factor

end Bolza.PaperSkeleton.YangYau.PencilChartFactor
