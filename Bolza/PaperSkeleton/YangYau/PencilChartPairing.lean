/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.YangYau.ComplexAtlasMetric

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.YangYau.PencilChartPairing

open Bundle ComplexConjugate ComplexAtlasCharts
open scoped Manifold UpperHalfPlane
open ThinPartFermi (Plane)

local notation "P" => 𝓘(ℝ, Plane)

/-- A complex scalar in the upper half-plane chart contributes its squared
modulus times the squared height relative to the native metric. -/
theorem scalar_pairing (X : Model.Surface) (z : ℍ) (p : Plane)
    (hp : p ∈ (realChart X z).target) (c : ℂ) (u v : Plane) :
    (conj (c * Complex.equivRealProdCLM.symm u) *
      (c * Complex.equivRealProdCLM.symm v)).re =
    (Complex.normSq c * p.2 ^ 2) *
      @inner ℝ (TangentSpace P ((realChart X z).symm p : X.carrier)) _
        (mfderiv P P (realChart X z).symm p u)
        (mfderiv P P (realChart X z).symm p v) := by
  rw [ComplexAtlasMetric.installed_metric_in_chart X z p hp u v]
  have ht := chart_target_subset X z ((realChart_target X z p).mp hp)
  have he : (halfChart.symm (Complex.equivRealProdCLM.symm p) : ℂ) =
      Complex.equivRealProdCLM.symm p :=
    (halfChart_apply _).symm.trans (halfChart.right_inv ht)
  have h : p.2 ≠ 0 := by
    have hpos := (halfChart.symm (Complex.equivRealProdCLM.symm p)).im_pos
    change 0 < ((halfChart.symm (Complex.equivRealProdCLM.symm p) : ℂ)).im at hpos
    rw [he] at hpos
    simpa [Complex.equivRealProdCLM_symm_apply] using ne_of_gt hpos
  simp [Complex.equivRealProdCLM_symm_apply, Complex.normSq_apply]
  <;> field_simp
  <;> ring

/-- Surjectivity is needed only for the source chart. The pencil derivative
may vanish on the entire tangent space at a ramification point. -/
theorem tangent_pairing (X : Model.Surface) (z : ℍ) (p : Plane)
    (hp : p ∈ (realChart X z).target) (c : ℂ)
    (D : TangentSpace P ((realChart X z).symm p : X.carrier) → ℂ)
    (hs : Function.Surjective (mfderiv P P (realChart X z).symm p))
    (hd : ∀ u : Plane, D (mfderiv P P (realChart X z).symm p u) =
      c * Complex.equivRealProdCLM.symm u)
    (v w : TangentSpace P ((realChart X z).symm p : X.carrier)) :
    (conj (D v) * D w).re = (Complex.normSq c * p.2 ^ 2) * inner ℝ v w := by
  obtain ⟨u, rfl⟩ := hs v
  obtain ⟨t, rfl⟩ := hs w
  refine Eq.trans (congrArg₂ (fun a b : ℂ => (conj a * b).re) (hd u) (hd t)) ?_
  exact scalar_pairing X z p hp c u t

#print axioms scalar_pairing
#print axioms tangent_pairing

end Bolza.PaperSkeleton.YangYau.PencilChartPairing
