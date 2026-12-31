/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.ThinPartVertexLegendreBrackets

/-! Sharp weight bounds for the exact Legendre nodes used by the KY rule. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYLegendreWeightEnclosures

open Set Polynomial
open ThinPartVertexLegendreOrthogonality (ordinary)
open ThinPartVertexLegendreBrackets (denominator_bounds sign_root)
open ThinPartVertexLegendreQuadrature (weight root_exhaustive)
open ThinPartVertexLegendreRoots (nodes nodes_injective nodes_root)
open ThinPartVertexLegendreWeights (derivativeWeight integral_weight_eq)

/-- Keep both sides of the bound on the factor `1 - r ^ 2`. -/
theorem root_weight_interval (n : ℕ) (a b R L U m r : ℝ)
    (hR : 0 ≤ R ∧ R < 1) (hL : 0 < L) (ha : -R ≤ a) (hb : b ≤ R)
    (hd : ∀ t ∈ Icc a b, L ≤ |(ordinary n).derivative.eval t| ∧
      |(ordinary n).derivative.eval t| ≤ U)
    (hr : r ∈ Icc a b) (hm : m ≤ r ^ 2) (hm₁ : m < 1) :
    derivativeWeight n r ∈ Icc (2 / ((1 - m) * U ^ 2)) (2 / ((1 - R ^ 2) * L ^ 2)) := by
  obtain ⟨hpos, hBounds⟩ := denominator_bounds n a b R L U hR hL ha hb hd
  obtain ⟨hLower, _⟩ := hBounds r hr
  have hDen := hpos.trans_le hLower
  have hdU := (hd r hr).2
  have hs : ((ordinary n).derivative.eval r) ^ 2 ≤ U ^ 2 := by
    rw [← sq_abs ((ordinary n).derivative.eval r)]
    exact pow_le_pow_left₀ (abs_nonneg _) hdU 2
  have hUpper : (1 - r ^ 2) * ((ordinary n).derivative.eval r) ^ 2 ≤ (1 - m) * U ^ 2 :=
    mul_le_mul (by linarith) hs (sq_nonneg _) (by linarith)
  have hUpperPos := hDen.trans_le hUpper
  unfold derivativeWeight
  constructor
  · exact (div_le_div_iff₀ hUpperPos hDen).mpr (by linarith)
  · exact (div_le_div_iff₀ hDen hpos).mpr (by linarith)

/-- A sign bracket encloses a node of the exact rule. The indicated
weight is the actual integral of its Lagrange basis polynomial. -/
theorem rule_node_weight_of_bracket (n : ℕ) (hn : 0 < n) (a b R L U m wl wh : ℝ)
    (hab : a < b) (hs : (ordinary n).eval a * (ordinary n).eval b < 0)
    (hR : 0 ≤ R ∧ R < 1) (hL : 0 < L) (ha : -R ≤ a) (hb : b ≤ R)
    (hd : ∀ t ∈ Icc a b, L ≤ |(ordinary n).derivative.eval t| ∧
      |(ordinary n).derivative.eval t| ≤ U)
    (hm : ∀ t ∈ Icc a b, m ≤ t ^ 2) (hm₁ : m < 1)
    (hlo : wl ≤ 2 / ((1 - m) * U ^ 2)) (hhi : 2 / ((1 - R ^ 2) * L ^ 2) ≤ wh) :
    ∃ i : Fin n, nodes n i ∈ Ioo a b ∧ weight n (nodes n) i ∈ Icc wl wh := by
  obtain ⟨r, hr, hz⟩ := sign_root (ordinary n) a b hab hs
  obtain ⟨i, hi⟩ := root_exhaustive n (nodes n) (nodes_injective n) (nodes_root n) r hz
  have hr' : r ∈ Icc a b := ⟨hr.1.le, hr.2.le⟩
  have hw := root_weight_interval n a b R L U m r hR hL ha hb hd hr' (hm r hr') hm₁
  refine ⟨i, hi.symm ▸ hr, ?_⟩
  rw [integral_weight_eq n hn (nodes n) (nodes_injective n) (nodes_root n), hi]
  exact ⟨hlo.trans hw.1, hw.2.trans hhi⟩

end Bolza.KYBall.KYLegendreWeightEnclosures

#print axioms Bolza.KYBall.KYLegendreWeightEnclosures.root_weight_interval
#print axioms Bolza.KYBall.KYLegendreWeightEnclosures.rule_node_weight_of_bracket
