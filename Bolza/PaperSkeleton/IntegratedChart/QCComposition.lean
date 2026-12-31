/-
Copyright (c) 2026 Will (Ziang) Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will (Ziang) Li
-/
import RiemannDynamics.QC.Equivalence
import RiemannDynamics.QC.Calculus.Composition

/-! Composition lemmas from `RiemannDynamics/Teichmuller/Foundations/Beltrami.lean`
at `afb723fcbf6c`, with imports restricted to the analytic-geometric equivalence
and composition of geometric quasiconformal maps. -/

set_option autoImplicit false

open RiemannDynamics

namespace Bolza.PaperSkeleton.IntegratedChart.QCComposition

/-- A quasiconformal map with Beltrami coefficient `b` is geometrically `b.K`-quasiconformal,
where `K = (1 + ‖μ‖∞) / (1 − ‖μ‖∞)` is the maximal dilatation. -/
private theorem isQCGeometric_K {f : ℂ → ℂ} {b : BeltramiCoeff}
    (hf : IsQCAnalytic f b) : IsQCGeometric f b.K := by
  have hm0 := b.normInf_nonneg
  have hm1 := b.normInf_lt_one
  have hK1 : 1 ≤ b.K := b.one_le_K
  have hden : (0 : ℝ) < 1 - b.normInf := by linarith
  have hKeq : b.K * (1 - b.normInf) = 1 + b.normInf := by
    rw [show b.K = (1 + b.normInf) / (1 - b.normInf) from rfl,
      div_mul_cancel₀ _ (ne_of_gt hden)]
  have hKpos : (0 : ℝ) < b.K + 1 := by linarith
  have hbnd : b.normInf ≤ (b.K - 1) / (b.K + 1) := by
    rw [le_div_iff₀ hKpos]
    nlinarith [hKeq]
  exact isQCGeometric_of_isQCAnalytic hK1 hbnd hf

/-- Composition of quasiconformal maps is quasiconformal, with a coefficient controlled by
the product of the maximal dilatations. -/
theorem exists_isQCAnalytic_comp {f g : ℂ → ℂ} {bf bg : BeltramiCoeff}
    (hf : IsQCAnalytic f bf) (hg : IsQCAnalytic g bg) :
    ∃ b : BeltramiCoeff, b.normInf ≤ (bf.K * bg.K - 1) / (bf.K * bg.K + 1) ∧
      IsQCAnalytic (f ∘ g) b := by
  have hfK := isQCGeometric_K hf
  have hgK := isQCGeometric_K hg
  have hcomp : IsQCGeometric (f ∘ g) (bf.K * bg.K) := hfK.comp hgK
  have hK1 : 1 ≤ bf.K * bg.K :=
    le_trans bf.one_le_K (le_mul_of_one_le_right (by linarith [bf.one_le_K]) bg.one_le_K)
  exact isQCAnalytic_of_isQCGeometric hK1 hcomp


end Bolza.PaperSkeleton.IntegratedChart.QCComposition

#print axioms Bolza.PaperSkeleton.IntegratedChart.QCComposition.exists_isQCAnalytic_comp
