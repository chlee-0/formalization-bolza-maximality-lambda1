/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.QuarticBudgetMonotone

/-! The order split of the energy perturbation term `∑ P(fᵢ)` of the trace numerator
(algebraic level). Consumer: the term `∑ P(φᵢ + uᵢ)` of `TraceSplit.trace_split`.

Source: `P = Q₁ + Q₂ + Q₃ + R₄` (`K_ii = E_ν(fᵢ) = D₀(fᵢ) + P(fᵢ)`, `fᵢ = φᵢ + uᵢ`;
the second-order forms of Region II). `Q_k` is of order `k` in
the Beltrami coefficient; the correctors `uᵢ` are of order 1. `R₄ = R₄^lead + R_rest` with
`R₄^lead(f) = 8∫m²|f_z|²` (assembler `quartic_terms`). The lower-order cancellation and the
use of these mass and energy estimates to assemble the trace bound remain inputs of the
comparison; this module makes the energy part of that
assembly exact. The frame error is `aᵢ = φᵢ − φ̂ᵢ` (true minus trial frame).

`p_split`: for symmetric bilinear forms with `P = Q₁ + Q₂ + Q₃ + R₄^lead + R_rest`,

    ∑P(φᵢ + uᵢ) = O₁ + O₂ + O₃ + O₄,
    O₁ = ∑Q₁(φᵢ)                                              (first order),
    O₂ = ∑[Q₂(φᵢ) + 2Q₁(φᵢ, uᵢ)]                              (second order, Hylleraas),
    O₃ = ∑Q₃(φ̂ᵢ) + ∑[Q₃(φᵢ) − Q₃(φ̂ᵢ)] + ∑[2Q₂(φᵢ, uᵢ) + Q₁(uᵢ)]
         (cubic invariant of the trial, the trial-to-true F(2S³,0) term of ε₃′, the
          fixed-corrector cubic C_c),
    O₄ = ∑[Q₂(uᵢ) + 2Q₃(φ̂ᵢ, uᵢ) + R₄^lead(φ̂ᵢ)]   (the energy part of P₄)
         + 2∑Q₃(aᵢ, uᵢ)                (row 2)  + ∑[R₄^lead(φᵢ) − R₄^lead(φ̂ᵢ)]  (row 3)
         + 2∑R₄^lead(φᵢ, uᵢ)           (row 4)  + ∑R₄^lead(uᵢ)                  (row 5)
         + ∑R_rest(φᵢ + uᵢ)            (row 6)  + ∑Q₃(uᵢ)                       (row 10).

The order labels are the source's bookkeeping, not Lean facts. The row-theorem inputs match
these groups (`FormEnergyRows`, `FormRow3`): rows 2, 4 take `2∑Q(·,·)`, rows 5, 10 the
diagonal sums, row 6 `∑R_rest(φᵢ + uᵢ)`, row 3 the trial-to-true difference.
`p_split_raw` is the same identity without symmetry (cross terms `Q(x,y) + Q(y,x)`).

Not here: that the abstract forms are the actual surface forms, the first-order trace
cancellation `∑Q₁(φᵢ) = 0` and the Hylleraas identification of `O₂` with `3(τ^R X + α^R Y)`,
the cubic invariants `A`, `B`, the vanishing of the trial–corrector cubic pieces, the
raw-to-normalized rescaling of the P₄ part (row 9), the mass terms, and all numerical values. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Bolza.TracePSplit

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The split without symmetry: cross terms appear as `Q(x,y) + Q(y,x)`. -/
theorem p_split_raw (P Q1 Q2 Q3 Rl Rr : LinearMap.BilinForm ℝ V)
    (hP : P = Q1 + Q2 + Q3 + Rl + Rr) (φ φh u : Fin 3 → V) :
    ∑ i, P (φ i + u i) (φ i + u i) =
      (∑ i, Q1 (φ i) (φ i)) +
      (∑ i, (Q2 (φ i) (φ i) + (Q1 (φ i) (u i) + Q1 (u i) (φ i)))) +
      ((∑ i, Q3 (φh i) (φh i)) + (∑ i, (Q3 (φ i) (φ i) - Q3 (φh i) (φh i))) +
        (∑ i, ((Q2 (φ i) (u i) + Q2 (u i) (φ i)) + Q1 (u i) (u i)))) +
      ((∑ i, (Q2 (u i) (u i) + (Q3 (φh i) (u i) + Q3 (u i) (φh i)) + Rl (φh i) (φh i))) +
        (∑ i, (Q3 (φ i - φh i) (u i) + Q3 (u i) (φ i - φh i))) +
        (∑ i, (Rl (φ i) (φ i) - Rl (φh i) (φh i))) +
        (∑ i, (Rl (φ i) (u i) + Rl (u i) (φ i))) +
        (∑ i, Rl (u i) (u i)) +
        (∑ i, Rr (φ i + u i) (φ i + u i)) +
        (∑ i, Q3 (u i) (u i))) := by
  subst hP
  simp only [Fin.sum_univ_three, LinearMap.add_apply, map_add, map_sub, LinearMap.sub_apply]
  ring

theorem cross (Q : LinearMap.BilinForm ℝ V) (hs : ∀ x y, Q x y = Q y x) (x y : V) :
    Q x y + Q y x = 2 * Q x y := by
  rw [hs y x]; ring

/-- The order split of `∑ P(φᵢ + uᵢ)` for symmetric forms. -/
theorem p_split (P Q1 Q2 Q3 Rl Rr : LinearMap.BilinForm ℝ V)
    (hP : P = Q1 + Q2 + Q3 + Rl + Rr)
    (h1 : ∀ x y, Q1 x y = Q1 y x) (h2 : ∀ x y, Q2 x y = Q2 y x)
    (h3 : ∀ x y, Q3 x y = Q3 y x) (hl : ∀ x y, Rl x y = Rl y x) (φ φh u : Fin 3 → V) :
    ∑ i, P (φ i + u i) (φ i + u i) =
      (∑ i, Q1 (φ i) (φ i)) +
      (∑ i, (Q2 (φ i) (φ i) + 2 * Q1 (φ i) (u i))) +
      ((∑ i, Q3 (φh i) (φh i)) + (∑ i, (Q3 (φ i) (φ i) - Q3 (φh i) (φh i))) +
        (∑ i, (2 * Q2 (φ i) (u i) + Q1 (u i) (u i)))) +
      ((∑ i, (Q2 (u i) (u i) + 2 * Q3 (φh i) (u i) + Rl (φh i) (φh i))) +
        2 * (∑ i, Q3 (φ i - φh i) (u i)) +
        (∑ i, (Rl (φ i) (φ i) - Rl (φh i) (φh i))) +
        2 * (∑ i, Rl (φ i) (u i)) +
        (∑ i, Rl (u i) (u i)) +
        (∑ i, Rr (φ i + u i) (φ i + u i)) +
        (∑ i, Q3 (u i) (u i))) := by
  rw [p_split_raw P Q1 Q2 Q3 Rl Rr hP φ φh u]
  simp only [cross Q1 h1, cross Q2 h2, cross Q3 h3, cross Rl hl, Finset.mul_sum]

end Bolza.TracePSplit

run_cmd do
  for n in [``Bolza.TracePSplit.p_split_raw, ``Bolza.TracePSplit.cross,
      ``Bolza.TracePSplit.p_split] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

#print axioms Bolza.TracePSplit.p_split_raw
#print axioms Bolza.TracePSplit.cross
#print axioms Bolza.TracePSplit.p_split
