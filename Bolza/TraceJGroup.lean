/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.TraceSplit

/-! The direct mass grouping of the trace numerator (algebraic level).

Region II argument: with `F = ∑(φ+u)²` (true frame),
`H = ∑(φ̂+u)²` (trial frame), `J_ψ = ∫ w H ψ` and `w = 1 − m`, combine the three direct mass
terms BEFORE any frame-error estimate:

    m F − 2ψ(F − H) − 2 w H ψ = (m − 2ψ) F + 2 m ψ H.

Form level: `Mm = ∫m··`, `Mψ = ∫ψ··`, `Mmψ = ∫mψ··`; `J_ψ = ∫ wHψ` with `w = 1 − m` is the
hypothesis `hJ : Jψ = ∑(Mψ(f̂ᵢ) − Mmψ(f̂ᵢ))` (multiplication by w is `x − m x`, as in
`FormSchurMean`).

* `j_group` (no symmetry): `λ∑Mm(fᵢ) − 2λ∑(Mψ(fᵢ) − Mψ(f̂ᵢ)) − 2λJψ
  = λ∑(Mm − 2Mψ)(fᵢ) + 2λ∑Mmψ(f̂ᵢ)`.
* `group_split` (symmetric forms): the grouped terms on the frames:
  `∑(Mm−2Mψ)(φᵢ)` (true second-order M₂ slot), `2∑(Mm−2Mψ)(φᵢ,uᵢ)` (true order-three mass cross
  term), `∑(Mm−2Mψ)(uᵢ)`, and the trial weight `2∑Mmψ(φ̂ᵢ) + 4∑Mmψ(φ̂ᵢ,uᵢ) + 2∑Mmψ(uᵢ)`.
* `trace_grouped`: `TraceSplit.trace_split` with the three direct mass terms replaced by the
  grouped form. No `(W − Ŵ)mψ` frame-error term appears.

The order labels are bookkeeping. Not here: the vanishing of the true mixed cubic and of the
polarized `Q₂(φ,u)` trace (invariance argument), the routing of `∑(Mm−2Mψ)(φᵢ)` into the
Hylleraas comparison and of the trial weight into rows 1, 7–9, 11, 12, that the forms are the
actual surface integrals (with `w = 1 − m`), and all numerical values. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Bolza.TraceJGroup

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The direct mass grouping (no symmetry needed). -/
theorem j_group (Mm Mψ Mmψ : LinearMap.BilinForm ℝ V) (lam Jψ : ℝ) (φ φh u : Fin 3 → V)
    (hJ : Jψ = ∑ i, (Mψ (φh i + u i) (φh i + u i) - Mmψ (φh i + u i) (φh i + u i))) :
    lam * (∑ i, Mm (φ i + u i) (φ i + u i)) -
        2 * lam * (∑ i, (Mψ (φ i + u i) (φ i + u i) - Mψ (φh i + u i) (φh i + u i))) -
        2 * lam * Jψ =
      lam * (∑ i, (Mm (φ i + u i) (φ i + u i) - 2 * Mψ (φ i + u i) (φ i + u i))) +
        2 * lam * (∑ i, Mmψ (φh i + u i) (φh i + u i)) := by
  rw [hJ]
  simp only [Fin.sum_univ_three]
  ring

theorem point_split (B : LinearMap.BilinForm ℝ V) (hs : ∀ x y, B x y = B y x) (x u : V) :
    B (x + u) (x + u) = B x x + 2 * B x u + B u u := by
  have h := hs u x
  simp only [map_add, LinearMap.add_apply]
  linear_combination h

/-- The grouped terms on the true and trial frames (symmetric forms). -/
theorem group_split (Mm Mψ Mmψ : LinearMap.BilinForm ℝ V) (hm : ∀ x y, Mm x y = Mm y x)
    (hψ : ∀ x y, Mψ x y = Mψ y x) (hmψ : ∀ x y, Mmψ x y = Mmψ y x) (lam : ℝ)
    (φ φh u : Fin 3 → V) :
    lam * (∑ i, (Mm (φ i + u i) (φ i + u i) - 2 * Mψ (φ i + u i) (φ i + u i))) +
        2 * lam * (∑ i, Mmψ (φh i + u i) (φh i + u i)) =
      lam * (∑ i, (Mm (φ i) (φ i) - 2 * Mψ (φ i) (φ i))) +
        2 * lam * (∑ i, (Mm (φ i) (u i) - 2 * Mψ (φ i) (u i))) +
        lam * (∑ i, (Mm (u i) (u i) - 2 * Mψ (u i) (u i))) +
        (2 * lam * (∑ i, Mmψ (φh i) (φh i)) + 4 * lam * (∑ i, Mmψ (φh i) (u i)) +
          2 * lam * (∑ i, Mmψ (u i) (u i))) := by
  simp only [Fin.sum_univ_three]
  rw [point_split Mm hm (φ 0) (u 0), point_split Mm hm (φ 1) (u 1),
    point_split Mm hm (φ 2) (u 2), point_split Mψ hψ (φ 0) (u 0),
    point_split Mψ hψ (φ 1) (u 1), point_split Mψ hψ (φ 2) (u 2),
    point_split Mmψ hmψ (φh 0) (u 0), point_split Mmψ hmψ (φh 1) (u 1),
    point_split Mmψ hmψ (φh 2) (u 2)]
  ring

/-- `TraceSplit.trace_split` with the three direct mass terms grouped. -/
theorem trace_grouped (D0 P M Mm Mψ Mg Mmψ : LinearMap.BilinForm ℝ V) (lam : ℝ)
    (φ φh u : Fin 3 → V) (one : V) (hD0 : ∀ x y, D0 x y = D0 y x) (hM : ∀ x y, M x y = M y x)
    (hMg : ∀ x y, Mg x y = Mg y x) (heig : ∀ i v, D0 (φ i) v = lam * M (φ i) v)
    (hnorm : ∀ i, M (φ i) (φ i) = 1) (horth : ∀ i, M (φ i) (u i) = 0)
    (Jψ Bψχ E : ℝ) (hNK : ∑ i, (Mψ + Mg) (φh i + u i) (φh i + u i) = Jψ - Bψχ + E)
    (hJ : Jψ = ∑ i, (Mψ (φh i + u i) (φh i + u i) - Mmψ (φh i + u i) (φh i + u i))) :
    (∑ i, (D0 (φ i + u i) (φ i + u i) + P (φ i + u i) (φ i + u i))) -
        lam * ((∑ i, (M (φ i + u i) (φ i + u i) - Mm (φ i + u i) (φ i + u i) +
            2 * (Mψ + Mg) (φ i + u i) (φ i + u i))) -
          ∑ i, (M one (φ i + u i) - Mm one (φ i + u i) + 2 * (Mψ + Mg) one (φ i + u i)) ^ 2 /
            (M one one - Mm one one + 2 * (Mψ + Mg) one one)) =
      (∑ i, (D0 (u i) (u i) - lam * M (u i) (u i))) + (∑ i, P (φ i + u i) (φ i + u i)) +
        lam * (∑ i, (Mm (φ i + u i) (φ i + u i) - 2 * Mψ (φ i + u i) (φ i + u i))) +
        2 * lam * (∑ i, Mmψ (φh i + u i) (φh i + u i)) +
        2 * lam * Bψχ - 2 * lam * E -
        2 * lam * ∑ i, Mg (φ i - φh i) (φ i - φh i) -
        4 * lam * ∑ i, Mg (φ i - φh i) (φh i) - 4 * lam * ∑ i, Mg (φ i - φh i) (u i) +
        lam * ∑ i, (M one (φ i + u i) - Mm one (φ i + u i) + 2 * (Mψ + Mg) one (φ i + u i)) ^ 2 /
            (M one one - Mm one one + 2 * (Mψ + Mg) one one) := by
  rw [TraceSplit.trace_split D0 P M Mm Mψ Mg lam φ φh u one hD0 hM hMg heig hnorm horth
    Jψ Bψχ E hNK]
  have hg := j_group Mm Mψ Mmψ lam Jψ φ φh u hJ
  linear_combination hg

end Bolza.TraceJGroup

run_cmd do
  for n in [``Bolza.TraceJGroup.j_group, ``Bolza.TraceJGroup.point_split,
      ``Bolza.TraceJGroup.group_split, ``Bolza.TraceJGroup.trace_grouped] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

#print axioms Bolza.TraceJGroup.j_group
#print axioms Bolza.TraceJGroup.point_split
#print axioms Bolza.TraceJGroup.group_split
#print axioms Bolza.TraceJGroup.trace_grouped
