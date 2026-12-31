/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.QuarticBudgetMonotone

/-! First exact layer of the trace numerator `N = tr K − λ_B tr G` (algebraic level).

Source (the region `|y| < η|x|`): trials
`fᵢ = φᵢ + uᵢ` with the true polar-aligned eigenframe φ; `K_ij = E_ν(fᵢ,fⱼ)`; `G` is the Gram
matrix of the mass minorant `w(1+2h) dA`, Schur-complemented against `1`; `N = tr K − λ_B tr G`.
The lower-order cancellation and the use of these mass and energy
estimates to assemble the trace bound remain inputs of the comparison.
This module proves the first exact layer of that assembly. The split of the mass weight
`w h = ψ + g` (`g = w h − ψ`) and the frame error `aᵢ = φᵢ − φ̂ᵢ` follow the assembler
(terms `quad_extra`, `J_W_minus_What`, `J_corrector`, `E`, `Schur`).

Setting: bilinear forms on a real vector space V. `D0` energy, `P = E_ν − D0` (energy
perturbation), `M` the L² pairing, `Mm(u,v) = ∫ m u v`, `Mψ(u,v) = ∫ ψ u v`, `Mg(u,v) = ∫ g u v`,
so `M_wh = Mψ + Mg` and the minorant form is `Mρ = M − Mm + 2(Mψ + Mg)`.

- `trace_eigen`: with `D0(φᵢ, v) = λ M(φᵢ, v)`, `M(φᵢ,φᵢ) = 1`, `M(φᵢ,uᵢ) = 0` and symmetric
  `D0`, `M`: `N = ∑(D0(uᵢ) − λM(uᵢ)) + ∑P(fᵢ) + λ∑Mm(fᵢ) − 2λ∑M_wh(fᵢ) + λ S`, where S is the
  Schur term `∑ Mρ(1,fᵢ)²/Mρ(1,1)`.
- `wh_split`: with `f̂ᵢ = φ̂ᵢ + uᵢ`, `aᵢ = φᵢ − φ̂ᵢ` and symmetric `Mg`:
  `∑M_wh(fᵢ) = ∑M_wh(f̂ᵢ) + ∑(Mψ(fᵢ) − Mψ(f̂ᵢ)) + ∑Mg(aᵢ) + 2∑Mg(aᵢ,φ̂ᵢ) + 2∑Mg(aᵢ,uᵢ)`.
- `trace_split`: both, with the near-kernel identity `∑M_wh(f̂ᵢ) = Jψ − Bψχ + E` as a named
  equation (the near-kernel remainder with `f = w Ŵ_F`):
  `N = ∑(D0(uᵢ) − λM(uᵢ)) + ∑P(fᵢ) + λ∑Mm(fᵢ) − 2λ∑(Mψ(fᵢ) − Mψ(f̂ᵢ)) − 2λJψ + 2λBψχ − 2λE
       − 2λ∑Mg(aᵢ) − 4λ∑Mg(aᵢ,φ̂ᵢ) − 4λ∑Mg(aᵢ,uᵢ) + λS`.

Term map (source/assembler): `−2λ∑Mg(aᵢ)` is the quadratic frame error in ε₂'; `−4λ∑Mg(aᵢ,φ̂ᵢ)`
is `J_W_minus_What` in ε₃'; `−4λ∑Mg(aᵢ,uᵢ)` is row 17 (`FormRow17.row17_source`); `−2λE` is
row 16; `λS` is row 18 (`FormSchurMean.row18_source`); `2λBψχ` carries rows 13–15 and lower
orders. Not here: the order split of `∑P(fᵢ)`, `λ∑Mm(fᵢ)`, `Mψ`, `Jψ`, `Bψχ` into the second-
and third-order terms, `P₄` and the remaining rows; that the forms are the actual surface
integrals; positivity of the minorant mass. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Bolza.TraceSplit

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- One trial: eigen cancellation in `K(f) − λ Mρ(f)`. -/
theorem one_eigen (D0 P M Mm Mh : LinearMap.BilinForm ℝ V) (lam : ℝ) (φ u : V)
    (hD0 : D0 u φ = D0 φ u) (hM : M u φ = M φ u)
    (heig : ∀ v, D0 φ v = lam * M φ v) (hnorm : M φ φ = 1) (horth : M φ u = 0) :
    (D0 (φ + u) (φ + u) + P (φ + u) (φ + u)) -
        lam * (M (φ + u) (φ + u) - Mm (φ + u) (φ + u) + 2 * Mh (φ + u) (φ + u)) =
      (D0 u u - lam * M u u) + P (φ + u) (φ + u) + lam * Mm (φ + u) (φ + u) -
        2 * lam * Mh (φ + u) (φ + u) := by
  have e1 : D0 (φ + u) (φ + u) = D0 φ φ + D0 φ u + D0 u φ + D0 u u := by
    simp only [map_add, LinearMap.add_apply]; ring
  have e2 : M (φ + u) (φ + u) = M φ φ + M φ u + M u φ + M u u := by
    simp only [map_add, LinearMap.add_apply]; ring
  rw [e1, e2, hD0, hM, heig φ, heig u, hnorm, horth]
  ring

/-- `trace_eigen`: the eigen-cancelled trace numerator. `D0(φᵢ,φᵢ) = λ` cancels `λ M(φᵢ,φᵢ)`,
so no constant remains. -/
theorem trace_eigen (D0 P M Mm Mh : LinearMap.BilinForm ℝ V) (lam : ℝ) (φ u : Fin 3 → V)
    (one : V) (hD0 : ∀ x y, D0 x y = D0 y x) (hM : ∀ x y, M x y = M y x)
    (heig : ∀ i v, D0 (φ i) v = lam * M (φ i) v) (hnorm : ∀ i, M (φ i) (φ i) = 1)
    (horth : ∀ i, M (φ i) (u i) = 0) :
    (∑ i, (D0 (φ i + u i) (φ i + u i) + P (φ i + u i) (φ i + u i))) -
        lam * ((∑ i, (M (φ i + u i) (φ i + u i) - Mm (φ i + u i) (φ i + u i) +
            2 * Mh (φ i + u i) (φ i + u i))) -
          ∑ i, (M one (φ i + u i) - Mm one (φ i + u i) + 2 * Mh one (φ i + u i)) ^ 2 /
            (M one one - Mm one one + 2 * Mh one one)) =
      (∑ i, (D0 (u i) (u i) - lam * M (u i) (u i))) + (∑ i, P (φ i + u i) (φ i + u i)) +
        lam * (∑ i, Mm (φ i + u i) (φ i + u i)) - 2 * lam * (∑ i, Mh (φ i + u i) (φ i + u i)) +
        lam * ∑ i, (M one (φ i + u i) - Mm one (φ i + u i) + 2 * Mh one (φ i + u i)) ^ 2 /
            (M one one - Mm one one + 2 * Mh one one) := by
  have k : ∀ i, (D0 (φ i + u i) (φ i + u i) + P (φ i + u i) (φ i + u i)) -
      lam * (M (φ i + u i) (φ i + u i) - Mm (φ i + u i) (φ i + u i) +
        2 * Mh (φ i + u i) (φ i + u i)) =
      (D0 (u i) (u i) - lam * M (u i) (u i)) + P (φ i + u i) (φ i + u i) +
        lam * Mm (φ i + u i) (φ i + u i) - 2 * lam * Mh (φ i + u i) (φ i + u i) :=
    fun i => one_eigen D0 P M Mm Mh lam (φ i) (u i) (hD0 _ _) (hM _ _) (heig i) (hnorm i)
      (horth i)
  simp only [Fin.sum_univ_three]
  linear_combination k 0 + k 1 + k 2

/-- `wh_split`: the weight `w h = ψ + g` and the frame error `aᵢ = φᵢ − φ̂ᵢ`. -/
theorem wh_split (Mψ Mg : LinearMap.BilinForm ℝ V) (hMg : ∀ x y, Mg x y = Mg y x)
    (φ φh u : Fin 3 → V) :
    ∑ i, (Mψ + Mg) (φ i + u i) (φ i + u i) =
      ∑ i, (Mψ + Mg) (φh i + u i) (φh i + u i) +
        ∑ i, (Mψ (φ i + u i) (φ i + u i) - Mψ (φh i + u i) (φh i + u i)) +
        ∑ i, Mg (φ i - φh i) (φ i - φh i) + 2 * ∑ i, Mg (φ i - φh i) (φh i) +
        2 * ∑ i, Mg (φ i - φh i) (u i) := by
  have k : ∀ i, (Mψ + Mg) (φ i + u i) (φ i + u i) =
      (Mψ + Mg) (φh i + u i) (φh i + u i) +
        (Mψ (φ i + u i) (φ i + u i) - Mψ (φh i + u i) (φh i + u i)) +
        Mg (φ i - φh i) (φ i - φh i) + 2 * Mg (φ i - φh i) (φh i) +
        2 * Mg (φ i - φh i) (u i) := by
    intro i
    set a := φ i - φh i with ha
    have ef : φ i + u i = (φh i + u i) + a := by rw [ha]; abel
    have hs := hMg (φh i + u i) a
    simp only [LinearMap.add_apply]
    rw [ef]
    simp only [map_add, LinearMap.add_apply] at hs ⊢
    linear_combination hs
  simp only [Fin.sum_univ_three]
  linear_combination k 0 + k 1 + k 2

/-- `trace_split`: the first exact layer of `N`, with the near-kernel identity named. -/
theorem trace_split (D0 P M Mm Mψ Mg : LinearMap.BilinForm ℝ V) (lam : ℝ)
    (φ φh u : Fin 3 → V) (one : V) (hD0 : ∀ x y, D0 x y = D0 y x) (hM : ∀ x y, M x y = M y x)
    (hMg : ∀ x y, Mg x y = Mg y x) (heig : ∀ i v, D0 (φ i) v = lam * M (φ i) v)
    (hnorm : ∀ i, M (φ i) (φ i) = 1) (horth : ∀ i, M (φ i) (u i) = 0)
    (Jψ Bψχ E : ℝ) (hNK : ∑ i, (Mψ + Mg) (φh i + u i) (φh i + u i) = Jψ - Bψχ + E) :
    (∑ i, (D0 (φ i + u i) (φ i + u i) + P (φ i + u i) (φ i + u i))) -
        lam * ((∑ i, (M (φ i + u i) (φ i + u i) - Mm (φ i + u i) (φ i + u i) +
            2 * (Mψ + Mg) (φ i + u i) (φ i + u i))) -
          ∑ i, (M one (φ i + u i) - Mm one (φ i + u i) + 2 * (Mψ + Mg) one (φ i + u i)) ^ 2 /
            (M one one - Mm one one + 2 * (Mψ + Mg) one one)) =
      (∑ i, (D0 (u i) (u i) - lam * M (u i) (u i))) + (∑ i, P (φ i + u i) (φ i + u i)) +
        lam * (∑ i, Mm (φ i + u i) (φ i + u i)) -
        2 * lam * ∑ i, (Mψ (φ i + u i) (φ i + u i) - Mψ (φh i + u i) (φh i + u i)) -
        2 * lam * Jψ + 2 * lam * Bψχ - 2 * lam * E -
        2 * lam * ∑ i, Mg (φ i - φh i) (φ i - φh i) -
        4 * lam * ∑ i, Mg (φ i - φh i) (φh i) - 4 * lam * ∑ i, Mg (φ i - φh i) (u i) +
        lam * ∑ i, (M one (φ i + u i) - Mm one (φ i + u i) + 2 * (Mψ + Mg) one (φ i + u i)) ^ 2 /
            (M one one - Mm one one + 2 * (Mψ + Mg) one one) := by
  rw [trace_eigen D0 P M Mm (Mψ + Mg) lam φ u one hD0 hM heig hnorm horth,
    wh_split Mψ Mg hMg φ φh u, hNK]
  ring

end Bolza.TraceSplit

run_cmd do
  for n in [``Bolza.TraceSplit.one_eigen, ``Bolza.TraceSplit.trace_eigen,
      ``Bolza.TraceSplit.wh_split, ``Bolza.TraceSplit.trace_split] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

#print axioms Bolza.TraceSplit.one_eigen
#print axioms Bolza.TraceSplit.trace_eigen
#print axioms Bolza.TraceSplit.wh_split
#print axioms Bolza.TraceSplit.trace_split
