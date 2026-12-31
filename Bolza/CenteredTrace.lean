/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.TraceSourceForm
public import Bolza.SchurMass

/-! Centered-frame trace identity behind the native kernel premise.

The native
diagonal contribution `K(g,g) − λ(Schur_W(g,g) + R) + λ(ε + s²/T_N + r²/T_M)` on the `W`-centered
column `g = SchurMass.center W 1 f`, with the exact data `R = (W₂ − W)(g,g)`, `ε = 0`,
`T_M = W(1,1)`, `T_N = W₂(1,1)`, `r = 0`, `s = |W₂(1,g)|`, equals the physical `W₂` Schur
contribution `K(f,f) − λ(W₂(f,f) − W₂(1,f)²/W₂(1,1))` on the original column `f`.

* `centered_column`, `centered_trace` (three columns), `centered_comparisons` (the data satisfy
  every comparison premise of `NativeFamilyAssembly.MemberKernel`), `source_lhs_eq` (with
  `K = D₀ + P`, `W₂ = M − Mm + 2(Mψ + Mg)` the physical Schur trace is the left side of
  `TraceSourceForm.trace_source_form`), `example_column` (an ℝ² example: value `−3/2`).

Hypotheses: `K`, `W`, `W₂` symmetric, `K(1,·) = 0`, `W(1,1) ≠ 0`, `W₂(1,1) ≠ 0`. The native
application is `NativeCenteredTrace.member_kernel_centered`. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Bolza.CenteredTrace

section Generic
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- One column: the native diagonal contribution on the `W`-centered column with the exact data
equals the physical `W₂` Schur contribution on the original column. -/
theorem centered_column (K W W2 : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (one f : V) (lam : ℝ)
    (hK : ∀ u v, K u v = K v u) (hK1 : ∀ v, K one v = 0)
    (hW : ∀ u v, W u v = W v u) (hW2 : ∀ u v, W2 u v = W2 v u)
    (hA : W one one ≠ 0) (hB : W2 one one ≠ 0) :
    K (SchurMass.center W one f) (SchurMass.center W one f) -
        lam * (SchurMass.form W one (SchurMass.center W one f) (SchurMass.center W one f) +
          (W2 (SchurMass.center W one f) (SchurMass.center W one f) -
            W (SchurMass.center W one f) (SchurMass.center W one f))) +
      lam * (0 + |W2 one (SchurMass.center W one f)| * |W2 one (SchurMass.center W one f)| /
          W2 one one + 0 * 0 / W one one) =
    K f f - lam * (W2 f f - W2 one f * W2 one f / W2 one one) := by
  have h1 : W one (SchurMass.center W one f) = 0 := SchurMass.centered_orthogonal W one hA f
  have hform : SchurMass.form W one (SchurMass.center W one f) (SchurMass.center W one f) =
      W (SchurMass.center W one f) (SchurMass.center W one f) := by
    rw [SchurMass.form_apply W one hW hA, h1]; ring
  have hKg : K (SchurMass.center W one f) (SchurMass.center W one f) = K f f :=
    SchurMass.energy_center K W one hK hK1 f
  have hg : SchurMass.center W one f = f + (-(W one f / W one one)) • one := by
    rw [SchurMass.center_apply, sub_eq_add_neg, neg_smul]
  have hc : SchurMass.center W2 one (SchurMass.center W one f) = SchurMass.center W2 one f := by
    rw [hg]; exact SchurMass.center_add_constant W2 one hB f _
  have hform2 : SchurMass.form W2 one (SchurMass.center W one f) (SchurMass.center W one f) =
      SchurMass.form W2 one f f := by
    change W2 (SchurMass.center W2 one (SchurMass.center W one f))
        (SchurMass.center W2 one (SchurMass.center W one f)) =
      W2 (SchurMass.center W2 one f) (SchurMass.center W2 one f)
    rw [hc]
  rw [SchurMass.form_apply W2 one hW2 hB, SchurMass.form_apply W2 one hW2 hB] at hform2
  rw [hform, hKg, abs_mul_abs_self]
  linear_combination (-lam) * hform2

/-- The three-column trace identity. -/
theorem centered_trace (K W W2 : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (one : V) (f : Fin 3 → V) (lam : ℝ)
    (hK : ∀ u v, K u v = K v u) (hK1 : ∀ v, K one v = 0)
    (hW : ∀ u v, W u v = W v u) (hW2 : ∀ u v, W2 u v = W2 v u)
    (hA : W one one ≠ 0) (hB : W2 one one ≠ 0) :
    (∑ i, (K (SchurMass.center W one (f i)) (SchurMass.center W one (f i)) -
        lam * (SchurMass.form W one (SchurMass.center W one (f i))
          (SchurMass.center W one (f i)) +
          (W2 (SchurMass.center W one (f i)) (SchurMass.center W one (f i)) -
            W (SchurMass.center W one (f i)) (SchurMass.center W one (f i)))))) +
      lam * (∑ i, (0 + |W2 one (SchurMass.center W one (f i))| *
          |W2 one (SchurMass.center W one (f i))| / W2 one one + 0 * 0 / W one one)) =
    ∑ i, (K (f i) (f i) - lam * (W2 (f i) (f i) - W2 one (f i) * W2 one (f i) / W2 one one)) := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ =>
    centered_column K W W2 one (f i) lam hK hK1 hW hW2 hA hB

/-- The exact data satisfy the comparison premises of `MemberKernel`. -/
theorem centered_comparisons (W W2 : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (one : V) (f : Fin 3 → V)
    (hA : 0 < W one one) (hB : 0 < W2 one one) :
    (∀ i j, |W2 (SchurMass.center W one (f i)) (SchurMass.center W one (f j)) -
      (W (SchurMass.center W one (f i)) (SchurMass.center W one (f j)) +
        (W2 (SchurMass.center W one (f i)) (SchurMass.center W one (f j)) -
          W (SchurMass.center W one (f i)) (SchurMass.center W one (f j))))| ≤ 0) ∧
    0 < W one one ∧ W one one ≤ W one one ∧ 0 < W2 one one ∧ W2 one one ≤ W2 one one ∧
    (∀ i, |W one (SchurMass.center W one (f i))| ≤ 0) ∧
    (∀ i, |W2 one (SchurMass.center W one (f i))| ≤ |W2 one (SchurMass.center W one (f i))|) := by
  refine ⟨fun i j => by simp, hA, le_rfl, hB, le_rfl, fun i => ?_, fun i => le_rfl⟩
  rw [SchurMass.centered_orthogonal W one hA.ne' (f i), abs_zero]

/-- With `K = D₀ + P` and `W₂` the mass form of `trace_source_form`, the physical Schur trace is
the left side of `trace_source_form`. -/
theorem source_lhs_eq (K W2 D0 P M Mm Mψ Mg : LinearMap.BilinForm ℝ V) (one : V)
    (f : Fin 3 → V) (lam : ℝ) (hKs : ∀ x y, K x y = D0 x y + P x y)
    (hW2s : ∀ x y, W2 x y = M x y - Mm x y + 2 * (Mψ + Mg) x y) :
    ∑ i, (K (f i) (f i) - lam * (W2 (f i) (f i) - W2 one (f i) * W2 one (f i) / W2 one one)) =
    (∑ i, (D0 (f i) (f i) + P (f i) (f i))) -
      lam * ((∑ i, (M (f i) (f i) - Mm (f i) (f i) + 2 * (Mψ + Mg) (f i) (f i))) -
        ∑ i, (M one (f i) - Mm one (f i) + 2 * (Mψ + Mg) one (f i)) ^ 2 /
          (M one one - Mm one one + 2 * (Mψ + Mg) one one)) := by
  simp only [hKs, hW2s, Fin.sum_univ_three]
  ring

end Generic

section Example
/-- A symmetric bilinear form on `ℝ²` from its matrix `((a,b),(b,c))`. -/
def sym2 (a b c : ℝ) : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u v => a * u 0 * v 0 + b * (u 0 * v 1 + u 1 * v 0) + c * u 1 * v 1)
    (by intros; simp only [Pi.add_apply]; ring) (by intros; simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (by intros; simp only [Pi.add_apply]; ring) (by intros; simp only [Pi.smul_apply, smul_eq_mul]; ring)

theorem sym2_apply (a b c : ℝ) (u v : Fin 2 → ℝ) :
    sym2 a b c u v = a * u 0 * v 0 + b * (u 0 * v 1 + u 1 * v 0) + c * u 1 * v 1 := rfl

theorem sym2_symm (a b c : ℝ) (u v : Fin 2 → ℝ) : sym2 a b c u v = sym2 a b c v u := by
  simp only [sym2_apply]; ring

/-- Nonvacuous instance of `centered_column`: basis `e = (1,0)`,
`f = (0,1)`, `W = ((1,1),(1,2))`, `W₂ = ((2,1),(1,3))`, `K = diag(0,1)`, `λ = 1`. The native
contribution on `g = f − e` with the exact data equals the physical value `−3/2`. -/
theorem example_column :
    sym2 0 0 1 (SchurMass.center (sym2 1 1 2) ![1, 0] ![0, 1])
        (SchurMass.center (sym2 1 1 2) ![1, 0] ![0, 1]) -
        1 * (SchurMass.form (sym2 1 1 2) ![1, 0]
            (SchurMass.center (sym2 1 1 2) ![1, 0] ![0, 1])
            (SchurMass.center (sym2 1 1 2) ![1, 0] ![0, 1]) +
          (sym2 2 1 3 (SchurMass.center (sym2 1 1 2) ![1, 0] ![0, 1])
              (SchurMass.center (sym2 1 1 2) ![1, 0] ![0, 1]) -
            sym2 1 1 2 (SchurMass.center (sym2 1 1 2) ![1, 0] ![0, 1])
              (SchurMass.center (sym2 1 1 2) ![1, 0] ![0, 1]))) +
      1 * (0 + |sym2 2 1 3 ![1, 0] (SchurMass.center (sym2 1 1 2) ![1, 0] ![0, 1])| *
          |sym2 2 1 3 ![1, 0] (SchurMass.center (sym2 1 1 2) ![1, 0] ![0, 1])| /
          sym2 2 1 3 ![1, 0] ![1, 0] + 0 * 0 / sym2 1 1 2 ![1, 0] ![1, 0]) = -3 / 2 := by
  rw [centered_column (sym2 0 0 1) (sym2 1 1 2) (sym2 2 1 3) ![1, 0] ![0, 1] 1
    (sym2_symm 0 0 1) (fun v => by simp [sym2_apply]) (sym2_symm 1 1 2) (sym2_symm 2 1 3)
    (by simp [sym2_apply]) (by simp [sym2_apply])]
  simp [sym2_apply]
  norm_num

end Example
end Bolza.CenteredTrace

run_cmd do
  for n in [``Bolza.CenteredTrace.centered_column, ``Bolza.CenteredTrace.centered_trace, ``Bolza.CenteredTrace.centered_comparisons, ``Bolza.CenteredTrace.source_lhs_eq, ``Bolza.CenteredTrace.sym2_symm, ``Bolza.CenteredTrace.example_column] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

#print axioms Bolza.CenteredTrace.centered_column
#print axioms Bolza.CenteredTrace.centered_trace
#print axioms Bolza.CenteredTrace.centered_comparisons
#print axioms Bolza.CenteredTrace.source_lhs_eq
#print axioms Bolza.CenteredTrace.sym2_symm
#print axioms Bolza.CenteredTrace.example_column
