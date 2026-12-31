/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.Surface
import Mathlib.Analysis.Matrix.PosDef

noncomputable section

namespace Bolza.KYBall.WeightedTrace

open scoped BigOperators

def pair {V : Type*} [AddCommGroup V] [Module ℝ V]
    (W : Matrix (Fin 3) (Fin 3) ℝ) (B : LinearMap.BilinForm ℝ V) (v : Fin 3 → V) : ℝ :=
  ∑ i, ∑ j, W i j * B (v i) (v j)

private theorem eigen_entries {W : Matrix (Fin 3) (Fin 3) ℝ} (h : W.IsHermitian)
    (i j : Fin 3) :
    W i j = ∑ a, (h.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ) i a *
      h.eigenvalues a * (h.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ) j a := by
  have hs := congrArg (fun (M : Matrix (Fin 3) (Fin 3) ℝ) => M i j) h.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star] at hs
  change W i j = (((h.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ) *
    Matrix.diagonal h.eigenvalues) *
    Matrix.conjTranspose (h.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ)) i j at hs
  rw [Matrix.mul_apply] at hs
  simpa only [Matrix.mul_diagonal, Matrix.conjTranspose_apply,
    star_trivial] using hs

private theorem sum_rotate (f : Fin 3 → Fin 3 → Fin 3 → ℝ) :
    (∑ i, ∑ j, ∑ a, f i j a) = ∑ a, ∑ i, ∑ j, f i j a := by
  calc
    _ = ∑ i, ∑ a, ∑ j, f i j a :=
      Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

private theorem pair_eigendirections {V : Type*} [AddCommGroup V] [Module ℝ V]
    {W : Matrix (Fin 3) (Fin 3) ℝ} (h : W.IsHermitian)
    (B : LinearMap.BilinForm ℝ V) (v : Fin 3 → V) :
    pair W B v = ∑ a, h.eigenvalues a *
      B (∑ i, (h.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ) i a • v i)
        (∑ i, (h.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ) i a • v i) := by
  unfold pair
  simp only [eigen_entries h, Finset.sum_mul, map_sum, LinearMap.sum_apply,
    map_smul, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [sum_rotate]
  apply Finset.sum_congr rfl
  intro a _
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem le_weighted {V : Type*} [AddCommGroup V] [Module ℝ V]
    {W : Matrix (Fin 3) (Fin 3) ℝ} (h : W.PosSemidef)
    (M Q : LinearMap.BilinForm ℝ V) (v : Fin 3 → V) (lambda : ℝ)
    (hvar : ∀ u, lambda * M u u ≤ Q u u) :
    lambda * pair W M v ≤ pair W Q v := by
  rw [pair_eigendirections h.isHermitian, pair_eigendirections h.isHermitian, Finset.mul_sum]
  exact Finset.sum_le_sum fun a _ => by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hvar _) (h.eigenvalues_nonneg a)

open WPNativeBolzaEvaluation NativeRegionTwoFamily

/-- The weighted Rayleigh inequality for the member's full H1 forms.
The inequality also holds before imposing trace three and positive centered mass. -/
theorem member_rayleigh {G : Geometry} {A : ThinPartAmbientL2.Cover G.group G.disjoint}
    {x y : Fin 3 → ℝ} {hS : S_B} {hs : T3NativeAnalyticInputsBoundEq.bound x y < 1}
    {m : MemberCover G x y hS hs} (forms : Surface.Forms A m)
    (W : Matrix (Fin 3) (Fin 3) ℝ) (hW : W.PosSemidef) (_htrace : W.trace = 3)
    (v : Fin 3 → Reference.H1 G A)
    (_hpos : 0 < pair W (SchurMass.form forms.mass (Reference.one G A)) v) :
    memberLambda m * pair W (SchurMass.form forms.mass (Reference.one G A)) v ≤
      pair W forms.Q v :=
  le_weighted hW _ _ v (memberLambda m) forms.variational

end Bolza.KYBall.WeightedTrace
