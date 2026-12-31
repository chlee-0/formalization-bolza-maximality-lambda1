/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Abel

@[expose] public section

/-! Form-domain energy estimates. The domain is a subspace of the ambient L2 space;
the bilinear form need not be bounded in the ambient norm. Projection invariance,
the weak eigen-equation and the complementary form gap are explicit inputs. -/
noncomputable section
namespace Bolza.EnergyGap
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (V E : Submodule ℝ H) [E.HasOrthogonalProjection]
  (hpres : ∀ v : V, E.starProjection (v : H) ∈ V)

def projected (v : V) : V := ⟨E.starProjection (v : H), hpres v⟩
def remainder (v : V) : V := v - projected V E hpres v

theorem projected_mem (v : V) : (projected V E hpres v : H) ∈ E :=
  (E.orthogonalProjectionOnto (v : H)).property

theorem remainder_mem (v : V) : (remainder V E hpres v : H) ∈ Eᗮ :=
  E.sub_starProjection_mem_orthogonal (v : H)

theorem projection_orthogonal (v : V) :
    ⟪projected V E hpres v, remainder V E hpres v⟫_ℝ = 0 := by
  rw [real_inner_comm]
  exact E.starProjection_inner_eq_zero (v : H) _ (projected_mem V E hpres v)

theorem norm_split (v : V) :
    ‖v‖ ^ 2 = ‖projected V E hpres v‖ ^ 2 + ‖remainder V E hpres v‖ ^ 2 := by
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (projected V E hpres v) (remainder V E hpres v) (projection_orthogonal V E hpres v)
  have hsum : projected V E hpres v + remainder V E hpres v = v := by
    unfold remainder
    abel
  simpa only [hsum, pow_two] using h

variable (q : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (Λ : ℝ)
  (hsym : ∀ u v, q u v = q v u)
  (heigen : ∀ (e v : V), (e : H) ∈ E → q e v = Λ * ⟪e, v⟫_ℝ)

def deficit (v : V) : ℝ := q v v - Λ * ‖v‖ ^ 2

include hsym heigen

theorem form_split (v : V) :
    q v v = Λ * ‖projected V E hpres v‖ ^ 2 +
      q (remainder V E hpres v) (remainder V E hpres v) := by
  let p := projected V E hpres v
  let r := remainder V E hpres v
  have hp : q p p = Λ * ‖p‖ ^ 2 := by
    rw [heigen p p (projected_mem V E hpres v), real_inner_self_eq_norm_sq]
  have hpr : q p r = 0 := by
    rw [heigen p r (projected_mem V E hpres v), projection_orthogonal V E hpres v, mul_zero]
  have hrp : q r p = 0 := (hsym r p).trans hpr
  have hsum : p + r = v := by dsimp [p, r, remainder]; abel
  calc
    q v v = q (p + r) (p + r) := by rw [hsum]
    _ = q p p + q p r + (q r p + q r r) := by
      simp only [map_add, LinearMap.add_apply]
      ring
    _ = _ := by rw [hp, hpr, hrp]; ring

theorem remainder_energy_identity (v : V) :
    q (remainder V E hpres v) (remainder V E hpres v) =
      deficit V q Λ v + Λ * ‖remainder V E hpres v‖ ^ 2 := by
  rw [deficit, form_split V E hpres q Λ hsym heigen v, norm_split V E hpres v]
  ring

/-- Both leakage and energy control follow from the form gap, not an L2 residual. -/
theorem projection_bounds (γ : ℝ) (hγ : 0 < γ) (hΛ : 0 ≤ Λ)
    (hgap : ∀ w : V, (w : H) ∈ Eᗮ → (Λ + γ) * ‖w‖ ^ 2 ≤ q w w) (v : V) :
    0 ≤ deficit V q Λ v ∧
      ‖remainder V E hpres v‖ ^ 2 ≤ deficit V q Λ v / γ ∧
      q (remainder V E hpres v) (remainder V E hpres v) ≤
        (1 + Λ / γ) * deficit V q Λ v := by
  have hi := remainder_energy_identity V E hpres q Λ hsym heigen v
  have hg := hgap _ (remainder_mem V E hpres v)
  have hlow : γ * ‖remainder V E hpres v‖ ^ 2 ≤ deficit V q Λ v := by
    nlinarith [hi, hg]
  have hn : 0 ≤ deficit V q Λ v :=
    (mul_nonneg hγ.le (sq_nonneg _)).trans hlow
  have hl : ‖remainder V E hpres v‖ ^ 2 ≤ deficit V q Λ v / γ :=
    (le_div_iff₀ hγ).mpr (by nlinarith [hlow])
  refine ⟨hn, hl, ?_⟩
  calc
    _ = deficit V q Λ v + Λ * ‖remainder V E hpres v‖ ^ 2 := hi
    _ ≤ deficit V q Λ v + Λ * (deficit V q Λ v / γ) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hl hΛ)
    _ = _ := by ring

end Bolza.EnergyGap
