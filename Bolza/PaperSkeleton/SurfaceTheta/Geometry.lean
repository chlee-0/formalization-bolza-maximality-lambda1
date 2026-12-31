/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.Theta
public import Bolza.PaperSkeleton.Thin
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.SurfaceTheta.Geometry
open Model Constants Theta

/-- The geometric premises used to map surfaces to the sorted theta domain and
to use reflected leaves. -/
structure SurfaceGeometry (S : Lengths → Triple → GenusTwo) : Prop where
  realize : ∀ X l, Nonempty (ThetaDecomposition X l) → ∃ t, Isometric X.val (S l t).val
  integer_twists : ∀ (l : Lengths) (t : Triple) (n : Fin 3 → ℤ),
    Isometric (S l t).val (S l (fun i => t i - (n i : ℝ) * l.val i)).val
  symmetry : ∀ (l : Lengths) (t : Triple) (σ : Equiv.Perm (Fin 3)) (s : ℝ),
    (s = 1 ∨ s = -1) →
      Isometric (S l t).val (S (permute l σ) (fun i => s * t (σ i))).val

theorem surfaceGeometry_of {T : ThetaFamily} (model : ThetaModel T) (sym : ThetaSym T) :
    SurfaceGeometry T.surface :=
  ⟨model.2.1, model.2.2.2, fun l t σ s hs => (sym l t σ s hs).2⟩

theorem mirror_isometric {S : Lengths → Triple → GenusTwo} (geometry : SurfaceGeometry S)
    (p : Point) :
    Isometric (S p.mirror.lengths (twist p.mirror)).val (S p.lengths (twist p)).val := by
  have hs := geometry.symmetry p.lengths (twist p) (Equiv.refl _) (-1) (Or.inr rfl)
  have ht : (fun i => (-1 : ℝ) * twist p ((Equiv.refl _) i)) = twist p.mirror := by
    funext i
    simp [twist, Point.mirror]
  rw [ht] at hs
  exact hs.symm

theorem normalized_sorted {S : Lengths → Triple → GenusTwo} (geometry : SurfaceGeometry S)
    (B : ℝ) (l : Lengths) (t : Triple)
    (hl : ∀ i, epsilon < l.val i ∧ l.val i ≤ B) :
    ∃ p : Point, Bounded B p ∧ Isometric (S l t).val (S p.lengths (twist p)).val := by
  let n (i : Fin 3) : ℤ := ⌊t i / l.val i + 1 / 2⌋
  let t' (i : Fin 3) := t i - (n i : ℝ) * l.val i
  let σ := Tuple.sort l.val
  let p : Point := ⟨permute l σ, fun i => t' (σ i) / l.val (σ i)⟩
  have ht : twist p = fun i => (1 : ℝ) * t' (σ i) := by
    funext i
    change l.val (σ i) * (t' (σ i) / l.val (σ i)) = 1 * t' (σ i)
    field_simp [(l.property (σ i)).ne'] <;> ring
  refine ⟨p, ⟨Tuple.monotone_sort l.val, fun i => hl (σ i), ?_⟩, ?_⟩
  · intro i
    let j := σ i
    have hlo := Int.floor_le (t j / l.val j + 1 / 2)
    have hhi := Int.lt_floor_add_one (t j / l.val j + 1 / 2)
    change -(1 / 2 : ℝ) ≤ (t j - (n j : ℝ) * l.val j) / l.val j ∧
      (t j - (n j : ℝ) * l.val j) / l.val j ≤ 1 / 2
    rw [sub_div, mul_div_cancel_right₀ _ (l.property j).ne']
    change (n j : ℝ) ≤ t j / l.val j + 1 / 2 at hlo
    change t j / l.val j + 1 / 2 < (n j : ℝ) + 1 at hhi
    constructor <;> linarith
  · have hs := geometry.symmetry l t' σ 1 (Or.inl rfl)
    change Isometric (S l t).val (S (permute l σ) (twist p)).val
    rw [ht]
    exact (geometry.integer_twists l t n).trans hs

def ThetaReduction (S : Lengths → Triple → GenusTwo) (B : ℝ) : Prop :=
  B < bersCap ∧ ∀ X : GenusTwo, threshold ≤ lambda1 X.val →
    ∃ p : Point, Bounded B p ∧ Isometric X.val (S p.lengths (twist p)).val

end Bolza.PaperSkeleton.SurfaceTheta.Geometry
