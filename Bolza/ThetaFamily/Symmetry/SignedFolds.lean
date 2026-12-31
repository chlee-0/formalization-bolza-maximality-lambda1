/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.Double
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

namespace Bolza.ThetaFamily.Symmetry.SignedFolds

open HyperbolicPolygons.Hexagon HyperbolicPants.Gluing
open ThetaFamily.CuffCircle ThetaFamily.Double

variable {H K : RightAngledHexagon}

/-- A change of seam foot by half a period contributes one full period
to the fold comparison. The arclength sign multiplies the twist. -/
theorem fold_affine (L a s t r : ℝ) (ha : a = 0 ∨ a = L / 2) :
    ((a + s * (t - r) : ℝ) : AddCircle L) =
      Fold.fold L (s * t) ((a + s * r : ℝ) : AddCircle L) := by
  rw [Fold.fold_coe]
  rcases ha with rfl | rfl
  · exact congrArg (fun q : ℝ => (q : AddCircle L)) (by ring)
  · have he : L / 2 + s * (t - r) = s * t - (L / 2 + s * r) + L := by ring
    rw [he, AddCircle.coe_add, AddCircle.coe_period, add_zero]

private theorem paired_affine_coe (e : Pants H ≃ₜ Pants K) (σ : Equiv.Perm (Fin 3))
    (t : Fin 3 → ℝ) (s : ℝ) (a : Fin 3 → ℝ)
    (ha : ∀ i, a i = 0 ∨ a i = period K i / 2)
    (he : ∀ (i : Fin 3) (r : ℝ), e (cuffParam H (σ i) (r : AddCircle (period H (σ i)))) =
      cuffParam K i ((a i + s * r : ℝ) : AddCircle (period K i)))
    (i : Fin 3) (r : ℝ) :
    e (paired H t (σ i) (r : AddCircle (period H (σ i)))) =
      paired K (fun j => s * t (σ j)) i ((a i + s * r : ℝ) : AddCircle (period K i)) := by
  unfold paired
  rw [Fold.fold_coe (period H (σ i)) (t (σ i)) r, he i (t (σ i) - r)]
  exact congrArg (cuffParam K i) (fold_affine (period K i) (a i) s (t (σ i)) r (ha i))

theorem respects_folds (e : Pants H ≃ₜ Pants K) (σ : Equiv.Perm (Fin 3))
    (t : Fin 3 → ℝ) (s : ℝ) (a : Fin 3 → ℝ)
    (ha : ∀ i, a i = 0 ∨ a i = period K i / 2)
    (he : ∀ (i : Fin 3) (r : ℝ), e (cuffParam H (σ i) (r : AddCircle (period H (σ i)))) =
      cuffParam K i ((a i + s * r : ℝ) : AddCircle (period K i)))
    (j : Fin 3) (x : AddCircle (period H j)) :
    incl K (fun i => s * t (σ i)) false (e (cuffParam H j x)) =
      incl K (fun i => s * t (σ i)) true (e (paired H t j x)) := by
  obtain ⟨i, rfl⟩ := σ.surjective j
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [he i r, paired_affine_coe e σ t s a ha he i r]
  exact glue_eq K (fun j => s * t (σ j)) i _

theorem symm_respects_folds (e : Pants H ≃ₜ Pants K) (σ : Equiv.Perm (Fin 3))
    (t : Fin 3 → ℝ) (s : ℝ) (a : Fin 3 → ℝ) (hs : s ≠ 0)
    (ha : ∀ i, a i = 0 ∨ a i = period K i / 2)
    (he : ∀ (i : Fin 3) (r : ℝ), e (cuffParam H (σ i) (r : AddCircle (period H (σ i)))) =
      cuffParam K i ((a i + s * r : ℝ) : AddCircle (period K i)))
    (i : Fin 3) (x : AddCircle (period K i)) :
    incl H t false (e.symm (cuffParam K i x)) =
      incl H t true (e.symm (paired K (fun j => s * t (σ j)) i x)) := by
  obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective x
  let r := (q - a i) / s
  have hr : a i + s * r = q := by
    dsimp [r]
    field_simp [hs] <;> ring
  have h₁ := he i r
  have h₂ := paired_affine_coe e σ t s a ha he i r
  rw [hr] at h₁ h₂
  rw [← h₁, ← h₂, e.symm_apply_apply, e.symm_apply_apply]
  exact glue_eq H t (σ i) _

end Bolza.ThetaFamily.Symmetry.SignedFolds
