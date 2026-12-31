/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsSectorGapConstancy
public import Bolza.PeakMarkedChart.AnnularSlit

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsSectorCircleFibre

open CutMeshEqualityPantsSectorGapConstancy
open PeakMarkedChart.AnnularSlit (angle angle_eq_iff)

variable {I Z : Type} [Finite I]

/-- A circular compressed fibre is an ordinary closed-turn fibre or a
pair of fibres meeting at the period endpoints. -/
theorem sector_circle_fibre
    (θ : I → unitInterval → unitInterval) (hθ : ∀ i, Continuous (θ i))
    (f : I → unitInterval → Z) (hcover : ∀ x, ∃ i u, θ i u = x)
    (hagree : ∀ i j u v, angle (θ i u) = angle (θ j v) → f i u = f j v)
    (φ : unitInterval → unitInterval) (hφ : Monotone φ) (hφ₀ : φ 0 = 0) (hφ₁ : φ 1 = 1)
    (hconst : ∀ i u v, φ (θ i u) = φ (θ i v) → f i u = f i v)
    (i j : I) (u v : unitInterval) (he : angle (φ (θ i u)) = angle (φ (θ j v))) :
    f i u = f j v := by
  have realFibre := sector_value_fibre θ hθ f hcover
    (fun i j u v h => hagree i j u v (congrArg angle h)) φ hφ hconst
  have wrap (i j : I) (u v : unitInterval) (h₀ : φ (θ i u) = 0) (h₁ : φ (θ j v) = 1) :
      f i u = f j v := by
    obtain ⟨l, x, hx⟩ := hcover 0
    obtain ⟨r, y, hy⟩ := hcover 1
    have hl := realFibre i l u x (by rw [h₀, hx, hφ₀])
    have hr := realFibre j r v y (by rw [h₁, hy, hφ₁])
    have hmid : f l x = f r y := hagree l r x y
      ((angle_eq_iff _ _).mpr (Or.inr (Or.inl ⟨hx, hy⟩)))
    exact hl.trans (hmid.trans hr.symm)
  rcases (angle_eq_iff _ _).mp he with h | ⟨h₀, h₁⟩ | ⟨h₁, h₀⟩
  · exact realFibre i j u v h
  · exact wrap i j u v h₀ h₁
  · exact (wrap j i v u h₀ h₁).symm

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsSectorCircleFibre
