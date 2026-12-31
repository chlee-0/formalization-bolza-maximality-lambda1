/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import Mathlib.Analysis.Calculus.FDeriv.Congr

/-! The closed-disc and open-disc inverses in the construction. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace Bolza.R2TriangleMap.TauCetiDiscInverse

open Metric Set

/-- The ambient function underlying a homeomorphism of closures is injective on
the closed disc.  TauCeti returns the value agreement `hval` explicitly. -/
theorem injOn_closedBall_of_homeomorph {Ω : Set ℂ} {g : ℂ → ℂ}
    (h : closedBall (0 : ℂ) 1 ≃ₜ closure Ω)
    (hval : ∀ z : closedBall (0 : ℂ) 1, (h z : ℂ) = g z) :
    InjOn g (closedBall (0 : ℂ) 1) := by
  intro x hx y hy hxy
  have hsub : h ⟨x, hx⟩ = h ⟨y, hy⟩ := by
    apply Subtype.ext
    change (h ⟨x, hx⟩ : ℂ) = (h ⟨y, hy⟩ : ℂ)
    rw [hval ⟨x, hx⟩, hval ⟨y, hy⟩]
    exact hxy
  have heq : (⟨x, hx⟩ : closedBall (0 : ℂ) 1) = ⟨y, hy⟩ := h.injective hsub
  exact congrArg Subtype.val heq

/-- The inverse selected on the closed disc, with values at the boundary
determined by closure injectivity. -/
def closedDiscInverse (g : ℂ → ℂ) : ℂ → ℂ :=
  Function.invFunOn g (closedBall (0 : ℂ) 1)

private theorem apply_homeomorph_symm {Ω : Set ℂ} {g : ℂ → ℂ}
    (h : closedBall (0 : ℂ) 1 ≃ₜ closure Ω)
    (hval : ∀ w : closedBall (0 : ℂ) 1, (h w : ℂ) = g w)
    (z : closure Ω) : g (h.symm z : ℂ) = (z : ℂ) := by
  calc
    g (h.symm z : ℂ) = (h (h.symm z) : ℂ) := (hval (h.symm z)).symm
    _ = (z : ℂ) := congrArg Subtype.val (h.apply_symm_apply z)

/-- The closed-disc inverse agrees with the inverse homeomorphism everywhere on
the closure of the target domain, including its boundary. -/
theorem closedDiscInverse_eq_homeomorph_symm {Ω : Set ℂ} {g : ℂ → ℂ}
    (h : closedBall (0 : ℂ) 1 ≃ₜ closure Ω)
    (hval : ∀ z : closedBall (0 : ℂ) 1, (h z : ℂ) = g z)
    (z : closure Ω) :
    closedDiscInverse g (z : ℂ) = (h.symm z : ℂ) := by
  have hgz := apply_homeomorph_symm h hval z
  calc
    closedDiscInverse g (z : ℂ) =
        closedDiscInverse g (g (h.symm z : ℂ)) :=
      congrArg (closedDiscInverse g) hgz.symm
    _ = (h.symm z : ℂ) :=
      (injOn_closedBall_of_homeomorph h hval).leftInvOn_invFunOn
        (h.symm z).property

/-- On the interior image, the inverses selected using the closed and open discs
agree by injectivity on the closed disc. -/
theorem closedDiscInverse_eqOn_openDiscInverse {Ω : Set ℂ} {g : ℂ → ℂ}
    (hgbij : BijOn g (ball (0 : ℂ) 1) Ω)
    (hginj : InjOn g (closedBall (0 : ℂ) 1)) :
    EqOn (closedDiscInverse g) (Function.invFunOn g (ball (0 : ℂ) 1)) Ω := by
  intro z hz
  rcases hgbij.surjOn hz with ⟨w, hw, rfl⟩
  calc
    closedDiscInverse g (g w) = w :=
      hginj.leftInvOn_invFunOn (ball_subset_closedBall hw)
    _ = Function.invFunOn g (ball (0 : ℂ) 1) (g w) :=
      (hgbij.injOn.leftInvOn_invFunOn hw).symm

/-- Use TauCeti's open-set inverse theorem and transfer holomorphy by
equality on the interior image. -/
theorem differentiableOn_closedDiscInverse {Ω : Set ℂ} {g : ℂ → ℂ}
    (hgd : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hgbij : BijOn g (ball (0 : ℂ) 1) Ω)
    (hginj : InjOn g (closedBall (0 : ℂ) 1)) :
    DifferentiableOn ℂ (closedDiscInverse g) Ω := by
  have hinv := DifferentiableOn.invFunOn hgd isOpen_ball hgbij.injOn
  rw [hgbij.image_eq] at hinv
  exact hinv.congr (closedDiscInverse_eqOn_openDiscInverse hgbij hginj)

/-- The interior bijection identifies the points sent to the open disc
by the inverse closure homeomorphism. -/
theorem homeomorph_symm_mem_ball_iff {Ω : Set ℂ} {g : ℂ → ℂ}
    (hgbij : BijOn g (ball (0 : ℂ) 1) Ω)
    (h : closedBall (0 : ℂ) 1 ≃ₜ closure Ω)
    (hval : ∀ z : closedBall (0 : ℂ) 1, (h z : ℂ) = g z)
    (z : closure Ω) :
    (h.symm z : ℂ) ∈ ball (0 : ℂ) 1 ↔ (z : ℂ) ∈ Ω := by
  constructor
  · intro hz
    have hgz : g (h.symm z : ℂ) ∈ Ω := hgbij.mapsTo hz
    rwa [apply_homeomorph_symm h hval z] at hgz
  · intro hz
    rcases hgbij.surjOn hz with ⟨w, hw, hgw⟩
    let w' : closedBall (0 : ℂ) 1 := ⟨w, ball_subset_closedBall hw⟩
    have hhw : h w' = z := by
      apply Subtype.ext
      exact (hval w').trans hgw
    have his : h.symm z = w' := by
      calc
        h.symm z = h.symm (h w') := congrArg h.symm hhw.symm
        _ = w' := h.symm_apply_apply w'
    rw [his]
    exact hw

end Bolza.R2TriangleMap.TauCetiDiscInverse
