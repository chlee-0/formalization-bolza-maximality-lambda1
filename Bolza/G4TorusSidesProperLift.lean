/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4TorusSidesCompactDeckHits
public import Bolza.G4AmbientBridgeCylinder
import all Bolza.PeakTraceLemmasSeparatorOrbit
import Bolza.PaperSkeleton.Straightening.CrosscutLift
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4TorusSidesProperLift

open Set PaperSkeleton.Model PaperSkeleton.ClosedGeodesics
open PaperSkeleton.Straightening.CrosscutLift (lift_add_int)
open PaperSkeleton.Straightening.Simplicity (reduce_period)
open G4TorusSidesCompactDeckHits (finite_deck_hits)
open PeakTraceLemmasSeparatorOrbit (powers_injective)
open scoped UpperHalfPlane

/-- A translate of a real-line lift has compact parameter preimages
of compact subsets of the plane cover. -/
theorem isCompact_preimage_of_lift {X : Surface} {g : X.group}
    (a : AxisData X g) (G : C(ℝ, ℍ))
    (hG : ∀ t : ℝ, G (t + 1) = (g : ℍ ≃ᵢ ℍ) (G t)) (k : X.group)
    {A : Set ℍ} (hA : IsCompact A) :
    IsCompact ((fun t => (k : ℍ ≃ᵢ ℍ) (G t)) ⁻¹' A) := by
  let H (t : ℝ) := (k : ℍ ≃ᵢ ℍ) (G t)
  let B := {d : X.group | ∃ z ∈ G '' Icc (0 : ℝ) 1, (d : ℍ ≃ᵢ ℍ) z ∈ A}
  have hB : B.Finite := finite_deck_hits X (isCompact_Icc.image G.continuous) hA
  let f (n : ℤ) := k * g ^ n
  let N := f ⁻¹' B
  have hf : Function.Injective f := fun _ _ h => powers_injective a (mul_left_cancel h)
  have hN : N.Finite := Set.Finite.preimage hf.injOn hB
  have hcover : H ⁻¹' A ⊆ ⋃ n ∈ N, Icc (n : ℝ) (n + 1) := by
    intro t ht
    obtain ⟨u, n, hu, rfl⟩ := reduce_period 0 t
    rw [zero_add] at hu
    have hn : n ∈ N := by
      refine ⟨G u, ⟨u, ⟨hu.1, hu.2.le⟩, rfl⟩, ?_⟩
      change ((k * g ^ n : X.group) : ℍ ≃ᵢ ℍ) (G u) ∈ A
      change (k : ℍ ≃ᵢ ℍ) (G (u + (n : ℝ))) ∈ A at ht
      rw [Subgroup.coe_mul, IsometryEquiv.mul_apply, ← lift_add_int G hG]
      exact ht
    exact mem_iUnion₂.mpr ⟨n, hn, ⟨by linarith only [hu.1], by linarith only [hu.2]⟩⟩
  have hH : Continuous H := (k : ℍ ≃ᵢ ℍ).continuous.comp G.continuous
  exact (hN.isCompact_biUnion (fun _ _ => isCompact_Icc)).of_isClosed_subset
    (hA.isClosed.preimage hH) hcover

end Bolza.G4TorusSidesProperLift
