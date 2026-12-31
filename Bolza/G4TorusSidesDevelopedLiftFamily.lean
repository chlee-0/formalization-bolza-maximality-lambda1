/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4TorusSidesSmallerReturn
public import Bolza.G4TorusSidesProperLift
import Bolza.PaperSkeleton.ClosedGeodesicsLoops
import Bolza.PaperSkeleton.Straightening.CrosscutLift
import Bolza.PaperSkeleton.Straightening.Simplicity
import Mathlib.Tactic.Group

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4TorusSidesDevelopedLiftFamily

open Set Topology PaperSkeleton.Model PaperSkeleton.ClosedGeodesics
open PaperSkeleton.ClosedGeodesicsLoops (projection_invariant)
open PaperSkeleton.Straightening.CrosscutLift (lift_add_int)
open PaperSkeleton.Straightening.AxisTranslations (deck_eval_injective)
open PaperSkeleton.Straightening.Simplicity (reduce_period projection_eq_iff_deck)
open G4TorusSidesSmallerReturn (trace)
open G4TorusSidesProperLift (isCompact_preimage_of_lift)
open scoped UpperHalfPlane

variable {X : Surface} {g : X.group}

/-- All deck translates of the given real-line lift, in a common plane
development. -/
def developedLift (e : ℍ ≃ₜ ℂ) (G : C(ℝ, ℍ)) (k : X.group) : C(ℝ, ℂ) :=
  ⟨fun t => e ((k : ℍ ≃ᵢ ℍ) (G t)),
    e.continuous.comp ((k : ℍ ≃ᵢ ℍ).continuous.comp G.continuous)⟩

private theorem right_period_of_meeting (G : C(ℝ, ℍ))
    (hG : ∀ t : ℝ, G (t + 1) = (g : ℍ ≃ᵢ ℍ) (G t))
    (hperiod : InjOn (X.projection ∘ G) (Ico (0 : ℝ) 1))
    (k l : X.group) {s t : ℝ}
    (he : (k : ℍ ≃ᵢ ℍ) (G s) = (l : ℍ ≃ᵢ ℍ) (G t)) :
    ∃ n : ℤ, k = l * g ^ n := by
  obtain ⟨u, m, hu, rfl⟩ := reduce_period 0 s
  obtain ⟨v, n, hv, rfl⟩ := reduce_period 0 t
  rw [zero_add] at hu hv
  rw [lift_add_int G hG u m, lift_add_int G hG v n] at he
  have hh := congrArg X.projection he
  simp only [projection_invariant] at hh
  have huv : u = v := hperiod hu hv hh
  subst v
  have he' : k * g ^ m = l * g ^ n := deck_eval_injective X (G u) (by
    simpa only [Subgroup.coe_mul, IsometryEquiv.mul_apply] using he)
  exact ⟨n - m, by
    calc
      k = (k * g ^ m) * (g ^ m)⁻¹ := by group
      _ = l * g ^ (n - m) := by rw [he', zpow_sub, mul_assoc]⟩

private theorem subset_of_developed_lifts_meeting (e : ℍ ≃ₜ ℂ) (G : C(ℝ, ℍ))
    (hG : ∀ t : ℝ, G (t + 1) = (g : ℍ ≃ᵢ ℍ) (G t))
    (hperiod : InjOn (X.projection ∘ G) (Ico (0 : ℝ) 1))
    {k l : X.group} {s t : ℝ} (he : developedLift e G k s = developedLift e G l t) :
    range (developedLift e G k) ⊆ range (developedLift e G l) := by
  obtain ⟨n, hn⟩ := right_period_of_meeting G hG hperiod k l (e.injective he)
  rintro _ ⟨w, rfl⟩
  refine ⟨w + (n : ℝ), ?_⟩
  change e ((l : ℍ ≃ᵢ ℍ) (G (w + (n : ℝ)))) = e ((k : ℍ ≃ᵢ ℍ) (G w))
  rw [lift_add_int G hG, hn, Subgroup.coe_mul, IsometryEquiv.mul_apply]

/-- Two lifts of the same simple trace have either identical images
or disjoint images. -/
theorem developed_lifts_equal_or_disjoint (e : ℍ ≃ₜ ℂ) (G : C(ℝ, ℍ))
    (hG : ∀ t : ℝ, G (t + 1) = (g : ℍ ≃ᵢ ℍ) (G t))
    (hperiod : InjOn (X.projection ∘ G) (Ico (0 : ℝ) 1)) (k l : X.group) :
    range (developedLift e G k) = range (developedLift e G l) ∨
      Disjoint (range (developedLift e G k)) (range (developedLift e G l)) := by
  by_cases hd : Disjoint (range (developedLift e G k)) (range (developedLift e G l))
  · exact Or.inr hd
  · obtain ⟨z, ⟨s, hs⟩, ⟨t, ht⟩⟩ := not_disjoint_iff_nonempty_inter.mp hd
    have he := hs.trans ht.symm
    exact Or.inl (Subset.antisymm (subset_of_developed_lifts_meeting e G hG hperiod he)
      (subset_of_developed_lifts_meeting e G hG hperiod he.symm))

theorem isCompact_preimage_developedLift (a : AxisData X g) (e : ℍ ≃ₜ ℂ) (G : C(ℝ, ℍ))
    (hG : ∀ t : ℝ, G (t + 1) = (g : ℍ ≃ᵢ ℍ) (G t))
    (k : X.group) (A : Set ℂ) (hA : IsCompact A) :
    IsCompact (developedLift e G k ⁻¹' A) :=
  isCompact_preimage_of_lift a G hG k (e.isCompact_preimage.mpr hA)

/-- The developed lift family is the full inverse image of its native
trace, including every translate. -/
theorem developed_trace_eq_preimage (e : ℍ ≃ₜ ℂ) (G : C(ℝ, ℍ)) :
    trace (developedLift (X := X) e G) = (X.projection ∘ e.symm) ⁻¹' range (X.projection ∘ G) := by
  ext z
  constructor
  · intro hz
    obtain ⟨k, t, rfl⟩ := mem_iUnion.mp hz
    refine ⟨t, ?_⟩
    change X.projection (G t) = X.projection (e.symm (e ((k : ℍ ≃ᵢ ℍ) (G t))))
    rw [e.symm_apply_apply, projection_invariant]
  · rintro ⟨t, ht⟩
    have he : X.projection (G t) = X.projection (e.symm z) := ht
    obtain ⟨k, hk⟩ := (projection_eq_iff_deck X _ _).mp he
    exact mem_iUnion.mpr ⟨k, t, (congrArg e hk).trans (e.apply_symm_apply z)⟩

end Bolza.G4TorusSidesDevelopedLiftFamily
