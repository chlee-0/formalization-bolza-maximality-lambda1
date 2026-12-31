/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.IncidentSeamChords
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.SeamChordTrace

open Set Topology ThinPartNativeHalfspaces
open scoped UpperHalfPlane

private def chordCoordinate (p q w : ℍ) : ℝ :=
  ((coordinates q).1 - (coordinates p).1) * ((coordinates w).1 - (coordinates p).1) +
  ((coordinates q).2 - (coordinates p).2) * ((coordinates w).2 - (coordinates p).2)

private def chordScale (p q : ℍ) : ℝ :=
  ((coordinates q).1 - (coordinates p).1) ^ 2 + ((coordinates q).2 - (coordinates p).2) ^ 2

private theorem chordCoordinate_continuous (p q : ℍ) : Continuous (chordCoordinate p q) := by
  have h₁ := continuous_fst.comp coordinates_continuous
  have h₂ := continuous_snd.comp coordinates_continuous
  exact (continuous_const.mul (h₁.sub continuous_const)).add
    (continuous_const.mul (h₂.sub continuous_const))

private theorem chordScale_pos {p q : ℍ} (hne : p ≠ q) : 0 < chordScale p q := by
  unfold chordScale
  by_cases h₁ : (coordinates q).1 = (coordinates p).1
  · have h₂ : (coordinates q).2 ≠ (coordinates p).2 := fun h =>
      hne (coordinates_injective (Prod.ext h₁.symm h.symm))
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr h₂))
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr h₁)) (sq_nonneg _)

private theorem chordCoordinate_pathPoint (p q : ℍ) (t : unitInterval) :
    chordCoordinate p q (pathPoint p q t) = chordScale p q * t.val := by
  unfold chordCoordinate chordScale
  rw [coordinates_pathPoint]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- A continuous parametrization confined to the closed chord and
joining its two feet traverses the entire chord. -/
theorem range_eq_of_endpoints_on_chord (g : C(unitInterval, ℍ)) {p q : ℍ} (hne : p ≠ q)
    (h₀ : g 0 = p) (h₁ : g 1 = q) (hsub : range g ⊆ range (pathPoint p q)) :
    range g = range (pathPoint p q) := by
  refine Subset.antisymm hsub ?_
  rintro _ ⟨t, rfl⟩
  let f := chordCoordinate p q ∘ g
  have hf : Continuous f := (chordCoordinate_continuous p q).comp g.continuous
  have hleft : f 0 = 0 := by
    change chordCoordinate p q (g 0) = 0
    rw [h₀]
    simp [chordCoordinate]
  have hright : f 1 = chordScale p q := by
    change chordCoordinate p q (g 1) = chordScale p q
    rw [h₁]
    unfold chordCoordinate chordScale
    ring
  have ht : chordScale p q * t.val ∈ Icc (f 0) (f 1) := by
    rw [hleft, hright]
    exact ⟨mul_nonneg (chordScale_pos hne).le t.property.1,
      mul_le_of_le_one_right (chordScale_pos hne).le t.property.2⟩
  obtain ⟨s, hs⟩ := intermediate_value_univ 0 1 hf ht
  obtain ⟨u, hu⟩ := hsub (mem_range_self s)
  have hval : chordScale p q * u.val = chordScale p q * t.val :=
    (chordCoordinate_pathPoint p q u).symm.trans ((congrArg (chordCoordinate p q) hu).trans hs)
  have he : u = t := Subtype.ext (mul_left_cancel₀ (chordScale_pos hne).ne' hval)
  exact ⟨s, hu.symm.trans (congrArg (pathPoint p q) he)⟩

end Bolza.PaperSkeleton.MetricPants.SeamChordTrace
