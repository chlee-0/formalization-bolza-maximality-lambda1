/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BolzaFN.SegmentLength
public import Bolza.ThetaFamily.DoubleAtlasCuffPair
import Bolza.HyperbolicPolygons.Uniqueness
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BolzaFN.DevelopSegments

open HyperbolicPants.Gluing
open HyperbolicPolygons.Hexagon HyperbolicPolygons.Uniqueness
open PaperSkeleton.Reference (BolzaWitness)
open Segments (H endpoint)
open ThetaFamily.CuffCircle (cuffParam period)
open ThetaFamily.DoubleAtlasCuffPair (cyclic_cuff_cosh_le)

private theorem half_length (i : Fin 3) : H.length (cuffIndex i) = a := by
  change (HyperbolicPants.Lengths.hexagon lengths.val lengths.property).length (cuffIndex i) = a
  rw [HyperbolicPants.Lengths.hexagon_length, Bolza.PaperSkeleton.BolzaFN.lengths_eq]
  ring

private theorem seam_cosh (i : Fin 3) : Real.cosh (H.length (seamIndex i)) = D := by
  have h := hexagon_cosine (rotate H (cuffIndex i))
  have h₂ : cuffIndex i + 2 = cuffIndex (i + 1) := by fin_cases i <;> decide +kernel
  have h₄ : cuffIndex i + 4 = cuffIndex (i + 2) := by fin_cases i <;> decide +kernel
  simp only [rotate_length, add_zero, h₂, h₄, half_length] at h
  apply seam_of_hexagon
  change Real.cosh (H.length (cuffIndex i + 1)) * Real.sinh a ^ 2 =
    Real.cosh a + Real.cosh a * Real.cosh a
  nlinarith only [h]

/-- The two marked cuff points in the equilateral pants satisfy the
algebraic distance bound used by the rigidity tests. -/
theorem model_cuff_cosh_le (i : Fin 3) {x y : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ a) :
    Real.cosh (dist
      (cuffParam H i ((a + x : ℝ) : AddCircle (period H i)))
      (cuffParam H (i + 1) (y : AddCircle (period H (i + 1))))) ≤ F x y := by
  simpa only [half_length, seam_cosh, F] using
    cyclic_cuff_cosh_le H i (x := x) (y := y) (by rwa [half_length]) (by rwa [half_length])

private theorem shift_index {v k : ℝ} (hv : |v| ≤ a / 2) (hk : Shift v k) :
    ∃ m : ℤ, (m : ℝ) * a = k ∧ |v + k| ≤ a := by
  have ⟨hv₀, hv₁⟩ := abs_le.mp hv
  rcases hk with rfl | ⟨h, rfl⟩ | ⟨h, rfl⟩
  · exact ⟨0, by simp, by rw [add_zero]; linarith only [hv, a_pos]⟩
  · refine ⟨-1, by simp, abs_le.mpr ⟨?_, ?_⟩⟩
    · linarith only [h]
    · linarith only [hv₁, a_pos]
  · refine ⟨1, by simp, abs_le.mpr ⟨?_, ?_⟩⟩
    · linarith only [hv₀, a_pos]
    · linarith only [h]

private theorem cyclic_or_reverse (i j : Fin 3) (hij : i ≠ j) :
    j = i + 1 ∨ i = j + 1 := by
  fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | decide +kernel

/-- Each permitted signed test has the corresponding pair of native paths,
with the same fixed endpoints on both copies of the pants. -/
theorem develop_segments : Segments.DevelopSegments := by
  intro r hr i j hij k hk
  obtain ⟨m, hm, hshift⟩ := shift_index (hr j) hk
  have hi : |r i| ≤ a := by linarith only [hr i, a_pos]
  rcases cyclic_or_reverse i j hij with h | h
  · subst j
    apply SegmentLength.segment_of_cosh_dist 1 m
    simpa only [endpoint, Int.cast_one, one_mul, hm, add_comm (r i) a] using
      model_cuff_cosh_le i hi hshift
  · subst i
    apply SegmentLength.segment_of_cosh_dist 0 (m + 1)
    rw [dist_comm, F_swap]
    simpa only [endpoint, Int.cast_zero, Int.cast_one, Int.cast_add, zero_mul, one_mul, add_zero,
      add_mul, hm, show r j + (k + a) = a + (r j + k) by ring] using
      model_cuff_cosh_le j hshift hi

/-- The equal-cuff realization is the remaining input to the centre
identification along the developed-segment route. -/
theorem c7_of_equal_cuffs {B : BolzaWitness} (hc : EqualCuffs B) : C7 B :=
  Segments.of_segments hc develop_segments

#print axioms model_cuff_cosh_le
#print axioms develop_segments
#print axioms c7_of_equal_cuffs

end Bolza.PaperSkeleton.BolzaFN.DevelopSegments
