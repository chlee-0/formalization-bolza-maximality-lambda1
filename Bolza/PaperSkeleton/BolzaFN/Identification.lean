/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BolzaFN.Systolic
public import Bolza.PaperSkeleton.BolzaFN.Base
public import Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.ClosedDoubleGeometry
public import Bolza.PaperSkeleton.WitnessComparison
public import Bolza.R2TriangleMap.TauCetiBolzaWitness
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! C7 at the reference surface. Unmarked isometry suffices here.
An oriented marking for a WP comparison is a separate target. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BolzaFN

open Model (GenusTwo Isometric systole)
open Reference (BolzaWitness surface)
open Theta (Triple ThetaDecomposition twist)
open ThetaFamily.Symmetry.ClosedDoubleFamily (closedDoubleFamily)
open ThetaFamily.Symmetry.SurfaceSymmetries (closedDouble_signed_permutation)
open ThetaFamily.Symmetry.IntegerTwists (closedDouble_integer_twist)
open R2TriangleMap.TauCetiBolzaWitness (bolzaWitness)

/-- Center each labelled cuff without sorting or changing the decomposition. -/
theorem center (t : Triple) :
    ∃ r : Triple, Centered r ∧
      Isometric (closedDoubleFamily lengths t).val
        (closedDoubleFamily lengths (twice r)).val := by
  let n (i : Fin 3) : ℤ := ⌊t i / (2 * a) + 1 / 2⌋
  let r : Triple := fun i => (t i - (n i : ℝ) * (2 * a)) / 2
  have ha : 0 < 2 * a := length_pos
  refine ⟨r, ?_, ?_⟩
  · intro i
    have lo : (n i : ℝ) ≤ t i / (2 * a) + 1 / 2 := Int.floor_le _
    have hi : t i / (2 * a) + 1 / 2 < (n i : ℝ) + 1 := Int.lt_floor_add_one _
    have low := (le_div_iff₀ ha).mp (show (n i : ℝ) - 1 / 2 ≤ t i / (2 * a) by linarith)
    have high := (div_lt_iff₀ ha).mp (show t i / (2 * a) < (n i : ℝ) + 1 / 2 by linarith)
    change |(t i - (n i : ℝ) * (2 * a)) / 2| ≤ a / 2
    rw [abs_le]
    constructor <;> linarith
  · have he : twice r = fun i => t i - (n i : ℝ) * lengths.val i := by
      funext i
      rw [lengths_eq]
      dsimp only [twice, r]
      ring
    rw [he]
    exact closedDouble_integer_twist lengths t n

theorem of_centered {B : BolzaWitness} {r : Triple} (hr : Centered r)
    (hi : Isometric (surface B) (closedDoubleFamily lengths (twice r)).val)
    (hm : ModelArcs r) : C7 B := by
  have hs := reference_lower B
  rw [systole_eq hi] at hs
  obtain ⟨e, he, ht⟩ := rigidity_of_systole hr hm hs
  rw [ht] at hi
  exact of_signed he hi

/-- A model-only provider. It can be restricted to the representative in
of_centered if one has the concrete segments just for that representative. -/
def AllModelArcs : Prop := ∀ r : Triple, Centered r → ModelArcs r

theorem of_equal_cuffs {B : BolzaWitness} (hc : EqualCuffs B)
    (hm : AllModelArcs) : C7 B := by
  obtain ⟨t, ht⟩ := hc
  obtain ⟨r, hr, hi⟩ := center t
  exact of_centered hr (ht.trans hi) (hm r hr)

/-- Concrete output for the project's fixed reference witness. -/
theorem theta_PB {B : BolzaWitness} (hc : EqualCuffs B) (hm : AllModelArcs) :
    Isometric (closedDoubleFamily lengths (fun _ => Real.arcosh T)).val
      (surface bolzaWitness) := by
  have h : C7 bolzaWitness := (of_equal_cuffs hc hm).at_tauCeti
  unfold C7 at h
  have he : twist point = fun _ => Real.arcosh T := by
    rw [point_twist]
    funext i
    change 1 * (2 * (Real.arcosh T / 2)) = Real.arcosh T
    ring
  rw [he] at h
  exact h

end Bolza.PaperSkeleton.BolzaFN
