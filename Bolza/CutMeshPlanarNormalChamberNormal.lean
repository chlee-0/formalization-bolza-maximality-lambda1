/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalDiskChambers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalChamberNormal

open Set Topology
open CutMeshPlanarNormalChordLine CutMeshPlanarNormalChordAffine CutMeshPlanarNormalDiskChambers

theorem continuous_signedSide (p q : ℂ) (s : Bool) : Continuous (signedSide p q s) := by
  cases s
  · exact (chordSide_continuous p q).neg
  · exact chordSide_continuous p q

theorem signedSide_affine (p q x y : ℂ) (s : Bool) (a b : ℝ) (hab : a + b = 1) :
    signedSide p q s (a • x + b • y) = a * signedSide p q s x + b * signedSide p q s y := by
  have h := chordSide_affine_combination p q x y a b hab
  cases s
  · change -chordSide p q (a • x + b • y) = a * (-chordSide p q x) + b * (-chordSide p q y)
    rw [h] <;> ring
  · exact h

private theorem chordSide_shift {p q : ℂ} (hpq : p ≠ q) (z : ℂ) (t : ℝ) :
    chordSide p q (z + t • ((q - p) * Complex.I)) = chordSide p q z + t := by
  have hqp : q - p ≠ 0 := sub_ne_zero.mpr hpq.symm
  have h : (z + t • ((q - p) * Complex.I) - p) / (q - p) =
      (z - p) / (q - p) + (t : ℂ) * Complex.I := by
    rw [show z + t • ((q - p) * Complex.I) - p = (z - p) + (q - p) * ((t : ℂ) * Complex.I) by
      rw [Complex.real_smul]
      ring]
    rw [add_div, mul_comm (q - p), mul_div_cancel_right₀ _ hqp]
  rw [chordSide, h, Complex.add_im]
  simp [chordSide, Complex.mul_im]

/-- Step a real amount in the positive normal direction of the signed secant. -/
theorem exists_signedSide_normal {p q : ℂ} (hpq : p ≠ q) (s : Bool) :
    ∃ n : ℂ, ∀ z : ℂ, ∀ t : ℝ, signedSide p q s (z + t • n) = signedSide p q s z + t := by
  cases s
  · refine ⟨-((q - p) * Complex.I), fun z t => ?_⟩
    have h := chordSide_shift hpq z (-t)
    rw [neg_smul, ← smul_neg] at h
    change -chordSide p q (z + t • -((q - p) * Complex.I)) = -chordSide p q z + t
    rw [h] <;> ring
  · exact ⟨(q - p) * Complex.I, chordSide_shift hpq⟩

theorem interior_signed_halfPlane {p q : ℂ} (hpq : p ≠ q) (s : Bool) (r : ℝ) :
    interior {z : ℂ | r ≤ signedSide p q s z} = {z : ℂ | r < signedSide p q s z} := by
  have hsub : {z : ℂ | r < signedSide p q s z} ⊆ {z : ℂ | r ≤ signedSide p q s z} := by
    intro z hz
    change r < signedSide p q s z at hz
    change r ≤ signedSide p q s z
    exact hz.le
  refine Subset.antisymm ?_ (interior_maximal hsub
    (isOpen_lt continuous_const (continuous_signedSide p q s)))
  intro z hz
  have hle : r ≤ signedSide p q s z := interior_subset hz
  change r < signedSide p q s z
  by_contra! h
  have he : signedSide p q s z = r := le_antisymm h hle
  obtain ⟨n, hn⟩ := exists_signedSide_normal hpq s
  let U : Set ℝ := (fun t : ℝ => z + t • n) ⁻¹' interior {x : ℂ | r ≤ signedSide p q s x}
  have hU : IsOpen U := isOpen_interior.preimage (continuous_const.add (continuous_id.smul continuous_const))
  have h0 : (0 : ℝ) ∈ U := by
    change z + (0 : ℝ) • n ∈ interior {x : ℂ | r ≤ signedSide p q s x}
    simpa only [zero_smul, add_zero] using hz
  have h0cl : (0 : ℝ) ∈ closure (Iio 0) := by rw [closure_Iio] <;> exact le_rfl
  obtain ⟨t, htU, ht⟩ := mem_closure_iff.mp h0cl U hU h0
  have ht' : t < 0 := ht
  have hmem : z + t • n ∈ interior {x : ℂ | r ≤ signedSide p q s x} := htU
  have hh : r ≤ signedSide p q s (z + t • n) := interior_subset hmem
  rw [hn, he] at hh
  linarith only [hh, ht']

end Bolza.CutMeshPlanarNormalChamberNormal
