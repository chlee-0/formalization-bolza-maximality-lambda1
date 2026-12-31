/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A closed triangle with its full boundary identified with a closed disk and its circle. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.R2EOctagonBelyiSide.DiskModel

open Bornology Filter Metric Set Topology

def triangle : Set ℂ := {z | 0 ≤ z.re ∧ z.re ≤ z.im ∧ z.im ≤ 1}

theorem triangle_closed : IsClosed triangle :=
  (isClosed_le continuous_const Complex.continuous_re).inter
    ((isClosed_le Complex.continuous_re Complex.continuous_im).inter
      (isClosed_le Complex.continuous_im continuous_const))

theorem triangle_convex : Convex ℝ triangle := by
  intro z hz w hw s t hs ht hsum
  change 0 ≤ (s • z + t • w).re ∧
    (s • z + t • w).re ≤ (s • z + t • w).im ∧ (s • z + t • w).im ≤ 1
  simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero, zero_add]
  refine ⟨add_nonneg (mul_nonneg hs hz.1) (mul_nonneg ht hw.1),
    add_le_add (mul_le_mul_of_nonneg_left hz.2.1 hs) (mul_le_mul_of_nonneg_left hw.2.1 ht), ?_⟩
  calc
    s * z.im + t * w.im ≤ s * 1 + t * 1 :=
      add_le_add (mul_le_mul_of_nonneg_left hz.2.2 hs) (mul_le_mul_of_nonneg_left hw.2.2 ht)
    _ = 1 := by simpa only [mul_one] using hsum

theorem triangle_subset_closedBall : triangle ⊆ closedBall (0 : ℂ) 2 := by
  intro z hz
  have hzr : z.re ^ 2 ≤ (1 : ℝ) ^ 2 :=
    (sq_le_sq₀ hz.1 zero_le_one).mpr (hz.2.1.trans hz.2.2)
  have hzi : z.im ^ 2 ≤ (1 : ℝ) ^ 2 :=
    (sq_le_sq₀ (hz.1.trans hz.2.1) zero_le_one).mpr hz.2.2
  apply mem_closedBall_zero_iff.mpr
  apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
  rw [Complex.sq_norm, Complex.normSq_apply]
  nlinarith only [hzr, hzi]

private theorem strict_mem_interior {z : ℂ} (hR : 0 < z.re) (hD : z.re < z.im) (hI : z.im < 1) :
    z ∈ interior triangle := by
  let U : Set ℂ := {z | 0 < z.re ∧ z.re < z.im ∧ z.im < 1}
  have hU : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt Complex.continuous_re Complex.continuous_im).inter
        (isOpen_lt Complex.continuous_im continuous_const))
  exact mem_interior_iff_mem_nhds.mpr
    (mem_of_superset (hU.mem_nhds ⟨hR, hD, hI⟩)
      (fun _ h => ⟨h.1.le, h.2.1.le, h.2.2.le⟩))

theorem mem_triangle_interior_iff {z : ℂ} :
    z ∈ interior triangle ↔ 0 < z.re ∧ z.re < z.im ∧ z.im < 1 := by
  refine ⟨?_, fun h => strict_mem_interior h.1 h.2.1 h.2.2⟩
  intro hz
  have hle : z ∈ triangle := interior_subset hz
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
  let t := δ / 2
  have ht : 0 < t := by dsimp [t]; linarith only [hδ]
  have htδ : t < δ := by dsimp [t]; linarith only [hδ]
  have small {d : ℂ} (hd : ‖d‖ = t) : z + d ∈ triangle := by
    apply hsub
    rw [mem_ball, dist_eq_norm, show z + d - z = d by ring, hd]
    exact htδ
  have hr : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
  have hi : ‖(t : ℂ) * Complex.I‖ = t := by rw [norm_mul, hr, Complex.norm_I, mul_one]
  have hmoveR := (small (d := -(t : ℂ)) (by rw [norm_neg, hr])).1
  have hmoveD := (small (d := -((t : ℂ) * Complex.I)) (by rw [norm_neg, hi])).2.1
  have hmoveI := (small hi).2.2
  simp only [Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, zero_mul, sub_zero, mul_one, add_zero] at hmoveR hmoveD hmoveI
  exact ⟨by linarith only [hmoveR, ht], by linarith only [hmoveD, ht],
    by linarith only [hmoveI, ht]⟩

theorem mem_triangle_frontier_iff {z : ℂ} (hz : z ∈ triangle) :
    z ∈ frontier triangle ↔ z.re = 0 ∨ z.re = z.im ∨ z.im = 1 := by
  rw [triangle_closed.frontier_eq]
  constructor
  · intro h
    rcases lt_or_eq_of_le hz.1 with hr | hr
    · rcases lt_or_eq_of_le hz.2.1 with hd | hd
      · rcases lt_or_eq_of_le hz.2.2 with hi | hi
        · exact (h.2 (mem_triangle_interior_iff.mpr ⟨hr, hd, hi⟩)).elim
        · exact Or.inr (Or.inr hi)
      · exact Or.inr (Or.inl hd)
    · exact Or.inl hr.symm
  · rintro (hr | hd | hi)
    · exact ⟨hz, fun h => (mem_triangle_interior_iff.mp h).1.ne' hr⟩
    · exact ⟨hz, fun h => (mem_triangle_interior_iff.mp h).2.1.ne hd⟩
    · exact ⟨hz, fun h => (mem_triangle_interior_iff.mp h).2.2.ne hi⟩

theorem triangle_disk_exists :
    ∃ e : ℂ ≃ₜ ℂ, e '' triangle = closedBall 0 1 ∧ e '' frontier triangle = sphere 0 1 := by
  have hne : (interior triangle).Nonempty := by
    refine ⟨⟨1 / 4, 1 / 2⟩, (mem_triangle_interior_iff).mpr ?_⟩
    norm_num
  have hb : IsBounded triangle := isBounded_closedBall.subset triangle_subset_closedBall
  obtain ⟨e, _, hc, hf⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall triangle_convex hne hb
  rw [triangle_closed.closure_eq] at hc
  exact ⟨e, hc, hf⟩

def diskModel : triangle ≃ₜ closedBall (0 : ℂ) 1 :=
  ((Classical.choose triangle_disk_exists).image triangle).trans
    (Homeomorph.setCongr (Classical.choose_spec triangle_disk_exists).1)

theorem diskModel_frontier_iff (z : triangle) :
    (diskModel z : ℂ) ∈ sphere 0 1 ↔ (z : ℂ) ∈ frontier triangle := by
  let e := Classical.choose triangle_disk_exists
  change e (z : ℂ) ∈ sphere 0 1 ↔ (z : ℂ) ∈ frontier triangle
  rw [← (Classical.choose_spec triangle_disk_exists).2]
  constructor
  · rintro ⟨w, hw, he⟩
    exact e.injective he ▸ hw
  · intro hz
    exact ⟨(z : ℂ), hz, rfl⟩

end Bolza.R2EOctagonBelyiSide.DiskModel
