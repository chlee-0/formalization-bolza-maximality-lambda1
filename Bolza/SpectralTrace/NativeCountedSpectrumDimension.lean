/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartAmbientWeakGraph
import Mathlib.LinearAlgebra.Dimension.Finite

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Bolza.SpectralTrace.NativeCountedSpectrumDimension

open MeasureTheory Set
open scoped UpperHalfPlane InnerProductSpace ENNReal
open ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts

variable {Γ : Subgroup (ℍ ≃ᵢ ℍ)} {h : LocalDisjoint Γ}

private theorem exists_disjoint_open_sets (h : LocalDisjoint Γ) :
    ∃ U : ℕ → Set (Ambient Γ), (∀ n, IsOpen (U n)) ∧
      (∀ n, (U n).Nonempty) ∧ Pairwise (fun i j => Disjoint (U i) (U j)) := by
  let z : ℍ := ⟨Complex.I, by simp⟩
  let e := localChart Γ h z
  let q := ambientProjection Γ z
  have hq : q ∈ e.source := localChart_cover Γ h z
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp e.open_target (e q) (e.map_source hq)
  let a (n : ℕ) := (e q).1 + r * (1 - ((n : ℝ) + 1)⁻¹)
  have ha : StrictMono a := by
    intro i j hij
    have hij' : (i : ℝ) + 1 < (j : ℝ) + 1 := by exact_mod_cast (Nat.add_lt_add_right hij 1)
    have hi : 0 < (i : ℝ) + 1 := by positivity
    have hmul := mul_lt_mul_of_pos_left (sub_lt_sub_left (inv_strictAnti₀ hi hij') 1) hr
    dsimp only [a]
    linarith only [hmul]
  have hlo (n : ℕ) : (e q).1 ≤ a n := by
    have hn : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
      (inv_le_one₀ (by positivity)).mpr (le_add_of_nonneg_left (Nat.cast_nonneg n))
    exact le_add_of_nonneg_right (mul_nonneg hr.le (sub_nonneg.mpr hn))
  have hhi (n : ℕ) : a n < (e q).1 + r := by
    have hn : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
    have hmul : r * (1 - ((n : ℝ) + 1)⁻¹) < r := by
      simpa only [mul_one] using mul_lt_mul_of_pos_left (sub_lt_self (1 : ℝ) hn) hr
    dsimp only [a]
    linarith only [hmul]
  let U (n : ℕ) := e.source ∩ e ⁻¹' (Prod.fst ⁻¹' Ioo (a n) (a (n + 1)))
  refine ⟨U, fun n => e.isOpen_inter_preimage (isOpen_Ioo.preimage continuous_fst), ?_, ?_⟩
  · intro n
    have hn := ha (Nat.lt_succ_self n)
    let x := (a n + a (n + 1)) / 2
    have hx₀ : a n < x := by dsimp only [x]; linarith
    have hx₁ : x < a (n + 1) := by dsimp only [x]; linarith
    let p : Plane := (x, (e q).2)
    have hdist : dist p (e q) < r := by
      rw [dist_eq_norm]
      change ‖(x - (e q).1, (e q).2 - (e q).2)‖ < r
      have hnonneg := sub_nonneg.mpr ((hlo n).trans hx₀.le)
      rw [Prod.norm_def, sub_self, norm_zero, Real.norm_eq_abs, abs_of_nonneg hnonneg, max_eq_left hnonneg]
      linarith [hx₁.trans (hhi (n + 1))]
    have hp : p ∈ e.target := hball hdist
    refine ⟨e.symm p, e.map_target hp, ?_⟩
    change (e (e.symm p)).1 ∈ Ioo (a n) (a (n + 1))
    rw [e.right_inv hp]
    exact ⟨hx₀, hx₁⟩
  · have hd (i j : ℕ) (hij : i < j) : Disjoint (U i) (U j) := by
      apply Set.disjoint_left.mpr
      intro y hyi hyj
      have hi : (e y).1 < a (i + 1) := hyi.2.2
      have hj : a j < (e y).1 := hyj.2.1
      exact (not_lt_of_ge (ha.monotone (Nat.succ_le_of_lt hij))) (hj.trans hi)
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hd i j hlt
    · exact (hd j i hgt).symm

/-- Native volume is positive on disjoint chart strips. Their indicators give infinitely many
linearly independent vectors in the actual scalar L² space. -/
theorem scalar_not_finiteDimensional (ha : AnalyticAction Γ)
    [IsFiniteMeasure (ThinPartAmbientVolume.metricVolume Γ h)] :
    ¬ FiniteDimensional ℝ (ThinPartAmbientWeakGraph.Scalar Γ h) := by
  let ν := ThinPartAmbientVolume.metricVolume Γ h
  obtain ⟨U, hopen, hne, hdis⟩ := exists_disjoint_open_sets h
  let hmeas (n : ℕ) : MeasurableSet (U n) := (hopen n).measurableSet
  let hfin (n : ℕ) : ν (U n) ≠ ∞ := measure_ne_top ν (U n)
  let f (n : ℕ) : ThinPartAmbientWeakGraph.Scalar Γ h :=
    indicatorConstLp 2 (hmeas n) (hfin n) (1 : ℝ)
  have hi (i j : ℕ) : inner ℝ (f i) (f j) = ν.real (U i ∩ U j) :=
    L2.real_inner_indicatorConstLp_one_indicatorConstLp_one (hmeas i) (hmeas j) (hfin i) (hfin j)
  have hn (i : ℕ) : f i ≠ 0 := by
    intro hz
    have hp : 0 < ν.real (U i) := ENNReal.toReal_pos
      (ne_of_gt (ThinPartAmbientVolume.metricVolume_open_positive Γ h ha (U i) (hopen i) (hne i)))
      (hfin i)
    have hh := hi i i
    rw [hz, inner_zero_left, inter_self] at hh
    exact (ne_of_gt hp) hh.symm
  have ho : Pairwise (fun i j => inner ℝ (f i) (f j) = 0) := by
    intro i j hij
    rw [hi, Set.disjoint_iff_inter_eq_empty.mp (hdis hij)]
    simp
  have hli : LinearIndependent ℝ f := linearIndependent_of_ne_zero_of_inner_eq_zero hn ho
  intro hfinite
  letI := hfinite
  exact (Module.Finite.not_linearIndependent_of_infinite (R := ℝ) f) hli

end Bolza.SpectralTrace.NativeCountedSpectrumDimension
