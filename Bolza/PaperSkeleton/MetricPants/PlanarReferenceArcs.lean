/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.PlanarEnds

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.PlanarReferenceArcs

open Set Metric Topology
open PaperSkeleton.Theta (pantsRegion)
open MetricPants.PlanarEnds MetricPants.EndComparison
open ThinPartFermi (Plane)

abbrev OpenUnit := Ioo (0 : ℝ) 1

def ordinate (i : Fin 3) (t : ℝ) : ℝ :=
  (![-3, -1 / 2, 3 / 2] : Fin 3 → ℝ) i + (![3 / 2, 1, 3 / 2] : Fin 3 → ℝ) i * t

private theorem axis_interior {x : ℝ} (h₀ : |x| < 3) (h₁ : 1 / 2 < |x + 1|)
    (h₂ : 1 / 2 < |x - 1|) : (x, 0) ∈ interior pantsRegion := by
  apply (interior_iff (x, 0)).mpr
  intro i
  fin_cases i
  · change 0 < gap 0 (x, 0)
    simp only [gap, if_pos rfl, Prod.norm_def, Real.norm_eq_abs, abs_zero, max_eq_left (abs_nonneg x)]
    exact sub_pos.mpr h₀
  · change 0 < gap 1 (x, 0)
    have h : ‖((x, 0) : Plane) - (-1, 0)‖ = |x + 1| := by
      simp [Prod.norm_def, Real.norm_eq_abs, sub_neg_eq_add, max_eq_left (abs_nonneg (x + 1))]
    rw [show gap 1 (x, 0) = ‖((x, 0) : Plane) - (-1, 0)‖ - 1 / 2 by
      norm_num [gap, ThetaFamily.DoublePlanarCollar.center], h]
    exact sub_pos.mpr h₁
  · change 0 < gap 2 (x, 0)
    have h : ‖((x, 0) : Plane) - (1, 0)‖ = |x - 1| := by
      simp [Prod.norm_def, Real.norm_eq_abs, max_eq_left (abs_nonneg (x - 1))]
    rw [show gap 2 (x, 0) = ‖((x, 0) : Plane) - (1, 0)‖ - 1 / 2 by
      norm_num [gap, ThetaFamily.DoublePlanarCollar.center], h]
    exact sub_pos.mpr h₂

private theorem ordinate_interior (i : Fin 3) (t : OpenUnit) :
    (ordinate i t.val, 0) ∈ interior pantsRegion := by
  have h₀ : 0 < t.val := t.property.1
  have h₁ : t.val < 1 := t.property.2
  apply axis_interior
  · apply abs_lt.mpr
    fin_cases i <;> norm_num [ordinate] <;> constructor <;> linarith
  · fin_cases i
    · exact (by norm_num [ordinate] <;> linarith : 1 / 2 < -(ordinate 0 t.val + 1))
        |>.trans_le (neg_le_abs _)
    · exact (by norm_num [ordinate] <;> linarith : 1 / 2 < ordinate 1 t.val + 1)
        |>.trans_le (le_abs_self _)
    · exact (by norm_num [ordinate] <;> linarith : 1 / 2 < ordinate 2 t.val + 1)
        |>.trans_le (le_abs_self _)
  · fin_cases i
    · exact (by norm_num [ordinate] <;> linarith : 1 / 2 < -(ordinate 0 t.val - 1))
        |>.trans_le (neg_le_abs _)
    · exact (by norm_num [ordinate] <;> linarith : 1 / 2 < -(ordinate 1 t.val - 1))
        |>.trans_le (neg_le_abs _)
    · exact (by norm_num [ordinate] <;> linarith : 1 / 2 < ordinate 2 t.val - 1)
        |>.trans_le (le_abs_self _)

@[no_expose]
def planarArc (i : Fin 3) : C(OpenUnit, interior pantsRegion) :=
  ⟨fun t => ⟨(ordinate i t.val, 0), ordinate_interior i t⟩,
    ((continuous_const.add (continuous_const.mul continuous_subtypeVal)).prodMk continuous_const).subtype_mk _⟩

theorem planarArc_injective (i : Fin 3) : Function.Injective (planarArc i) := by
  intro t u he
  apply Subtype.ext
  have h : ordinate i t.val = ordinate i u.val :=
    congrArg (fun p : interior pantsRegion => p.val.1) he
  fin_cases i <;> norm_num [ordinate] at h <;> linarith

theorem planarArc_pairwise_disjoint :
    Pairwise fun i j => Disjoint (range (planarArc i)) (range (planarArc j)) := by
  intro i j hne
  apply disjoint_left.mpr
  rintro p ⟨s, hs⟩ ⟨t, ht⟩
  have he : ordinate i s.val = ordinate j t.val :=
    congrArg (fun p : interior pantsRegion => p.val.1) (hs.trans ht.symm)
  have hs₀ : 0 < s.val := s.property.1
  have hs₁ : s.val < 1 := s.property.2
  have ht₀ : 0 < t.val := t.property.1
  have ht₁ : t.val < 1 := t.property.2
  fin_cases i <;> fin_cases j <;> first
    | exact hne rfl
    | norm_num [ordinate] at he
      linarith

private theorem gapAlong_continuous (i j : Fin 3) :
    Continuous (fun t : ℝ => gap j (ordinate i t, 0)) := by
  unfold gap ordinate
  split <;> fun_prop

private theorem gapAlong_start (i : Fin 3) : gap i (ordinate i 0, 0) = 0 := by
  fin_cases i <;>
    norm_num [gap, ordinate, ThetaFamily.DoublePlanarCollar.center, Prod.norm_def, Real.norm_eq_abs]

private theorem gapAlong_end (i : Fin 3) : gap (i + 1) (ordinate i 1, 0) = 0 := by
  fin_cases i <;>
    norm_num [gap, ordinate, ThetaFamily.DoublePlanarCollar.center, Prod.norm_def, Real.norm_eq_abs]

private theorem near_end_of_gap_zero (i j : Fin 3) (r : Width) (s : ℝ)
    (hs : gap j (ordinate i s, 0) = 0) :
    ∃ ε > 0, ∀ t : OpenUnit, dist t.val s < ε → planarArc i t ∈ planarTail r j := by
  have hc : ContinuousAt (fun t : ℝ => gap j (ordinate i t, 0)) s :=
    (gapAlong_continuous i j).continuousAt
  obtain ⟨ε, hε, h⟩ := Metric.continuousAt_iff.mp hc
    (min r.val (1 / 16)) (lt_min r.property (by norm_num))
  refine ⟨ε, hε, fun t ht => ?_⟩
  change gap j (ordinate i t.val, 0) < min r.val (1 / 16)
  exact (le_abs_self _).trans_lt (by simpa only [Real.dist_eq, hs, sub_zero] using h ht)

theorem planarArc_near_start (i : Fin 3) (r : Width) :
    ∃ ε > 0, ∀ t : OpenUnit, t.val < ε → planarArc i t ∈ planarTail r i := by
  obtain ⟨ε, hε, h⟩ := near_end_of_gap_zero i i r 0 (gapAlong_start i)
  exact ⟨ε, hε, fun t ht => h t (by rwa [Real.dist_eq, sub_zero, abs_of_nonneg t.property.1.le])⟩

theorem planarArc_near_end (i : Fin 3) (r : Width) :
    ∃ ε > 0, ∀ t : OpenUnit, 1 - ε < t.val → planarArc i t ∈ planarTail r (i + 1) := by
  obtain ⟨ε, hε, h⟩ := near_end_of_gap_zero i (i + 1) r 1 (gapAlong_end i)
  exact ⟨ε, hε, fun t ht => h t (by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr t.property.2)]
    linarith)⟩

end Bolza.PaperSkeleton.MetricPants.PlanarReferenceArcs
