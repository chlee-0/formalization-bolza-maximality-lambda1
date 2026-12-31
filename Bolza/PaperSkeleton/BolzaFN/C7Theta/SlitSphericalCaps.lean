/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BolzaFN.C7Theta.Matching
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitSphericalCaps

open Set Metric
open SphereMarking (Ambient Sphere)

def height (i : Fin 3) (p : Sphere) : ℝ :=
  ![p.val 2 - p.val 1, p.val 0 - p.val 2, p.val 1 - p.val 0] i

def cap (d : ℝ) (i : Fin 3) : Set Sphere := {p | d ≤ height i p}

private theorem continuous_coord (i : Fin 3) : Continuous (fun p : Sphere => p.val i) :=
  (PiLp.continuous_apply (p := 2) (β := fun _ : Fin 3 => ℝ) i).comp continuous_subtypeVal

private theorem continuous_height (i : Fin 3) : Continuous (height i) := by
  fin_cases i
  · exact (continuous_coord 2).sub (continuous_coord 1)
  · exact (continuous_coord 0).sub (continuous_coord 2)
  · exact (continuous_coord 1).sub (continuous_coord 0)

theorem cap_closed (d : ℝ) (i : Fin 3) : IsClosed (cap d i) :=
  isClosed_le continuous_const (continuous_height i)

theorem cap_compact (d : ℝ) (i : Fin 3) : IsCompact (cap d i) := by
  letI sphereCompact : CompactSpace Sphere :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Ambient) 1)
  exact (cap_closed d i).isCompact

private theorem norm_sum (p : Sphere) :
    p.val 0 ^ 2 + p.val 1 ^ 2 + p.val 2 ^ 2 = 1 := by
  have hp := congrArg (fun x : ℝ => x ^ 2) (mem_sphere_zero_iff_norm.mp p.property)
  rw [EuclideanSpace.real_norm_sq_eq] at hp
  simpa [Fin.sum_univ_succ, add_assoc] using hp

private theorem separating_heights {x y z : ℝ}
    (h₀ : 3 / 4 ≤ z - y) (h₁ : 3 / 4 ≤ x - z) (hn : x ^ 2 + y ^ 2 + z ^ 2 = 1) : False := by
  have hxy : (3 / 2 : ℝ) ≤ x - y := by linarith only [h₀, h₁]
  have hsq := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 3 / 2)
    ((by norm_num : (0 : ℝ) ≤ 3 / 2).trans hxy)).mpr hxy
  nlinarith only [hn, hsq, sq_nonneg (x + y), sq_nonneg z]

/-- Caps at height at least 3/4 are disjoint. This leaves room for
nested neighborhoods enclosing the same three slits. -/
theorem caps_disjoint {d : ℝ} (hd : 3 / 4 ≤ d) :
    Pairwise (fun i j : Fin 3 => Disjoint (cap d i) (cap d j)) := by
  intro i j hij
  refine disjoint_left.mpr fun p hi hj => ?_
  have hi' : 3 / 4 ≤ height i p := hd.trans (show d ≤ height i p from hi)
  have hj' : 3 / 4 ≤ height j p := hd.trans (show d ≤ height j p from hj)
  fin_cases i <;> fin_cases j
  all_goals
    first
    | exact (hij rfl).elim
    | exact separating_heights hi' hj' (by linarith only [norm_sum p])
    | exact separating_heights hj' hi' (by linarith only [norm_sum p])

private theorem height_ge_one {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hn : a ^ 2 + b ^ 2 = 1) : 1 ≤ a + b :=
  (sq_le_sq₀ zero_le_one (add_nonneg ha hb)).mp
    (by nlinarith only [hn, mul_nonneg ha hb])

/-- Every slit is strictly inside its corresponding cap at height less
than one. The estimate includes both branch endpoints. -/
theorem edge_subset_interior_cap {d : ℝ} (hd : d < 1) (i : Fin 3) :
    Matching.edge i ⊆ interior (cap d i) := by
  have hsub : {p : Sphere | d < height i p} ⊆ cap d i :=
    fun p hp => (show d < height i p from hp).le
  have hs : {p : Sphere | d < height i p} ⊆ interior (cap d i) :=
    interior_maximal hsub (isOpen_lt continuous_const (continuous_height i))
  intro p hp
  apply hs
  have hn := norm_sum p
  fin_cases i
  · change d < p.val 2 - p.val 1
    have h := height_ge_one hp.2.2 (neg_nonneg.mpr hp.2.1)
      (by
        rw [show p.val 0 = 0 from hp.1] at hn
        nlinarith only [hn] : p.val 2 ^ 2 + (-p.val 1) ^ 2 = 1)
    exact hd.trans_le (by simpa only [sub_eq_add_neg] using h)
  · change d < p.val 0 - p.val 2
    have h := height_ge_one hp.2.2 (neg_nonneg.mpr hp.2.1)
      (by
        rw [show p.val 1 = 0 from hp.1] at hn
        nlinarith only [hn] : p.val 0 ^ 2 + (-p.val 2) ^ 2 = 1)
    exact hd.trans_le (by simpa only [sub_eq_add_neg] using h)
  · change d < p.val 1 - p.val 0
    have h := height_ge_one hp.2.2 (neg_nonneg.mpr hp.2.1)
      (by
        rw [show p.val 2 = 0 from hp.1] at hn
        nlinarith only [hn] : p.val 1 ^ 2 + (-p.val 0) ^ 2 = 1)
    exact hd.trans_le (by simpa only [sub_eq_add_neg] using h)

end Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitSphericalCaps
