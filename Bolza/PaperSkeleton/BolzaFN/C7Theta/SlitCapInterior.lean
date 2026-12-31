/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitLocalCapChart
import Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitCapCycle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitCapInterior

open Set Topology Complex Metric
open SphereMarking (Sphere lineHomeomorph)
open SlitSphericalCaps (cap height)
open SlitLocalRadicand (offset offset_pos denominator denominator_ne_zero localX)
open SlitLocalCapFormula (radiusSq radiusSq_bounds local_height local_mem_cap)
open SlitLocalCapChart (disk capChart capChart_val disk_subset_unit localX_continuous)
open CycleEdges (cycle)

theorem height_continuous (i : Fin 3) : Continuous (height i) := by
  have hc (j : Fin 3) : Continuous (fun p : Sphere => p.val j) :=
    (PiLp.continuous_apply (p := 2) (β := fun _ : Fin 3 => ℝ) j).comp continuous_subtypeVal
  fin_cases i
  · exact (hc 2).sub (hc 1)
  · exact (hc 0).sub (hc 2)
  · exact (hc 1).sub (hc 0)

theorem local_height_le_iff {d : ℝ} (hd : 0 < d) {q : ℂ} (hq : denominator q ≠ 0) :
    height 0 (lineHomeomorph (localX q : OnePoint ℂ)) ≤ d ↔ radiusSq d ≤ normSq q := by
  have hn : 0 < 1 + normSq q := add_pos_of_pos_of_nonneg zero_lt_one (BranchTrial.normSq_nonneg q)
  have hden : 0 < 1 + offset + d := by linarith only [offset_pos, hd]
  rw [local_height q hq, radiusSq, div_le_iff₀ hn, div_le_iff₀ hden]
  constructor <;> intro h <;> nlinarith only [h]

private theorem disk_interior {d : ℝ} (hd : 0 < d) (h₁ : d < 1) {q : ℂ}
    (hq : q ∈ interior (disk d)) : normSq q < radiusSq d := by
  have hR : 0 < radiusSq d := (sq_nonneg offset).trans_lt (radiusSq_bounds hd h₁).1
  have hr : 0 < Real.sqrt (radiusSq d) := Real.sqrt_pos.mpr hR
  have hs : (Real.sqrt (radiusSq d)) ^ 2 = radiusSq d := Real.sq_sqrt hR.le
  have he : disk d = closedBall (0 : ℂ) (Real.sqrt (radiusSq d)) := by
    ext z
    rw [mem_closedBall_zero_iff]
    change normSq z ≤ radiusSq d ↔ ‖z‖ ≤ Real.sqrt (radiusSq d)
    rw [normSq_eq_norm_sq]
    simpa only [hs] using (sq_le_sq₀ (norm_nonneg z) hr.le)
  rw [he, interior_closedBall _ hr.ne', mem_ball_zero_iff] at hq
  have hsq := (sq_lt_sq₀ (norm_nonneg q) hr.le).mpr hq
  exact (normSq_eq_norm_sq q).trans_lt (hsq.trans_eq hs)

private theorem cap_zero_interior {d : ℝ} (hd : 3 / 4 ≤ d) (h₁ : d < 1)
    {x : Sphere} (hx : x ∈ interior (cap d 0)) : d < height 0 x := by
  have h₀ : 0 < d := (by norm_num : (0 : ℝ) < 3 / 4).trans_le hd
  obtain ⟨q, he⟩ := (capChart hd h₁).surjective ⟨x, interior_subset hx⟩
  let f (z : ℂ) : Sphere := lineHomeomorph (localX z : OnePoint ℂ)
  have hfx : f q.val = x := (capChart_val hd h₁ q).symm.trans (congrArg Subtype.val he)
  have hf : ContinuousOn f (ball (0 : ℂ) 1) :=
    lineHomeomorph.continuous.comp_continuousOn (OnePoint.continuous_coe.comp_continuousOn localX_continuous)
  have hsub : ball (0 : ℂ) 1 ∩ f ⁻¹' interior (cap d 0) ⊆ disk d := by
    intro z hz
    exact (local_mem_cap z (denominator_ne_zero hz.1) h₀.le).mp (interior_subset hz.2)
  have hOpen : IsOpen (ball (0 : ℂ) 1 ∩ f ⁻¹' interior (cap d 0)) :=
    hf.isOpen_inter_preimage isOpen_ball isOpen_interior
  have hq : q.val ∈ interior (disk d) :=
    interior_maximal hsub hOpen ⟨disk_subset_unit h₀ h₁ q.property,
      (congrArg (fun z : Sphere => z ∈ interior (cap d 0)) hfx).mpr hx⟩
  have hlt := disk_interior h₀ h₁ hq
  have hden := denominator_ne_zero (disk_subset_unit h₀ h₁ q.property)
  apply lt_of_not_ge
  intro h
  have hh : height 0 (f q.val) ≤ d := by rwa [hfx]
  exact hlt.not_ge ((local_height_le_iff h₀ hden).mp hh)

private theorem cycle_cap (d : ℝ) (i : Fin 3) : cycle '' cap d i = cap d (i + 1) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    change d ≤ height (i + 1) (cycle y)
    rwa [SlitCapCycle.height_cycle]
  · intro hx
    refine ⟨cycle.symm x, ?_, cycle.apply_symm_apply x⟩
    change d ≤ height i (cycle.symm x)
    rw [← SlitCapCycle.height_cycle i, cycle.apply_symm_apply]
    exact hx

private theorem prev_interior {d : ℝ} (i : Fin 3) {x : Sphere}
    (hx : x ∈ interior (cap d (i + 1))) : cycle.symm x ∈ interior (cap d i) := by
  rw [← cycle_cap, ← cycle.image_interior] at hx
  obtain ⟨y, hy, he⟩ := hx
  rw [← he, cycle.symm_apply_apply]
  exact hy

theorem mem_interior_iff {d : ℝ} (hd : 3 / 4 ≤ d) (h₁ : d < 1) (i : Fin 3) (x : Sphere) :
    x ∈ interior (cap d i) ↔ d < height i x := by
  constructor
  · intro hx
    have hh (j : Fin 3) (y : Sphere) :
        height j (cycle.symm y) = height (j + 1) y := by
      rw [← SlitCapCycle.height_cycle j, cycle.apply_symm_apply]
    fin_cases i
    · exact cap_zero_interior hd h₁ hx
    · exact (cap_zero_interior hd h₁ (prev_interior 0 hx)).trans_eq (hh 0 x)
    · exact ((cap_zero_interior hd h₁ (prev_interior 0 (prev_interior 1 hx))).trans_eq
        (hh 0 (cycle.symm x))).trans_eq (hh 1 x)
  · intro hx
    exact interior_maximal (fun y hy => (show d < height i y from hy).le)
      (isOpen_lt continuous_const (height_continuous i)) hx

end Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitCapInterior
