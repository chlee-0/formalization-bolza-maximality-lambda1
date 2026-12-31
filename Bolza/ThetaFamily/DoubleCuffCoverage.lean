/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.DoubleCuffs
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.ThetaFamily.DoubleCuffCoverage
open Set
open HyperbolicPolygons.Hexagon HyperbolicPants.Gluing HyperbolicPants.CuffPath
open ThinPartNativeHalfspaces (coordinates coordinates_continuous coordinates_injective)
open ThinPartFermi (Plane)
open scoped UpperHalfPlane

private def score (a b p : Plane) : ℝ :=
  (b.1 - a.1) * (p.1 - a.1) + (b.2 - a.2) * (p.2 - a.2)

private def scale (a b : Plane) : ℝ := (b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2

private theorem scale_pos {a b : Plane} (h : a ≠ b) : 0 < scale a b := by
  have h₁ := sq_nonneg (b.1 - a.1)
  have h₂ := sq_nonneg (b.2 - a.2)
  unfold scale
  by_contra! ht
  have h₁' : b.1 - a.1 = 0 := sq_eq_zero_iff.mp (by linarith)
  have h₂' : b.2 - a.2 = 0 := sq_eq_zero_iff.mp (by linarith)
  exact h (Prod.ext (sub_eq_zero.mp h₁').symm (sub_eq_zero.mp h₂').symm)

private theorem score_segment (a b : Plane) (s : ℝ) :
    score a b ((1 - s) • a + s • b) = s * scale a b := by
  simp only [score, scale, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- The constant-speed half-cuff covers its whole hexagon side. -/
theorem half_surj_side (H : RightAngledHexagon) (i : Fin 3) (p : Piece H)
    (hp : p.val ∈ H.side (cuffIndex i)) : ∃ u : unitInterval, half H i u = p := by
  let a := coordinates (H.vertex (cuffIndex i))
  let b := coordinates (H.vertex (cuffIndex i + 1))
  have hn : a ≠ b := by
    intro h
    exact (H.length_pos (cuffIndex i)).ne' (dist_eq_zero.mpr (coordinates_injective h))
  let f := fun u : unitInterval => score a b (coordinates (half H i u).val)
  have hc : Continuous f := by
    have hg : Continuous (fun p : Plane => score a b p) := by unfold score; fun_prop
    exact hg.comp (coordinates_continuous.comp
      (continuous_subtypeVal.comp (half H i).continuous))
  have h₀ : f 0 = 0 := by
    change score a b (coordinates (half H i 0).val) = 0
    rw [(half H i).source]
    change score a b a = 0
    simp [score]
  have h₁ : f 1 = scale a b := by
    change score a b (coordinates (half H i 1).val) = scale a b
    rw [(half H i).target]
    change score a b b = scale a b
    unfold score scale
    ring
  obtain ⟨s, hs₀, hs₁, hs⟩ := hp
  change coordinates p.val = (1 - s) • a + s • b at hs
  have hm : s * scale a b ∈ Icc (f 0) (f 1) := by
    rw [h₀, h₁]
    exact ⟨mul_nonneg hs₀ (scale_pos hn).le, mul_le_of_le_one_left (scale_pos hn).le hs₁⟩
  obtain ⟨u, hu⟩ := intermediate_value_univ 0 1 hc hm
  obtain ⟨v, _, _, hv⟩ := half_mem_side H i u
  change coordinates (half H i u).val = (1 - v) • a + v • b at hv
  change score a b (coordinates (half H i u).val) = s * scale a b at hu
  rw [hv, score_segment] at hu
  have he := mul_right_cancel₀ (scale_pos hn).ne' hu
  exact ⟨u, Subtype.ext (coordinates_injective (by rw [hv, he, ← hs]))⟩

theorem cuff_range_pieces (H : RightAngledHexagon) (i : Fin 3) :
    range (cuff H i) =
      left H '' {p : Piece H | p.val ∈ H.side (cuffIndex i)} ∪
      right H '' {p : Piece H | p.val ∈ H.side (cuffIndex i)} := by
  change range ((leftHalf H i).trans (rightHalf H i)) = _
  rw [Path.trans_range]
  congr 1
  · ext z
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨half H i u, half_mem_side H i u, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨u, rfl⟩ := half_surj_side H i p hp
      exact ⟨u, rfl⟩
  · ext z
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨half H i (unitInterval.symm u), half_mem_side H i _, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨u, rfl⟩ := half_surj_side H i p hp
      refine ⟨unitInterval.symm u, ?_⟩
      change right H (half H i (unitInterval.symm (unitInterval.symm u))) = _
      rw [unitInterval.symm_symm]

end Bolza.ThetaFamily.DoubleCuffCoverage
