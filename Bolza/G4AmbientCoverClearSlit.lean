/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutTopologyCuffCylinder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AmbientCoverClearSlit

open Set Metric Topology PaperSkeleton.Model
open PaperSkeleton.BersDraft.CutTopologyCuffCylinder (Radial center)

/-- Slit the moving bicollar at a point off the closed fixed trace.
In the resulting real period, every contact lies strictly inside a
single shorter centered interval. -/
theorem exists_clear_slit_radius {X : Surface}
    (F : Radial × UnitAddCircle → X.carrier) (hF : Continuous F)
    {K : Set X.carrier} (hK : IsClosed K)
    (hoff : ∃ θ : UnitAddCircle, F (center, θ) ∉ K) :
    ∃ a r : ℝ, 0 < r ∧ r < 1 / 2 ∧
      ∀ t ∈ Icc a (a + 1), F (center, (t : UnitAddCircle)) ∈ K →
        |t - (a + 1 / 2)| < r := by
  obtain ⟨θ, hθ⟩ := hoff
  obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective θ
  let v (t : ℝ) := F (center, (t : UnitAddCircle))
  have hv : Continuous v := hF.comp (continuous_const.prodMk (AddCircle.continuous_mk' 1))
  have h₀ : v a ∉ K := by change F (center, (a : UnitAddCircle)) ∉ K; rwa [ha]
  have h₁ : v (a + 1) ∉ K := by
    change F (center, (↑(a + 1) : UnitAddCircle)) ∉ K
    rw [AddCircle.coe_add_period]
    exact h₀
  have hU := hK.isOpen_compl.preimage hv
  obtain ⟨δ₀, hd₀, hδ₀⟩ := Metric.isOpen_iff.mp hU a h₀
  obtain ⟨δ₁, hd₁, hδ₁⟩ := Metric.isOpen_iff.mp hU (a + 1) h₁
  let ε := min (1 / 4 : ℝ) (min (δ₀ / 2) (δ₁ / 2))
  have he : 0 < ε := lt_min (by norm_num) (lt_min (by linarith) (by linarith))
  have he' : ε ≤ 1 / 4 := min_le_left _ _
  have hε₀ : ε < δ₀ := (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have hε₁ : ε < δ₁ := (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (by linarith))
  refine ⟨a, 1 / 2 - ε, by linarith, by linarith, ?_⟩
  intro t ht hk
  have hl : δ₀ ≤ t - a := le_of_not_gt (fun h =>
    (hδ₀ (mem_ball.mpr (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]; exact h))) hk)
  have hr : δ₁ ≤ a + 1 - t := le_of_not_gt (fun h => by
    apply (hδ₁ (mem_ball.mpr ?_)) hk
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht.2)]
    linarith)
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

end Bolza.G4AmbientCoverClearSlit
