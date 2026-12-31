/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.Straightening.CrosscutSeparation
public import Mathlib.Topology.Subpath
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4TorusSidesCrosscutTrim

open Set Metric Topology TauCeti

/-- The component of a strict radius sublevel containing the selected
parameter stops at the nearest level contact on each side. -/
theorem exists_level_bracket (f : C(unitInterval, ℝ)) (u : unitInterval) {r : ℝ}
    (hu : f u < r) (h₀ : r ≤ f 0) (h₁ : r ≤ f 1) :
    ∃ s t : unitInterval, s < u ∧ u < t ∧ f s = r ∧ f t = r ∧
      ∀ v ∈ Ioo s t, f v < r := by
  let L := Iic u ∩ {v : unitInterval | r ≤ f v}
  let R := Ici u ∩ {v : unitInterval | r ≤ f v}
  have hL : IsClosed L := isClosed_Iic.inter (isClosed_le continuous_const f.continuous)
  have hR : IsClosed R := isClosed_Ici.inter (isClosed_le continuous_const f.continuous)
  obtain ⟨s, hs, hmax⟩ := hL.isCompact.exists_isGreatest
    ⟨0, (show (0 : unitInterval) ≤ u from u.property.1), h₀⟩
  obtain ⟨t, ht, hmin⟩ := hR.isCompact.exists_isLeast
    ⟨1, (show u ≤ (1 : unitInterval) from u.property.2), h₁⟩
  have hsu : s < u := lt_of_le_of_ne hs.1 (fun h => hu.not_ge (h ▸ hs.2))
  have hut : u < t := lt_of_le_of_ne ht.1 (fun h => hu.not_ge (h.symm ▸ ht.2))
  have hs' : f s = r := by
    obtain ⟨v, hv, he⟩ := isPreconnected_Icc.intermediate_value
      (show u ∈ Icc s u from ⟨hsu.le, le_rfl⟩) (show s ∈ Icc s u from ⟨le_rfl, hsu.le⟩)
      f.continuous.continuousOn (show r ∈ Icc (f u) (f s) from ⟨hu.le, hs.2⟩)
    have hvs : v = s := le_antisymm (hmax (show v ∈ L from ⟨hv.2, he.ge⟩)) hv.1
    exact hvs ▸ he
  have ht' : f t = r := by
    obtain ⟨v, hv, he⟩ := isPreconnected_Icc.intermediate_value
      (show u ∈ Icc u t from ⟨le_rfl, hut.le⟩) (show t ∈ Icc u t from ⟨hut.le, le_rfl⟩)
      f.continuous.continuousOn (show r ∈ Icc (f u) (f t) from ⟨hu.le, ht.2⟩)
    have hvt : v = t := le_antisymm hv.2 (hmin (show v ∈ R from ⟨hv.1, he.ge⟩))
    exact hvt ▸ he
  refine ⟨s, t, hsu, hut, hs', ht', ?_⟩
  intro v hv
  apply lt_of_not_ge
  intro h
  rcases le_total v u with hvu | huv
  · exact hv.1.not_ge (hmax (show v ∈ L from ⟨hvu, h⟩))
  · exact hv.2.not_ge (hmin (show v ∈ R from ⟨huv, h⟩))

private theorem subpath_injective {x y : ℂ} (p : Path x y) (hp : Function.Injective p)
    {s t : unitInterval} (hst : s < t) : Function.Injective (p.subpath s t) := by
  intro i j he
  have h := congrArg (fun u : unitInterval => (u : ℝ))
    (show Set.Icc.convexComb s t i = Set.Icc.convexComb s t j from hp he)
  simp only [Set.Icc.coe_convexComb] at h
  have hprod : ((t : ℝ) - (s : ℝ)) * ((i : ℝ) - (j : ℝ)) = 0 := by nlinarith only [h]
  exact Subtype.ext (sub_eq_zero.mp
    ((mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr (ne_of_gt hst))))

private theorem subpath_parameter_between {s t : unitInterval} (hst : s < t)
    {v : unitInterval} (hv : v ∈ Ioo (0 : unitInterval) 1) :
    Set.Icc.convexComb s t v ∈ Ioo s t := by
  have hvt : (0 : ℝ) < (v : ℝ) := hv.1
  have hv₁ : (v : ℝ) < 1 := hv.2
  have hδ : 0 < (t : ℝ) - (s : ℝ) := sub_pos.mpr hst
  constructor
  · change (s : ℝ) < ((Set.Icc.convexComb s t v : unitInterval) : ℝ)
    rw [Set.Icc.coe_convexComb]
    nlinarith only [mul_pos hδ hvt]
  · change ((Set.Icc.convexComb s t v : unitInterval) : ℝ) < (t : ℝ)
    rw [Set.Icc.coe_convexComb]
    nlinarith only [mul_pos hδ (sub_pos.mpr hv₁)]

/-- An embedded planar path whose ends lie beyond the marked point's
radius can be trimmed to a genuine disk crosscut through that point. -/
theorem exists_subpath_crosscut {x y : ℂ} (p : Path x y) (hp : Function.Injective p)
    (u : unitInterval) {r : ℝ} (hr : 0 < r)
    (h₀ : r ≤ dist (p 0) (p u)) (h₁ : r ≤ dist (p 1) (p u)) :
    ∃ s t : unitInterval, s < u ∧ u < t ∧ (p.subpath s t).IsCrosscut (ball (p u) r) := by
  let f : C(unitInterval, ℝ) := ⟨fun v => dist (p v) (p u), p.continuous.dist continuous_const⟩
  have hu : f u < r := by change dist (p u) (p u) < r; rwa [dist_self]
  obtain ⟨s, t, hsu, hut, hs, ht, hin⟩ := exists_level_bracket f u hu h₀ h₁
  have hst := hsu.trans hut
  refine ⟨s, t, hsu, hut, Path.isCrosscut_def.mpr ⟨subpath_injective p hp hst, ?_, ?_, ?_⟩⟩
  · rw [frontier_ball (p u) hr.ne']
    exact mem_sphere.mpr hs
  · rw [frontier_ball (p u) hr.ne']
    exact mem_sphere.mpr ht
  · intro v hv
    exact mem_ball.mpr (hin _ (subpath_parameter_between hst hv))

end Bolza.G4TorusSidesCrosscutTrim
