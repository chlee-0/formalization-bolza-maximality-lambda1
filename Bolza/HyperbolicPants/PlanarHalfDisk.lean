/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperbolicPants.PlanarNotchWarp
import Mathlib.Topology.Order.IntermediateValue

@[expose] public section
noncomputable section

namespace Bolza.HyperbolicPants.PlanarHalfDisk
open Set Metric
open ThinPartFermi (Plane)
open PaperSkeleton.Theta (pantsRegion)
open HyperbolicPants.PlanarPants HyperbolicPants.PlanarNotchWarp

/-- The rectangle before the two boundary indentations are inserted. -/
def rectangle : Set Plane := Icc (-3 : ℝ) 3 ×ˢ Icc (0 : ℝ) 3

private def height (x : ℝ) : ℝ := max (notchHeight 1 x) (notchHeight (-1) x)

private theorem height_continuous : Continuous height := by
  unfold height notchHeight
  fun_prop

private theorem height_bounds (x : ℝ) : 0 ≤ height x ∧ height x ≤ 1 / 2 := by
  unfold height notchHeight
  exact ⟨(le_max_left _ _).trans (le_max_left _ _),
    max_le (max_le (by norm_num) (min_le_left _ _)) (max_le (by norm_num) (min_le_left _ _))⟩

private def graphRegion : Set Plane :=
  {p | p.1 ∈ Icc (-3 : ℝ) 3 ∧ height p.1 ≤ p.2 ∧ p.2 ≤ 3}

private theorem warp_mem (x y : ℝ) (hy : 0 ≤ y) :
    (warpX y x, y) ∈ graphRegion ↔ (x, y) ∈ upper := by
  obtain ⟨hl, hr⟩ := warp_edges y
  have hl' : -3 ≤ warpX y x ↔ -3 ≤ x := calc
    _ ↔ warpX y (-3) ≤ warpX y x := by rw [hl]
    _ ↔ _ := (warp_strictMono y).le_iff_le
  have hr' : warpX y x ≤ 3 ↔ x ≤ 3 := calc
    _ ↔ warpX y x ≤ warpX y 3 := by rw [hr]
    _ ↔ _ := (warp_strictMono y).le_iff_le
  change (warpX y x ∈ Icc (-3 : ℝ) 3 ∧ height (warpX y x) ≤ y ∧ y ≤ 3) ↔
    ((‖(x, y)‖ ≤ 3 ∧ (1 / 2 : ℝ) ≤ ‖(x, y) - (1, 0)‖ ∧
      (1 / 2 : ℝ) ≤ ‖(x, y) - (-1, 0)‖) ∧ 0 ≤ y)
  simp only [height, max_le_iff, notchHeight_iff y x 1 hy (Or.inl rfl),
    notchHeight_iff y x (-1) hy (Or.inr rfl), mem_Icc, hl', hr',
    Prod.norm_def, Prod.fst_sub, Prod.snd_sub,
    Real.norm_eq_abs, sub_zero, abs_of_nonneg hy, abs_le, le_max_iff, hy]
  tauto

private theorem upper_compact : IsCompact upper := by
  have hc : IsClosed upper := by
    change IsClosed (({p : Plane | ‖p‖ ≤ 3} ∩
      ({p : Plane | (1 / 2 : ℝ) ≤ ‖p - (1, 0)‖} ∩
       {p : Plane | (1 / 2 : ℝ) ≤ ‖p - (-1, 0)‖})) ∩ {p : Plane | 0 ≤ p.2})
    exact ((isClosed_le continuous_norm continuous_const).inter
      ((isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
       (isClosed_le continuous_const (continuous_id.sub continuous_const).norm))).inter
      (isClosed_le continuous_const continuous_snd)
  apply (isCompact_closedBall (0 : Plane) 3).of_isClosed_subset hc
  intro p hp
  exact mem_closedBall_zero_iff.mpr hp.1.1

local instance upperCompactSpace : CompactSpace upper :=
  isCompact_iff_compactSpace.mp upper_compact

private def warpUpper (p : upper) : graphRegion :=
  ⟨(warpX p.val.2 p.val.1, p.val.2), (warp_mem _ _ p.property.2).mpr p.property⟩

private theorem warpUpper_bijective : Function.Bijective warpUpper := by
  constructor
  · intro p q h
    have hx : warpX p.val.2 p.val.1 = warpX q.val.2 q.val.1 :=
      congrArg (fun r : graphRegion => r.val.1) h
    have hy : p.val.2 = q.val.2 := congrArg (fun r : graphRegion => r.val.2) h
    rw [← hy] at hx
    exact Subtype.ext (Prod.ext ((warp_strictMono p.val.2).injective hx) hy)
  · rintro ⟨⟨x, y⟩, ⟨hx, hy, hy'⟩⟩
    have hn : 0 ≤ y := (height_bounds x).1.trans hy
    have hc : Continuous (warpX y) := warp_continuous.comp (continuous_id.prodMk continuous_const)
    have hsub := intermediate_value_Icc (show (-3 : ℝ) ≤ 3 by norm_num) hc.continuousOn
    obtain ⟨hl, hr⟩ := warp_edges y
    rw [hl, hr] at hsub
    obtain ⟨z, _, hz⟩ := hsub hx
    have hm : (warpX y z, y) ∈ graphRegion := by
      rw [hz]
      exact ⟨hx, hy, hy'⟩
    refine ⟨⟨(z, y), (warp_mem z y hn).mp hm⟩, ?_⟩
    exact Subtype.ext (Prod.ext hz rfl)

private def warped : upper ≃ₜ graphRegion :=
  let hv : Continuous (fun p : upper => p.val) := continuous_subtypeVal
  let hc : Continuous warpUpper :=
    ((warp_continuous.comp hv).prodMk hv.snd).subtype_mk _
  (Equiv.ofBijective _ warpUpper_bijective).toHomeomorphOfContinuousClosed hc hc.isClosedMap

private def raiseY (x y : ℝ) : ℝ := height x + ((3 - height x) / 3) * y

private theorem raiseY_pos (x : ℝ) : 0 < (3 - height x) / 3 := by
  have := (height_bounds x).2
  linarith

private theorem raiseY_mem (x y : ℝ) :
    raiseY x y ∈ Icc (height x) 3 ↔ y ∈ Icc (0 : ℝ) 3 := by
  let a := (3 - height x) / 3
  have ha : 0 < a := raiseY_pos x
  have htop : height x + a * 3 = 3 := by dsimp [a]; ring
  change (height x ≤ height x + a * y ∧ height x + a * y ≤ 3) ↔ _
  have hl : height x ≤ height x + a * y ↔ 0 ≤ y := by
    rw [le_add_iff_nonneg_right, mul_nonneg_iff_of_pos_left ha]
  have hr : height x + a * y ≤ 3 ↔ y ≤ 3 := calc
    _ ↔ height x + a * y ≤ height x + a * 3 := by rw [htop]
    _ ↔ _ := by rw [add_le_add_iff_left, mul_le_mul_iff_of_pos_left ha]
  exact and_congr hl hr

private def raised (p : rectangle) : graphRegion :=
  ⟨(p.val.1, raiseY p.val.1 p.val.2), p.property.1, (raiseY_mem _ _).mpr p.property.2⟩

local instance rectangleCompactSpace : CompactSpace rectangle :=
  isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)

private theorem raised_bijective : Function.Bijective raised := by
  constructor
  · intro p q h
    have hx : p.val.1 = q.val.1 := congrArg (fun r : graphRegion => r.val.1) h
    have hy : raiseY p.val.1 p.val.2 = raiseY q.val.1 q.val.2 :=
      congrArg (fun r : graphRegion => r.val.2) h
    rw [← hx] at hy
    change height p.val.1 + ((3 - height p.val.1) / 3) * p.val.2 =
      height p.val.1 + ((3 - height p.val.1) / 3) * q.val.2 at hy
    have hprod := add_left_cancel hy
    have hy' := mul_left_cancel₀ (raiseY_pos p.val.1).ne' hprod
    exact Subtype.ext (Prod.ext hx hy')
  · rintro ⟨⟨x, y⟩, ⟨hx, hy, hy'⟩⟩
    let t := (y - height x) / ((3 - height x) / 3)
    have ht : raiseY x t = y := by
      unfold raiseY t
      rw [mul_div_cancel₀ _ (raiseY_pos x).ne']
      ring
    have hmem : t ∈ Icc (0 : ℝ) 3 := by
      apply (raiseY_mem x t).mp
      rw [ht]
      exact ⟨hy, hy'⟩
    exact ⟨⟨(x, t), hx, hmem⟩, Subtype.ext (Prod.ext rfl ht)⟩

private def raisedHomeomorph : rectangle ≃ₜ graphRegion :=
  let hv : Continuous (fun p : rectangle => p.val) := continuous_subtypeVal
  let hc₀ := height_continuous.comp hv.fst
  let hc₁ : Continuous (fun p : rectangle => raiseY p.val.1 p.val.2) :=
    hc₀.add (((continuous_const.sub hc₀).div_const 3).mul hv.snd)
  let hc : Continuous raised := (hv.fst.prodMk hc₁).subtype_mk _
  (Equiv.ofBijective _ raised_bijective).toHomeomorphOfContinuousClosed hc hc.isClosedMap

/-- A chart for the upper planar piece obtained by straightening both notches. -/
@[no_expose] def half_rectangle : upper ≃ₜ rectangle := warped.trans raisedHomeomorph.symm

private theorem seam_height (i : Fin 3) {p : Plane} (hp : p ∈ axisSeam i) :
    height p.1 = 0 := by
  rcases p with ⟨x, y⟩
  have hy : y = 0 := mem_singleton_iff.mp hp.2
  subst y
  have hm : (x, (0 : ℝ)) ∈ upper := by
    refine ⟨(axis_mem x).mpr ?_, le_rfl⟩
    fin_cases i
    · exact Or.inl (by simpa [axisSeam] using hp.1)
    · exact Or.inr (Or.inl (by simpa [axisSeam] using hp.1))
    · exact Or.inr (Or.inr (by simpa [axisSeam] using hp.1))
  have hg := (warp_mem x 0 le_rfl).mpr hm
  rw [warp_axis] at hg
  exact le_antisymm hg.2.1 (height_bounds x).1

theorem half_rectangle_seam_iff (p : upper) (i : Fin 3) :
    (half_rectangle p).val ∈ axisSeam i ↔ p.val ∈ axisSeam i := by
  let q := half_rectangle p
  have he : raised q = warpUpper p :=
    raisedHomeomorph.apply_symm_apply (warped p)
  have hx : q.val.1 = warpX p.val.2 p.val.1 :=
    congrArg (fun r : graphRegion => r.val.1) he
  have hy : raiseY q.val.1 q.val.2 = p.val.2 :=
    congrArg (fun r : graphRegion => r.val.2) he
  change q.val ∈ axisSeam i ↔ p.val ∈ axisSeam i
  constructor
  · intro h
    have hq : q.val.2 = 0 := mem_singleton_iff.mp h.2
    have hh := seam_height i h
    have hp : p.val.2 = 0 := by simpa [raiseY, hq, hh] using hy.symm
    rw [hp, warp_axis] at hx
    have hv : q.val = p.val := Prod.ext hx (hq.trans hp.symm)
    exact hv ▸ h
  · intro h
    have hp : p.val.2 = 0 := mem_singleton_iff.mp h.2
    rw [hp, warp_axis] at hx
    have hh := seam_height i h
    have hq : q.val.2 = 0 := by
      have hmul : ((3 - height q.val.1) / 3) * q.val.2 = 0 := by
        simpa only [raiseY, hx, hh, zero_add, hp] using hy
      exact (mul_eq_zero.mp hmul).resolve_left (by rw [hx]; exact (raiseY_pos _).ne')
    have hv : p.val = q.val := Prod.ext hx.symm (hp.trans hq.symm)
    exact hv ▸ h

end Bolza.HyperbolicPants.PlanarHalfDisk
