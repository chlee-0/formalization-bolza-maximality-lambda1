/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.DoubleCuffCoverage
public import Bolza.HyperbolicPants.HexagonFaces

@[expose] public section
noncomputable section

namespace Bolza.ThetaFamily.DoubleAtlasGeometry

open scoped UpperHalfPlane
open Set Metric Topology
open HyperbolicPolygons.Hexagon HyperbolicPolygons.Lines
open HyperbolicPolygons.Area (region)
open HyperbolicPolygons.Coordinates
open HyperbolicPants.Gluing HyperbolicPants.HexagonFaces
open ThetaFamily.DoubleCuffCoverage ThetaFamily.CuffCircle

/-- The strict half-plane conditions on the inactive sides of a chart. -/
def strictOff (H : RightAngledHexagon) (active : Set (Fin 6)) : Set ℍ :=
  {z | ∀ j, j ∉ active → form (coord z) (H.line j).outward < 0}

theorem score_continuous (L : GeodesicLine) :
    Continuous (fun z : ℍ => form (coord z) L.outward) := by
  have hx := UpperHalfPlane.continuous_re
  have hy := UpperHalfPlane.continuous_im
  have hden : Continuous (fun z : ℍ => 2 * z.im) := continuous_const.mul hy
  have hne (z : ℍ) : 2 * z.im ≠ 0 := mul_ne_zero two_ne_zero z.im_ne_zero
  have hsq := (hx.pow 2).add (hy.pow 2)
  have h₁ := hx.div hy (fun z => z.im_ne_zero)
  have h₂ := (hsq.sub (continuous_const (y := (1 : ℝ)))).div hden hne
  have h₃ := (hsq.add (continuous_const (y := (1 : ℝ)))).div hden hne
  unfold form coord
  dsimp only
  exact ((h₁.mul continuous_const).add (h₂.mul continuous_const)).sub (h₃.mul continuous_const)

theorem strictOff_open (H : RightAngledHexagon) (active : Set (Fin 6)) :
    IsOpen (strictOff H active) := by
  have he : strictOff H active =
      ⋂ j : {k : Fin 6 // k ∉ active}, {z : ℍ | form (coord z) (H.line j.val).outward < 0} := by
    ext z
    simp only [strictOff, mem_setOf_eq, mem_iInter, Subtype.forall]
  rw [he]
  exact isOpen_iInter_of_finite fun j => isOpen_lt (score_continuous (H.line j.val)) continuous_const

theorem mem_region_of_strictOff (H : RightAngledHexagon) (active : Set (Fin 6)) {z : ℍ}
    (hz : z ∈ strictOff H active) (hactive : ∀ j ∈ active, z ∈ (H.line j).halfPlane) :
    z ∈ region H := by
  apply mem_iInter.mpr
  intro j
  by_cases h : j ∈ active
  · exact hactive j h
  · exact (hz j h).le

theorem not_mem_side_of_strict (H : RightAngledHexagon) {j : Fin 6} {z : ℍ}
    (h : form (coord z) (H.line j).outward < 0) : z ∉ H.side j :=
  fun hz => h.ne (H.side_subset_line j hz)

theorem cuffIndex_ne_seamIndex (i j : Fin 3) : cuffIndex i ≠ seamIndex j := by
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem seamIndex_injective : Function.Injective seamIndex := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | exact False.elim (by revert h; decide +kernel)

theorem no_cuff_of_strict (H : RightAngledHexagon) (p : Piece H)
    (hp : ∀ i, form (coord p.val) (H.line (cuffIndex i)).outward < 0) :
    ∀ i, left H p ∉ range (cuffParam H i) ∧ right H p ∉ range (cuffParam H i) := by
  intro i
  have hside := not_mem_side_of_strict H (hp i)
  rw [cuffParam_range, cuff_range_pieces]
  constructor
  · rintro (⟨q, hq, he⟩ | ⟨q, hq, he⟩)
    · exact hside ((left_isometry H).injective he ▸ hq)
    · have hpq := (left_eq_right_iff H p q).mp he.symm
      exact hside (hpq.1.symm ▸ hq)
  · rintro (⟨q, hq, he⟩ | ⟨q, hq, he⟩)
    · have hqp := (left_eq_right_iff H q p).mp he
      exact hside (hqp.1 ▸ hq)
    · exact hside ((right_isometry H).injective he ▸ hq)

end Bolza.ThetaFamily.DoubleAtlasGeometry
