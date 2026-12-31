/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperellipticQuotientG9SeparatorTorusPieces
import Bolza.PeakMarkedChart.AnnularSlit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.HyperellipticQuotientG9SeparatorCutSquareTorus

open Set Topology Function
open Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsCircleInterval
open HyperellipticQuotientG9SeparatorTorusArcs HyperellipticQuotientG9SeparatorTorusPieces

/-- Cutting along the coordinate circle through the center of the
near arc gives a closed cylinder with an open rectangle removed. -/
def cutPants : Set (unitInterval × UnitAddCircle) :=
  {p | p.1.val ∉ Ioo (1 / 4 : ℝ) (3 / 4) ∨ p.2 ∈ range near}

def cylinderProjection : C(unitInterval × UnitAddCircle, UnitAddCircle × UnitAddCircle) :=
  ⟨fun p => (circlePoint (p.1.val + 1 / 4), p.2),
    ((AddCircle.continuous_mk' (1 : ℝ)).comp
      ((continuous_subtypeVal.comp continuous_fst).add continuous_const)).prodMk continuous_snd⟩

private theorem projection_mem_near (t : unitInterval) :
    circlePoint (t.val + 1 / 4) ∈ range near ↔ t.val ∉ Ioo (1 / 4 : ℝ) (3 / 4) := by
  rw [near_range]
  constructor
  · rintro ⟨s, hs, he⟩ ht
    have hv : t.val + 1 / 4 ∈ Ico (0 : ℝ) (0 + 1) :=
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hu : s ∈ Ico (0 : ℝ) (0 + 1) := ⟨hs.1, hs.2.trans_lt (by norm_num)⟩
    have h := (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := (0 : ℝ)) (p := 1) hu hv).mp he
    linarith only [h, hs.2, ht.1]
  · intro ht
    by_cases h : t.val ≤ 1 / 4
    · exact ⟨t.val + 1 / 4, ⟨by linarith [t.property.1], by linarith⟩, rfl⟩
    · have hu : (3 / 4 : ℝ) ≤ t.val := le_of_not_gt (fun hv => ht ⟨lt_of_not_ge h, hv⟩)
      refine ⟨t.val + 1 / 4 - 1, ⟨by linarith, by linarith [t.property.2]⟩, ?_⟩
      have h' : t.val + 1 / 4 = (t.val + 1 / 4 - 1) + 1 := by linarith
      exact (circlePoint_period (t.val + 1 / 4 - 1)).symm.trans
        (congrArg circlePoint h'.symm)

theorem preimage_squareTorus : cylinderProjection ⁻¹' squareTorus = cutPants := by
  ext ⟨t,θ⟩
  change (circlePoint (t.val + 1 / 4) ∈ range near ∨ θ ∈ range near) ↔ _
  exact or_congr (projection_mem_near t) Iff.rfl

private theorem cutPants_closed : IsClosed cutPants := by
  have hc := (isCompact_range near_continuous).isClosed
  have hs : IsClosed squareTorus :=
    (hc.preimage continuous_fst).union (hc.preimage continuous_snd)
  rw [← preimage_squareTorus]
  exact hs.preimage cylinderProjection.continuous

/-- The cylinder map restricted to the cut pants. -/
def cutProjection : C(cutPants, squareTorus) :=
  ⟨fun p => ⟨cylinderProjection p.val,
      show p.val ∈ cylinderProjection ⁻¹' squareTorus from preimage_squareTorus.symm ▸ p.property⟩,
    (cylinderProjection.continuous.comp continuous_subtypeVal).subtype_mk _⟩

private theorem cylinderProjection_surj : Surjective cylinderProjection := by
  rintro ⟨x,θ⟩
  let s := AddCircle.equivIco (1 : ℝ) (1 / 4) x
  let t : unitInterval := ⟨s.val - 1 / 4,
    sub_nonneg.mpr s.property.1, by linarith [s.property.2]⟩
  refine ⟨(t,θ), Prod.ext ?_ rfl⟩
  change circlePoint ((s.val - 1 / 4) + 1 / 4) = x
  rw [sub_add_cancel]
  exact AddCircle.coe_equivIco

theorem cutProjection_surjective : Surjective cutProjection := by
  intro p
  obtain ⟨q, hq⟩ := cylinderProjection_surj p.val
  have hmem : q ∈ cylinderProjection ⁻¹' squareTorus := by
    change cylinderProjection q ∈ squareTorus
    rw [hq]
    exact p.property
  exact ⟨⟨q, preimage_squareTorus ▸ hmem⟩, Subtype.ext hq⟩

/-- The only nontrivial fibers pair the two marked ends of the cylinder
at the same angle. -/
theorem cutProjection_eq_iff (p q : cutPants) :
    cutProjection p = cutProjection q ↔
      p.val.2 = q.val.2 ∧
      (p.val.1 = q.val.1 ∨ (p.val.1 = 0 ∧ q.val.1 = 1) ∨ (p.val.1 = 1 ∧ q.val.1 = 0)) := by
  rw [Subtype.ext_iff]
  change (circlePoint (p.val.1.val + 1 / 4), p.val.2) =
      (circlePoint (q.val.1.val + 1 / 4), q.val.2) ↔ _
  rw [Prod.mk.injEq]
  have h : circlePoint (p.val.1.val + 1 / 4) = circlePoint (q.val.1.val + 1 / 4) ↔
      Bolza.PeakMarkedChart.AnnularSlit.angle p.val.1 =
        Bolza.PeakMarkedChart.AnnularSlit.angle q.val.1 := by
    change ((p.val.1.val + (1 / 4 : ℝ) : ℝ) : UnitAddCircle) =
      ((q.val.1.val + (1 / 4 : ℝ) : ℝ) : UnitAddCircle) ↔
      (p.val.1.val : UnitAddCircle) = (q.val.1.val : UnitAddCircle)
    rw [AddCircle.coe_add, AddCircle.coe_add]
    exact ⟨fun he => add_right_cancel he,
      fun he => congrArg (fun θ : UnitAddCircle => θ + ((1 / 4 : ℝ) : UnitAddCircle)) he⟩
  rw [h, Bolza.PeakMarkedChart.AnnularSlit.angle_eq_iff, and_comm]

/-- Sewing the two labelled ends of the cut pants recovers the square torus. -/
@[no_expose] def cutProjection_homeomorph :
    Quotient (Setoid.ker cutProjection) ≃ₜ squareTorus := by
  letI circlePeriodPositive : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  letI cutCompact : CompactSpace cutPants :=
    isCompact_iff_compactSpace.mp cutPants_closed.isCompact
  exact IsQuotientMap.homeomorph (f := cutProjection)
    (cutProjection.continuous.isClosedMap.isQuotientMap cutProjection.continuous
      cutProjection_surjective)

end Bolza.HyperellipticQuotientG9SeparatorCutSquareTorus
