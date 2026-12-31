/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientCuffCircle
public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientCuffTrace
public import Mathlib.Analysis.Normed.Group.AddCircle
import all Bolza.ThetaFamily.Symmetry.CuffReverseArclength
import Bolza.PaperSkeleton.Straightening.Simplicity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientSurgeryArcChoice

open Set Model Geodesics Hyperelliptic HyperellipticQuotientBasic
open HyperellipticQuotientCuffCircle HyperellipticQuotientCuffTrace
open Straightening.Simplicity (periodic_range_eq_image_Ico)
open ThetaFamily.Symmetry.CuffReverseArclength (short_coe_dist)

variable {X : GenusTwo}

private theorem continuous_involution (h : Hyperelliptic X) : Continuous h.ι := by
  let d := intrinsicPseudoMetric X.val
  let e := @IsometryEquiv.mk X.val.carrier X.val.carrier d d h.ι h.ι_isometry
  let f := @IsometryEquiv.toHomeomorph _ _ d d e
  exact f.continuous

/-- These pairs give the circle coordinates of points in the intersection
of a cuff with its involute. The second coordinate represents the involute
of the first. -/
def pairedCoordinates (h : Hyperelliptic X) (e : C(UnitAddCircle, X.val.carrier)) :
    Set (UnitAddCircle × UnitAddCircle) :=
  {p | e p.2 = h.ι (e p.1)}

/-- Minimize the shorter arclength distance on the normalized cuff circle.
Minimizing over both coordinates avoids a choice of real lifts along
the cut of the circle. -/
theorem exists_minimizing_cuff_pair (h : Hyperelliptic X) (e : C(UnitAddCircle, X.val.carrier))
    (hne : (pairedCoordinates h e).Nonempty) :
    ∃ p ∈ pairedCoordinates h e, ∀ q ∈ pairedCoordinates h e, dist p.1 p.2 ≤ dist q.1 q.2 := by
  have hc : IsClosed (pairedCoordinates h e) :=
    isClosed_eq (e.continuous.comp continuous_snd)
      ((continuous_involution h).comp (e.continuous.comp continuous_fst))
  have hd : Continuous (fun p : UnitAddCircle × UnitAddCircle => dist p.1 p.2) :=
    continuous_fst.dist continuous_snd
  exact hc.isCompact.exists_isMinOn hne hd.continuousOn

/-- The segment on the cuff with the selected signed parameter increment. -/
def cuffLeg (c : SimpleGeodesic X.val) (o r : ℝ) (t : unitInterval) : X.val.carrier :=
  c.periodicExtension (o + r * (t : ℝ))

private theorem coe_distance_of_leg {o r : ℝ} (hr : |r| ≤ 1 / 2) (s t : unitInterval) :
    dist ((o + r * (s : ℝ) : ℝ) : UnitAddCircle) ((o + r * (t : ℝ) : ℝ) : UnitAddCircle) =
      |r| * |(s : ℝ) - (t : ℝ)| := by
  have habs : |(s : ℝ) - (t : ℝ)| ≤ 1 := abs_le.mpr
    ⟨by linarith [s.property.1, t.property.2], by linarith [s.property.2, t.property.1]⟩
  have he : |o + r * (s : ℝ) - (o + r * (t : ℝ))| = |r| * |(s : ℝ) - (t : ℝ)| := by
    rw [show o + r * (s : ℝ) - (o + r * (t : ℝ)) = r * ((s : ℝ) - (t : ℝ)) by ring, abs_mul]
  rw [short_coe_dist (zero_lt_one : (0 : ℝ) < 1) (by
    rw [he]
    exact (mul_le_of_le_one_right (abs_nonneg r) habs).trans hr)]
  exact he

/-- The signed interval selected at the closest paired crossing is
embedded. Its only intersections with its involute come from opposite
endpoints of the interval. -/
theorem exists_simple_cuff_legs (h : Hyperelliptic X) (c : SimpleGeodesic X.val)
    (hne : h.ι '' range c.path ≠ range c.path)
    (hinter : ¬ Disjoint (range c.path) (h.ι '' range c.path)) :
    ∃ o r : ℝ, r ≠ 0 ∧ |r| ≤ 1 / 2 ∧
      c.periodicExtension (o + r) = h.ι (c.periodicExtension o) ∧
      Function.Injective (cuffLeg c o r) ∧
      ∀ s t : unitInterval, cuffLeg c o r s = h.ι (cuffLeg c o r t) →
        (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by
  obtain ⟨e, hei, he, hrange⟩ := exists_cuff_circle c
  obtain ⟨p, hp, y, hy, hpy⟩ := Set.not_disjoint_iff.mp hinter
  rw [← hrange] at hp hy
  obtain ⟨a, ha⟩ := hp
  obtain ⟨b, hb⟩ := hy
  have hJ : (pairedCoordinates h e).Nonempty := by
    refine ⟨(a, b), ?_⟩
    change e b = h.ι (e a)
    rw [ha, hb, ← hpy, h.ι_invol]
  obtain ⟨⟨x, z⟩, hxz, hmin⟩ := exists_minimizing_cuff_pair h e hJ
  obtain ⟨o, rfl⟩ := QuotientAddGroup.mk_surjective x
  have hperiod : Function.Periodic (fun t : ℝ => (t : UnitAddCircle)) 1 :=
    AddCircle.coe_add_period 1
  have hz : z ∈ (fun t : ℝ => (t : UnitAddCircle)) '' Ico (o - 1 / 2) (o - 1 / 2 + 1) := by
    rw [← periodic_range_eq_image_Ico _ hperiod (o - 1 / 2)]
    exact QuotientAddGroup.mk_surjective z
  obtain ⟨u, hu, rfl⟩ := hz
  let r := u - o
  have hr : |r| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
  change e (u : UnitAddCircle) = h.ι (e (o : UnitAddCircle)) at hxz
  have hu' : o + r = u := by
    dsimp only [r]
    ring
  have hend : c.periodicExtension (o + r) = h.ι (c.periodicExtension o) := by
    simpa only [hu', he] using hxz
  have hrne : r ≠ 0 := by
    intro hz
    rw [hz, add_zero] at hend
    exact hne (cuff_trace_invariant h c o hend.symm)
  have hco (s : unitInterval) :
      e ((o + r * (s : ℝ) : ℝ) : UnitAddCircle) = cuffLeg c o r s := he _
  have hval : dist (o : UnitAddCircle) (u : UnitAddCircle) = |r| := by
    have hshort : |o - u| ≤ 1 / 2 := by simpa only [r, abs_sub_comm o u] using hr
    exact (short_coe_dist (zero_lt_one : (0 : ℝ) < 1) hshort).trans (abs_sub_comm o u)
  refine ⟨o, r, hrne, hr, hend, ?_, ?_⟩
  · intro s t hst
    have heq := hei ((hco s).trans (hst.trans (hco t).symm))
    have hd := coe_distance_of_leg (o := o) hr s t
    rw [heq, dist_self] at hd
    exact Subtype.ext (sub_eq_zero.mp (abs_eq_zero.mp
      ((mul_eq_zero.mp hd.symm).resolve_left (abs_ne_zero.mpr hrne))))
  · intro s t hst
    let w : UnitAddCircle × UnitAddCircle :=
      (((o + r * (t : ℝ) : ℝ) : UnitAddCircle), ((o + r * (s : ℝ) : ℝ) : UnitAddCircle))
    have hw : w ∈ pairedCoordinates h e := (hco s).trans (hst.trans (congrArg h.ι (hco t).symm))
    have hle := hmin w hw
    change dist (o : UnitAddCircle) (u : UnitAddCircle) ≤
      dist ((o + r * (t : ℝ) : ℝ) : UnitAddCircle) ((o + r * (s : ℝ) : ℝ) : UnitAddCircle) at hle
    rw [hval, coe_distance_of_leg hr t s] at hle
    have hab : 1 ≤ |(t : ℝ) - (s : ℝ)| :=
      le_of_mul_le_mul_left (by simpa only [mul_one] using hle) (abs_pos.mpr hrne)
    rcases le_total (s : ℝ) (t : ℝ) with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hab
      left
      refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
      · change (s : ℝ) = 0
        linarith [s.property.1, t.property.2]
      · change (t : ℝ) = 1
        linarith [s.property.1, t.property.2]
    · rw [abs_of_nonpos (sub_nonpos.mpr h)] at hab
      right
      refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
      · change (s : ℝ) = 1
        linarith [s.property.2, t.property.1]
      · change (t : ℝ) = 0
        linarith [s.property.2, t.property.1]

/-- The two shortest paired legs meet exactly at their swapped endpoints. -/
theorem cuff_leg_inter_image (h : Hyperelliptic X) (c : SimpleGeodesic X.val)
    {o r : ℝ} (hend : c.periodicExtension (o + r) = h.ι (c.periodicExtension o))
    (hcross : ∀ s t : unitInterval, cuffLeg c o r s = h.ι (cuffLeg c o r t) →
      (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0)) :
    range (cuffLeg c o r) ∩ h.ι '' range (cuffLeg c o r) =
      {c.periodicExtension o, h.ι (c.periodicExtension o)} := by
  have h₀ : cuffLeg c o r 0 = c.periodicExtension o := by
    change c.periodicExtension (o + r * 0) = _
    rw [mul_zero, add_zero]
  have h₁ : cuffLeg c o r 1 = h.ι (c.periodicExtension o) := by
    change c.periodicExtension (o + r * 1) = _
    rw [mul_one, hend]
  ext x
  rw [mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨⟨s, rfl⟩, y, ⟨t, rfl⟩, he⟩
    rcases hcross s t he.symm with ⟨hs, _⟩ | ⟨hs, _⟩
    · exact Or.inl ((congrArg (cuffLeg c o r) hs).trans h₀)
    · exact Or.inr ((congrArg (cuffLeg c o r) hs).trans h₁)
  · rintro (rfl | rfl)
    · refine ⟨⟨0, h₀⟩, _, mem_range_self 1, ?_⟩
      rw [h₁, h.ι_invol]
    · exact ⟨⟨1, h₁⟩, _, mem_range_self 0, congrArg h.ι h₀⟩

end Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientSurgeryArcChoice
