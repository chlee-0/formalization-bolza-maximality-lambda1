/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.CutClosedCollar
public import Bolza.PaperSkeleton.MetricPants.ActualEnds

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.CutCollarTails

open Set Topology Model Theta
open MetricPants.ActualCollars MetricPants.ActualEnds MetricPants.EndComparison
open MetricPants.CutArcLift MetricPants.CutSideHomeomorph MetricPants.LiftedSides
open MetricPants.CutCollarLift MetricPants.CutClosedCollar MetricPants.FermiStrips
open scoped UpperHalfPlane

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {A : Collars D} {b : Bool} {z : ℍ}
variable {hz : X.val.projection z ∈ D.side b} {q : Adjacent A b} {R : ℝ}

theorem closedCollar_positive (T : InwardLift hz q) (hR : R < A.width)
    (p : Icc (0 : ℝ) R × UnitAddCircle) (hp : 0 < p.1.val) :
    closedCollar T hR p ∈ cutInterior X.val (piece X.val (D.side b) z) := by
  obtain ⟨u, rfl⟩ := (period_quotient (R := R)).surjective p
  rw [closedCollar_at]
  exact rawClosed_positive T hR u hp

theorem closedCollar_boundary (T : InwardLift hz q) (hR : R < A.width)
    (p : Icc (0 : ℝ) R × UnitAddCircle) (hp : p.1.val = 0) :
    closedCollar T hR p ∈ signedBoundary hz q := by
  obtain ⟨u, rfl⟩ := (period_quotient (R := R)).surjective p
  rw [closedCollar_at]
  exact rawClosed_boundary T hR u hp

theorem closedCollars_disjoint {q' : Adjacent A b} (T : InwardLift hz q) (T' : InwardLift hz q')
    (hR : R < A.width) (hne : q ≠ q') :
    Disjoint (range (closedCollar T hR)) (range (closedCollar T' hR)) := by
  apply disjoint_left.mpr
  rintro p ⟨u, hu⟩ ⟨v, hv⟩
  have he := hu.trans hv.symm
  rcases u.1.property.1.eq_or_lt with hzero | hpos
  · have hbu := closedCollar_boundary T hR u hzero.symm
    rcases v.1.property.1.eq_or_lt with hzero' | hpos'
    · exact disjoint_left.mp (signedBoundary_disjoint hz hne) hbu
        (he.symm ▸ closedCollar_boundary T' hR v hzero'.symm)
    · exact signedBoundary_outside hz q hbu (he.symm ▸ closedCollar_positive T' hR v hpos')
  · rcases v.1.property.1.eq_or_lt with hzero' | hpos'
    · exact signedBoundary_outside hz q' (closedCollar_boundary T' hR v hzero'.symm)
        (he ▸ closedCollar_positive T hR u hpos)
    · obtain ⟨x, rfl⟩ := (period_quotient (R := R)).surjective u
      obtain ⟨y, rfl⟩ := (period_quotient (R := R)).surjective v
      rw [closedCollar_at, closedCollar_at] at he
      have hproj := congrArg (forgetCut X.val (piece X.val (D.side b) z)) he
      rw [forget_rawClosed, forget_rawClosed] at hproj
      have hradX : |signedRadius q.val.2 x.1.val| < A.width :=
        (abs_signedRadius _ x.1.property.1).trans_lt (x.1.property.2.trans_lt hR)
      have hradY : |signedRadius q'.val.2 y.1.val| < A.width :=
        (abs_signedRadius _ y.1.property.1).trans_lt (y.1.property.2.trans_lt hR)
      obtain ⟨hi, hr⟩ := projected_chart_eq A
        (u := (signedRadius q.val.2 x.1.val, x.2)) (v := (signedRadius q'.val.2 y.1.val, y.2))
        hradX hradY hproj
      have hs : q.val.2 = q'.val.2 := by
        cases hq : q.val.2 <;> cases hq' : q'.val.2
        · rfl
        · exfalso
          simp [signedRadius, hq, hq'] at hr
          linarith only [hr, hpos, hpos']
        · exfalso
          simp [signedRadius, hq, hq'] at hr
          linarith only [hr, hpos, hpos']
        · rfl
      exact hne (Subtype.ext (Prod.ext hi hs))

private theorem radial_of_half {r : ℝ} {s : Bool} {u : ℝ}
    (hu : u ∈ if s then Ioo 0 r else Ioo (-r) 0) :
    signedRadius s |u| = u ∧ 0 < |u| ∧ |u| < r := by
  cases s
  · have h₀ : -r < u ∧ u < 0 := hu
    rw [abs_of_neg h₀.2]
    exact ⟨neg_neg u, neg_pos.mpr h₀.2, by linarith only [h₀.1]⟩
  · have h₀ : 0 < u ∧ u < r := hu
    rw [abs_of_nonneg h₀.1.le]
    exact ⟨rfl, h₀.1, h₀.2⟩

private theorem forget_closedCollar_at (T : InwardLift hz q) (hR : R < A.width)
    (u : Icc (0 : ℝ) R) (t : ℝ) :
    forgetCut X.val (piece X.val (D.side b) z) (closedCollar T hR (u, (t : UnitAddCircle))) =
      X.val.projection (chart (A.axis q.val.1) (signedRadius q.val.2 u.val, t)) :=
  (congrArg (forgetCut X.val (piece X.val (D.side b) z)) (closedCollar_at T hR (u, t))).trans
    (forget_rawClosed T hR (u, t))

/-- Every point in a narrower actual end tail, viewed in the cut, has a
positive radial coordinate below the tail width in its signed collar. -/
theorem actualTail_into_closedCollar (T : InwardLift hz q) (hR : R < A.width)
    (δ : Width) (hδ : δ.val ≤ R)
    (p : cutInterior X.val (piece X.val (D.side b) z))
    (hp : sideHomeomorph X.val hz (D.openSide b) (D.connectedSide b) p ∈ actualTail A b δ q) :
    ∃ u : Icc (0 : ℝ) R × UnitAddCircle,
      0 < u.1.val ∧ u.1.val < δ.val ∧ closedCollar T hR u = p.val := by
  have hh := hp
  change (sideHomeomorph X.val hz (D.openSide b) (D.connectedSide b) p).val ∈
    halfImage A (min δ.val A.width) q.val at hh
  rw [sideHomeomorph_apply] at hh
  obtain ⟨_, ⟨⟨r, t⟩, hr, rfl⟩, ht⟩ := hh
  have hr' : r ∈ (if q.val.2 then Ioo 0 (min δ.val A.width) else Ioo (-min δ.val A.width) 0) :=
    hr.1
  obtain ⟨he, hpos, hlt⟩ := radial_of_half hr'
  have hd := hlt.trans_le (min_le_left δ.val A.width)
  let u : Icc (0 : ℝ) R := ⟨|r|, hpos.le, hd.le.trans hδ⟩
  let U : Icc (0 : ℝ) R × UnitAddCircle := (u, (t : UnitAddCircle))
  have hU := closedCollar_positive T hR U hpos
  have hlabel : forgetCut X.val _ (closedCollar T hR U) = forgetCut X.val _ p.val := by
    calc
      _ = X.val.projection (chart (A.axis q.val.1) (signedRadius q.val.2 |r|, t)) :=
        forget_closedCollar_at T hR u t
      _ = _ := (congrArg (fun s : ℝ => X.val.projection (chart (A.axis q.val.1) (s, t))) he).trans ht
  have heq := sideView_injective X.val (S := D.side b) (z := z)
    (show sideView X.val ⟨closedCollar T hR U, hU⟩ = sideView X.val p from Subtype.ext hlabel)
  exact ⟨U, hpos, hd, congrArg Subtype.val heq⟩

theorem positive_closedCollar_into_actualTail (T : InwardLift hz q) (hR : R < A.width)
    (δ : Width) (hδ : δ.val ≤ R) (u : Icc (0 : ℝ) R × UnitAddCircle)
    (hpos : 0 < u.1.val) (hlt : u.1.val < δ.val) :
    sideHomeomorph X.val hz (D.openSide b) (D.connectedSide b)
      ⟨closedCollar T hR u, closedCollar_positive T hR u hpos⟩ ∈ actualTail A b δ q := by
  obtain ⟨v, rfl⟩ := (period_quotient (R := R)).surjective u
  let U : Icc (0 : ℝ) R × UnitAddCircle := (v.1, (v.2 : UnitAddCircle))
  let p : cutInterior X.val (piece X.val (D.side b) z) :=
    ⟨closedCollar T hR U, closedCollar_positive T hR U hpos⟩
  have he : (sideHomeomorph X.val hz (D.openSide b) (D.connectedSide b) p).val =
      X.val.projection (chart (A.axis q.val.1) (signedRadius q.val.2 v.1.val, v.2)) :=
    (sideHomeomorph_apply X.val hz (D.openSide b) (D.connectedSide b) p).trans
      (forget_closedCollar_at T hR v.1 v.2)
  change (sideHomeomorph X.val hz (D.openSide b) (D.connectedSide b) p).val ∈
    halfImage A (min δ.val A.width) q.val
  rw [he, min_eq_left (hδ.trans hR.le)]
  refine ⟨_, ⟨(signedRadius q.val.2 v.1.val, v.2), ⟨?_, mem_univ _⟩, rfl⟩, rfl⟩
  cases q.val.2
  · exact ⟨neg_lt_neg hlt, neg_lt_zero.mpr hpos⟩
  · exact ⟨hpos, hlt⟩

end Bolza.PaperSkeleton.MetricPants.CutCollarTails
