/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.MetricPants.BolzaInwardBand
import Bolza.PaperSkeleton.MetricPants.SignedCuffPeriodCut

/-! The closed inward band of a cut reference pant, with the angular
origin supplied by its signed boundary lift. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.PaperSkeleton.MetricPants.ReferenceCutCollar

open Set Topology Model Theta ClosedGeodesics ClosedGeodesicsLoops
open ActualCutInputs (CutInputs)
open BoundaryOrbits CutArcLift CutCollarLift CutCollarPeriod CutPieceCover CutSideHomeomorph
open CutClosedCollar (Cut period_quotient)
open FermiStrips (chart)
open LiftedSides (piece)
open ThetaFamily.Dumbbell.RealizeCutPants (CutPants)
open ThinPartFermiQuotient (circle_eq_iff)
open scoped UpperHalfPlane

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {b : Bool} {I : CutInputs D b}

abbrev Radius := ↥(Icc (0 : ℝ) (9 / 16))

variable (P : CutPants I) (hL : ∀ k, l.val k = WPLeaf.bolzaLength) (i : Fin 3)
variable (hWidth : 2 * (9 / 16 : ℝ) + translationLength X.val (I.A.deck.element (I.q i).val.1) / 2 <
    (systole X.val).toReal)

include P hL hWidth in
private theorem raw_mem_closure (r : Radius) (t : ℝ) :
    rawPoint (I.T (I.q i)) r.val t ∈ closure (piece X.val (D.side b) I.z) := by
  rcases r.property.1.eq_or_lt with h | h
  · rw [← h]
    exact ((I.T (I.q i)).boundary.incident (rawPoint_zero (I.T (I.q i)) t)).1
  · exact subset_closure (BolzaInwardBand.rawPoint_mem_piece P hL i hWidth h r.property.2 t)

private def raw (u : Radius × ℝ) : Cut I.A b I.z :=
  cutProject X.val _ ⟨rawPoint (I.T (I.q i)) u.1.val u.2, raw_mem_closure P hL i hWidth u.1 u.2⟩

private theorem forget_raw (r : Radius) (t : ℝ) :
    forgetCut X.val _ (raw P hL i hWidth (r, t)) =
      X.val.projection (chart (I.A.axis (I.q i).val.1) (signedRadius (I.q i).val.2 r.val, t)) := by
  unfold raw
  rw [forgetCut_proj]
  exact projection_invariant X.val (I.T (I.q i)).motion _

private theorem raw_fiber (u v : Radius × ℝ) :
    raw P hL i hWidth u = raw P hL i hWidth v ↔
      (u.1, (u.2 : UnitAddCircle)) = (v.1, (v.2 : UnitAddCircle)) := by
  let q := I.q i
  let T := I.T q
  constructor
  · intro h
    have hp := congrArg (forgetCut X.val (piece X.val (D.side b) I.z)) h
    change forgetCut X.val _ (raw P hL i hWidth (u.1, u.2)) =
      forgetCut X.val _ (raw P hL i hWidth (v.1, v.2)) at hp
    rw [forget_raw P hL i hWidth u.1 u.2, forget_raw P hL i hWidth v.1 v.2] at hp
    have hRad (p : Radius × ℝ) : |signedRadius q.val.2 p.1.val| ≤ 9 / 16 := by
      rw [abs_signedRadius q.val.2 p.1.property.1]
      exact p.1.property.2
    obtain ⟨n, hn⟩ := (SystolicCuffCylinder.projection_eq_iff (I.A.axis q.val.1) hWidth
      (u := (signedRadius q.val.2 u.1.val, u.2)) (v := (signedRadius q.val.2 v.1.val, v.2))
      (hRad u) (hRad v)).mp hp
    have hr : signedRadius q.val.2 u.1.val = signedRadius q.val.2 v.1.val :=
      congrArg Prod.fst hn
    have ht : u.2 + (n : ℝ) = v.2 := congrArg Prod.snd hn
    exact Prod.ext (Subtype.ext ((signedRadius_injective q.val.2) hr))
      ((circle_eq_iff u.2 v.2).mpr ⟨n, ht.symm⟩)
  · intro h
    have hr := congrArg (fun p : Radius × UnitAddCircle => p.1.val) h
    obtain ⟨n, hn⟩ := (circle_eq_iff u.2 v.2).mp (congrArg Prod.snd h)
    unfold raw
    apply (cutProject_eq_iff X.val _ _ _).mpr
    exact ⟨⟨_, cuff_period_stabilizes T n⟩,
      (rawPoint_moved T n u.1.val u.2).trans (congrArg₂ (rawPoint T) hr hn.symm)⟩

/-- The outward closed half-band in the cut, up to radius `9/16`. -/
def halfBand (p : Radius × UnitAddCircle) : Cut I.A b I.z :=
  raw P hL i hWidth ((period_quotient (R := (9 / 16 : ℝ))).surjective p).choose

private theorem halfBand_at (u : Radius × ℝ) :
    halfBand P hL i hWidth (u.1, (u.2 : UnitAddCircle)) = raw P hL i hWidth u := by
  unfold halfBand
  exact (raw_fiber P hL i hWidth _ _).mpr
    ((period_quotient (R := (9 / 16 : ℝ))).surjective (u.1, (u.2 : UnitAddCircle))).choose_spec

theorem halfBand_forget (r : Radius) (t : ℝ) :
    forgetCut X.val _ (halfBand P hL i hWidth (r, (t : UnitAddCircle))) =
      X.val.projection (chart (I.A.axis (I.q i).val.1) (signedRadius (I.q i).val.2 r.val, t)) :=
  (congrArg (forgetCut X.val _) (halfBand_at P hL i hWidth (r, t))).trans (forget_raw P hL i hWidth r t)

theorem halfBand_center (r : Radius) (t : UnitAddCircle) (hr : r.val = 0) :
    halfBand P hL i hWidth (r, t) ∈ signedBoundary I.hz (I.q i) := by
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective t
  rw [halfBand_at P hL i hWidth (r, s)]
  unfold raw
  refine (projects_into_signed_boundary_iff I.hz (I.q i) _).mpr
    ⟨(I.T (I.q i)).boundary, (I.T (I.q i)).signed_label, ?_⟩
  change rawPoint (I.T (I.q i)) r.val s ∈ (I.T (I.q i)).boundary.axis
  rw [hr]
  exact rawPoint_zero _ _

theorem halfBand_positive (r : Radius) (t : UnitAddCircle) (hr : 0 < r.val) :
    halfBand P hL i hWidth (r, t) ∈ cutInterior X.val (piece X.val (D.side b) I.z) := by
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective t
  rw [halfBand_at P hL i hWidth (r, s)]
  unfold raw
  exact (projects_into_interior_iff X.val _ _).mpr
    (BolzaInwardBand.rawPoint_mem_piece P hL i hWidth hr r.property.2 s)

theorem halfBand_embedding : IsClosedEmbedding (halfBand P hL i hWidth) := by
  letI : T2Space (Cut I.A b I.z) := cutPiece_t2 X.val _
  have hRaw : Continuous (raw P hL i hWidth) :=
    (cutProject_continuous X.val _).comp
      (((rawPoint_continuous (I.T (I.q i))).comp
        ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd)).subtype_mk _)
  let Q := period_quotient (R := (9 / 16 : ℝ))
  have hComp : (halfBand P hL i hWidth) ∘ (fun u : Radius × ℝ => (u.1, (u.2 : UnitAddCircle))) =
      raw P hL i hWidth := funext (halfBand_at P hL i hWidth)
  have hc : Continuous (halfBand P hL i hWidth) :=
    Q.continuous_comp_iff.mp (hComp.symm ▸ hRaw)
  apply hc.isClosedEmbedding
  intro u v he
  obtain ⟨u, rfl⟩ := Q.surjective u
  obtain ⟨v, rfl⟩ := Q.surjective v
  exact (raw_fiber P hL i hWidth u v).mp
    ((halfBand_at P hL i hWidth u).symm.trans (he.trans (halfBand_at P hL i hWidth v)))


/-- At radius zero the full-width collar has the existing signed
cuff parametrization, with its angular origin and period. -/
theorem halfBand_zero (r : Radius) (t : ℝ) (hr : r.val = 0) :
    halfBand P hL i hWidth (r, (t : UnitAddCircle)) =
      SignedCuffPeriodCut.boundaryAt (I.T (I.q i)) t := by
  rw [halfBand_at P hL i hWidth (r, t)]
  unfold raw SignedCuffPeriodCut.boundaryAt
  apply congrArg (cutProject X.val _)
  exact Subtype.ext (congrArg (fun s => rawPoint (I.T (I.q i)) s t) hr)

private def inwardChart (i : Fin 3) : (ℝ × ℝ) ≃ₜ ℍ :=
  let radial := if (I.q i).val.2 then Homeomorph.refl ℝ else Homeomorph.neg ℝ
  (radial.prodCongr (Homeomorph.refl ℝ)).trans
    ((chart (I.A.axis (I.q i).val.1)).trans
      ((I.T (I.q i)).motion : ℍ ≃ᵢ ℍ).toHomeomorph)

private theorem inwardChart_apply (p : ℝ × ℝ) :
    inwardChart (I := I) i p = rawPoint (I.T (I.q i)) p.1 p.2 := by
  rcases p with ⟨r, t⟩
  cases h : (I.q i).val.2 <;>
    simp [inwardChart, rawPoint, signedRadius, h, Prod.map]

include P hL hWidth in
private theorem inverse_radius_nonneg {z : ℍ}
    (hz : z ∈ closure (piece X.val (D.side b) I.z)) :
    0 ≤ ((inwardChart (I := I) i).symm z).1 := by
  let E := inwardChart (I := I) i
  let f : ℍ → ℝ := fun x => (E.symm x).1
  let C := piece X.val (D.side b) I.z
  have hf : Continuous f := continuous_fst.comp E.symm.continuous
  have hn (x : ℍ) (hx : x ∈ C) : f x ≠ 0 := by
    intro h0
    change (E.symm x).1 = 0 at h0
    have hAxis : x ∈ (I.T (I.q i)).boundary.axis := by
      have hE : E (E.symm x) = rawPoint (I.T (I.q i)) 0 (E.symm x).2 := by
        rw [show E (E.symm x) = rawPoint (I.T (I.q i)) (E.symm x).1 (E.symm x).2
          from inwardChart_apply i (E.symm x), h0]
      rw [E.apply_symm_apply] at hE
      rw [hE]
      exact rawPoint_zero _ _
    exact ((I.T (I.q i)).boundary.incident hAxis).2
      ((LiftedSides.piece_open (D.openSide b)).interior_eq.symm ▸ hx)
  have hC : IsPreconnected C := isPreconnected_connectedComponentIn
  have hp : E ((1 / 2 : ℝ), 0) ∈ C := by
    change inwardChart (I := I) i ((1 / 2 : ℝ), 0) ∈ C
    rw [inwardChart_apply]
    exact BolzaInwardBand.rawPoint_mem_piece P hL i hWidth (by norm_num) (by norm_num) 0
  have hpRad : f (E ((1 / 2 : ℝ), 0)) = 1 / 2 := by
    change (E.symm (E ((1 / 2 : ℝ), 0))).1 = 1 / 2
    rw [E.symm_apply_apply]
  have hSide : MapsTo f C (Ioi 0) := by
    rcases hC.mapsTo_Ioi_or_Iio hf.continuousOn hn with h | h
    · exact h
    · have hneg : f (E ((1 / 2 : ℝ), 0)) < 0 := h hp
      rw [hpRad] at hneg
      norm_num at hneg
  exact closure_minimal (fun x hx => (show 0 < f x from hSide hx).le)
    (isClosed_le continuous_const hf) hz

/-- The sub-band with radius strictly below `9/16` is open in
the closed cut. It includes the zero-radius bank. -/
theorem halfBand_inner_open :
    IsOpen (halfBand P hL i hWidth '' {p : Radius × UnitAddCircle | p.1.val < 9 / 16}) := by
  let E := inwardChart (I := I) i
  let C := piece X.val (D.side b) I.z
  let U : Set (closure C) := {x | (E.symm x.val).1 < 9 / 16}
  have hU : IsOpen U :=
    isOpen_lt (continuous_fst.comp (E.symm.continuous.comp continuous_subtypeVal)) continuous_const
  have hImage : cutProject X.val C '' U =
      halfBand P hL i hWidth '' {p : Radius × UnitAddCircle | p.1.val < 9 / 16} := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      let u := E.symm z.val
      have hr : 0 ≤ u.1 := inverse_radius_nonneg P hL i hWidth z.property
      have hlt : u.1 < 9 / 16 := hz
      let r : Radius := ⟨u.1, hr, hlt.le⟩
      refine ⟨(r, (u.2 : UnitAddCircle)), hlt, ?_⟩
      rw [halfBand_at P hL i hWidth (r, u.2)]
      apply congrArg (cutProject X.val C)
      exact Subtype.ext ((inwardChart_apply i u).symm.trans (E.apply_symm_apply z.val))
    · rintro ⟨⟨r, t⟩, hr, rfl⟩
      obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective t
      let z : closure C :=
        ⟨rawPoint (I.T (I.q i)) r.val s, raw_mem_closure P hL i hWidth r s⟩
      refine ⟨z, ?_, (halfBand_at P hL i hWidth (r, s)).symm⟩
      change (E.symm (rawPoint (I.T (I.q i)) r.val s)).1 < 9 / 16
      rw [← inwardChart_apply i (r.val, s), show inwardChart (I := I) i = E from rfl,
        E.symm_apply_apply]
      exact hr
  rw [← hImage]
  exact (cutProject_covering X.val C).isOpenMap U hU

/-- Every frontier point of the closed band is on its outer circle. -/
theorem halfBand_frontier_subset :
    frontier (range (halfBand P hL i hWidth)) ⊆
      halfBand P hL i hWidth '' {p : Radius × UnitAddCircle | p.1.val = 9 / 16} := by
  intro x hx
  have hClosed := (halfBand_embedding P hL i hWidth).isClosed_range
  rw [frontier, hClosed.closure_eq] at hx
  obtain ⟨⟨r, t⟩, rfl⟩ := hx.1
  refine ⟨(r, t), ?_, rfl⟩
  by_contra hne
  have hlt : r.val < 9 / 16 := lt_of_le_of_ne r.property.2 hne
  have hSubset : halfBand P hL i hWidth '' {p : Radius × UnitAddCircle | p.1.val < 9 / 16} ⊆
      range (halfBand P hL i hWidth) := image_subset_range _ _
  exact hx.2 ((halfBand_inner_open P hL i hWidth).subset_interior_iff.mpr hSubset
    ⟨(r, t), hlt, rfl⟩)

end Bolza.PaperSkeleton.MetricPants.ReferenceCutCollar

#print axioms Bolza.PaperSkeleton.MetricPants.ReferenceCutCollar.halfBand_forget
#print axioms Bolza.PaperSkeleton.MetricPants.ReferenceCutCollar.halfBand_center
#print axioms Bolza.PaperSkeleton.MetricPants.ReferenceCutCollar.halfBand_positive
#print axioms Bolza.PaperSkeleton.MetricPants.ReferenceCutCollar.halfBand_embedding
#print axioms Bolza.PaperSkeleton.MetricPants.ReferenceCutCollar.halfBand_zero
#print axioms Bolza.PaperSkeleton.MetricPants.ReferenceCutCollar.halfBand_inner_open
#print axioms Bolza.PaperSkeleton.MetricPants.ReferenceCutCollar.halfBand_frontier_subset
