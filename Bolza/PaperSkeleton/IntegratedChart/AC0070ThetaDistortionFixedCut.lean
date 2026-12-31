/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.BersDraft.ClosedDoubleRealizePants
import Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitTheta
import Bolza.PaperSkeleton.MetricPants.BolzaCuffWidth
import Bolza.PaperSkeleton.MetricPants.BolzaSignedBandDisjoint
import Bolza.PaperSkeleton.MetricPants.ReferenceCutCollar

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionFixedCut

open Set Model Theta ClosedGeodesics ClosedGeodesicsLoops
open BolzaFN.C7Theta.ReferenceGenus (fixedGenusTwo)
open R2TriangleMap.TauCetiBolzaWitness (bolzaWitness)
open MetricPants.ActualCutInputs (CutInputs exists_cutInputs)
open MetricPants.ActualHexagonsClosure (ClosedPiece project)
open MetricPants.CutArcLift (signedBoundary)
open MetricPants.CutClosedCollar (period_quotient)
open MetricPants.CutCollarLift (rawPoint rawPoint_zero signedRadius abs_signedRadius)
open MetricPants.LiftedSides (piece)
open MetricPants.ReferenceCutCollar (Radius halfBand)
open MetricPants.SignedCuffPeriodCut (boundaryAt boundaryAt_mem)
open ThetaFamily.Dumbbell.RealizeCutPants (CutPants exists_cutPants)
open scoped UpperHalfPlane

/-- The width supplied by the fixed Bolza cut for one of its three labelled banks. -/
abbrev BankWidth {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
    {b : Bool} (cut : CutInputs D b) (i : Fin 3) : Prop :=
  2 * (9 / 16 : ℝ) + translationLength X.val (cut.A.deck.element (cut.q i).val.1) / 2 <
    (systole X.val).toReal

theorem bolza_length (i : Fin 3) : BolzaFN.lengths.val i = WPLeaf.bolzaLength :=
  (BolzaFN.lengths_eq i).trans BolzaFN.length_eq.symm

/-- Use the three signed banks of one fixed Bolza pant for every twist. -/
theorem exists_fixed_cut :
    ∃ (D : PantsDecomposition fixedGenusTwo BolzaFN.lengths) (cut : CutInputs D false),
      Nonempty (CutPants cut) ∧ ∀ i, BankWidth cut i := by
  obtain ⟨d⟩ := BolzaFN.C7Theta.SlitTheta.exists_thetaDecomposition
  let D := BersDraft.ClosedDoubleRealizePants.pantsDecomposition d
  obtain ⟨cut⟩ := exists_cutInputs D false
  refine ⟨D, cut, exists_cutPants cut, fun i => ?_⟩
  exact MetricPants.BolzaCuffWidth.width_test bolzaWitness
    ((cut.A.deck.length (cut.q i).val.1).trans (bolza_length (cut.q i).val.1)).le

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {b : Bool} {cut : CutInputs D b}

private theorem raw_mem_closed (P : CutPants cut) (hL : ∀ i, l.val i = WPLeaf.bolzaLength)
    (i : Fin 3) (hw : BankWidth cut i) (r : Radius) (t : ℝ) :
    rawPoint (cut.T (cut.q i)) r.val t ∈ closure (piece X.val (D.side b) cut.z) := by
  rcases r.property.1.eq_or_lt with h | h
  · rw [← h]
    exact ((cut.T (cut.q i)).boundary.incident (rawPoint_zero _ _)).1
  · exact subset_closure (MetricPants.BolzaInwardBand.rawPoint_mem_piece P hL i hw h r.property.2 t)

private theorem raw_radial_distance (i : Fin 3) (r : Radius) (t : ℝ) :
    dist (rawPoint (cut.T (cut.q i)) r.val t) (rawPoint (cut.T (cut.q i)) 0 t) = r.val := by
  let T := cut.T (cut.q i)
  change dist (rawPoint T r.val t) (rawPoint T 0 t) = r.val
  rw [rawPoint, rawPoint, (T.motion : ℍ ≃ᵢ ℍ).dist_eq,
    show signedRadius (cut.q i).val.2 0 = 0 from by cases (cut.q i).val.2 <;> simp [signedRadius],
    MetricPants.FermiStrips.radial_distance, abs_signedRadius _ r.property.1]

/-- Read a point of the closed half-band and its centre on one perpendicular lift. -/
theorem halfBand_represented (P : CutPants cut) (hL : ∀ i, l.val i = WPLeaf.bolzaLength)
    (i : Fin 3) (hw : BankWidth cut i) (v : Radius × UnitAddCircle) :
    ∃ a x : ClosedPiece D b cut.z, project D b cut.z a ∈ signedBoundary cut.hz (cut.q i) ∧
      project D b cut.z x = halfBand P hL i hw v ∧ dist x.val a.val = v.1.val := by
  let Q := period_quotient (R := (9 / 16 : ℝ))
  let w := (Q.surjective v).choose
  let t := w.2
  let T := cut.T (cut.q i)
  let a : ClosedPiece D b cut.z := ⟨rawPoint T 0 t, (T.boundary.incident (rawPoint_zero T t)).1⟩
  let x : ClosedPiece D b cut.z := ⟨rawPoint T w.1.val t, raw_mem_closed P hL i hw w.1 t⟩
  have hcoord : w.1 = v.1 := congrArg Prod.fst (Q.surjective v).choose_spec
  refine ⟨a, x, boundaryAt_mem T t, ?_, ?_⟩
  · rfl
  · change dist (rawPoint T w.1.val t) (rawPoint T 0 t) = v.1.val
    exact (raw_radial_distance (cut := cut) i w.1 t).trans (congrArg Subtype.val hcoord)

/-- The closed bands, including their outer edges, lie on disjoint parts of the cut pant. -/
theorem closed_bands_disjoint (P : CutPants cut) (hL : ∀ i, l.val i = WPLeaf.bolzaLength)
    (hw : ∀ i, BankWidth cut i) :
    Pairwise fun i j => Disjoint (range (halfBand P hL i (hw i))) (range (halfBand P hL j (hw j))) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro z
  rintro ⟨u, hu⟩ ⟨v, hv⟩
  obtain ⟨a, x, ha, hx, hd⟩ := halfBand_represented P hL i (hw i) u
  obtain ⟨c, y, hc, hy, he⟩ := halfBand_represented P hL j (hw j) v
  have hdist : dist a.val x.val ≤ (9 / 16 : ℝ) := by
    rw [dist_comm, hd]
    exact u.1.property.2
  exact MetricPants.BolzaSignedBandDisjoint.project_ne P hL hij a c x y ha hc hdist
    (he.trans_le v.1.property.2) ((hx.trans hu).trans (hy.trans hv).symm)

end Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionFixedCut
