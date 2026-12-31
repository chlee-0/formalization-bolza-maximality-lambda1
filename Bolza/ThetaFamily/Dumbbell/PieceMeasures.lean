/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.Dumbbell.Topology
public import Bolza.ThetaFamily.DoubleAtlasBall
public import Bolza.HyperbolicPants.Area
import Bolza.ThetaFamily.DoubleAtlasCuffCases

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.ThetaFamily.Dumbbell.PieceMeasures

open scoped UpperHalfPlane ENNReal BigOperators
open Set MeasureTheory
open HyperbolicPolygons.Hexagon HyperbolicPants.Gluing HyperbolicPants.Area
open PaperSkeleton.Theta (Lengths Triple)
open ThetaFamily.CuffCircle ThetaFamily.DoubleAtlasCuffCases ThetaFamily.DoubleAtlasBall
open ThetaFamily.Dumbbell.Cuffs ThetaFamily.Dumbbell.Quotient ThetaFamily.Dumbbell.Topology

instance dumbbellMeasurableSpace (l : Lengths) (t : Triple) :
    MeasurableSpace (Dumbbell l t) := borel _

instance dumbbellBorelSpace (l : Lengths) (t : Triple) : BorelSpace (Dumbbell l t) := ⟨rfl⟩

def pieceMap (l : Lengths) (t : Triple) (i : Bool × Bool) :
    Piece (hexagon l i.1) → Dumbbell l t :=
  incl l t i.1 ∘ pieceInclusion (hexagon l i.1) i.2

theorem pieceMap_continuous (l : Lengths) (t : Triple) (i : Bool × Bool) :
    Continuous (pieceMap l t i) :=
  (incl_continuous l t i.1).comp (pieceInclusion_isometry _ _).continuous

def sewnVolume (l : Lengths) (t : Triple) : Measure (Dumbbell l t) :=
  (pantsArea (hexagon l false)).map (incl l t false) +
    (pantsArea (hexagon l true)).map (incl l t true)

theorem sewnVolume_apply {l : Lengths} {t : Triple} {S : Set (Dumbbell l t)}
    (hS : MeasurableSet S) :
    sewnVolume l t S = ∑ i : Bool × Bool,
      pieceArea (hexagon l i.1) (pieceMap l t i ⁻¹' S) := by
  have hu : (Finset.univ : Finset Bool) = {false, true} := by
    ext b
    cases b <;> simp
  rw [sewnVolume, Measure.add_apply,
    Measure.map_apply (incl_continuous l t false).measurable hS,
    Measure.map_apply (incl_continuous l t true).measurable hS, Fintype.sum_prod_type]
  simp [hu, hS, pantsArea, Measure.add_apply, Measure.map_apply,
    (left_isometry (hexagon l false)).continuous.measurable,
    (right_isometry (hexagon l false)).continuous.measurable,
    (left_isometry (hexagon l true)).continuous.measurable,
    (right_isometry (hexagon l true)).continuous.measurable,
    (incl_continuous l t false).measurable hS, (incl_continuous l t true).measurable hS,
    pieceMap, pieceInclusion, preimage_comp]

theorem sewnVolume_total (l : Lengths) (t : Triple) :
    (sewnVolume l t univ).toReal = 4 * Real.pi := by
  have hP (b : Bool) : pantsArea (hexagon l b) univ ≠ ⊤ := by
    intro h
    have ha := pantsArea_eq_two_pi (hexagon l b)
    rw [h, ENNReal.toReal_top] at ha
    linarith [Real.pi_pos]
  rw [sewnVolume, Measure.add_apply,
    Measure.map_apply (incl_continuous l t false).measurable MeasurableSet.univ,
    Measure.map_apply (incl_continuous l t true).measurable MeasurableSet.univ,
    preimage_univ, preimage_univ, ENNReal.toReal_add (hP false) (hP true),
    pantsArea_eq_two_pi, pantsArea_eq_two_pi]
  ring

private theorem cuff_point_on_side {H : RightAngledHexagon} {c : Bool} {p : Piece H}
    {j : Fin 3} {s : AddCircle (period H j)}
    (h : pieceInclusion H c p = cuffParam H j s) :
    p.val ∈ H.side (cuffIndex j) := by
  obtain ⟨b, q, hq, he⟩ := cuffParam_piece H j s
  have hpq : p = q := by
    have hh := h.trans he
    cases c <;> cases b
    · exact (left_isometry H).injective hh
    · exact ((left_eq_right_iff H p q).mp hh).1
    · exact ((left_eq_right_iff H q p).mp hh.symm).1.symm
    · exact (right_isometry H).injective hh
  exact hpq.symm ▸ hq

private theorem local_piece_fibre {H : RightAngledHexagon} {b c : Bool} {p q : Piece H}
    (h : pieceInclusion H b p = pieceInclusion H c q) :
    p.val ∈ (⋃ j, H.side j) ∨ (b = c ∧ p = q) := by
  have seam (hx : p ∈ seamSet H) : p.val ∈ ⋃ j, H.side j := by
    obtain ⟨j, hj⟩ := mem_iUnion.mp (show p.val ∈ seams H from hx)
    exact mem_iUnion.mpr ⟨seamIndex j, hj⟩
  cases b <;> cases c
  · exact Or.inr ⟨rfl, (left_isometry H).injective h⟩
  · exact Or.inl (seam ((left_eq_right_iff H p q).mp h).2)
  · obtain ⟨he, hq⟩ := (left_eq_right_iff H q p).mp h.symm
    exact Or.inl (seam (he ▸ hq))
  · exact Or.inr ⟨rfl, (right_isometry H).injective h⟩

/-- Away from the sides, the literal hexagon representative is unique.
This also detects self-identifications on the same hexagon. -/
theorem pieceMap_fibre {l : Lengths} {t : Triple} {i j : Bool × Bool}
    {p : Piece (hexagon l i.1)} {q : Piece (hexagon l j.1)}
    (h : pieceMap l t i p = pieceMap l t j q) :
    p.val ∈ (⋃ k, (hexagon l i.1).side k) ∨ (i = j ∧ p.val = q.val) := by
  obtain ⟨b, c⟩ := i
  obtain ⟨d, e⟩ := j
  rcases (incl_eq_iff b d _ _).mp h with ⟨hbd, hh⟩ | ⟨k, f, u, hh, _⟩
  · subst d
    rcases local_piece_fibre (eq_of_heq hh) with hs | ⟨hce, hpq⟩
    · exact Or.inl hs
    · exact Or.inr ⟨Prod.ext rfl hce, congrArg Subtype.val hpq⟩
  · obtain ⟨k', u', hp⟩ := endPoint_on_cuff hh.symm
    exact Or.inl (mem_iUnion.mpr ⟨cuffIndex k', cuff_point_on_side hp.symm⟩)

end Bolza.ThetaFamily.Dumbbell.PieceMeasures
