/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.CompactCollarCore
public import Bolza.PaperSkeleton.MetricPants.TrimmedCollarBands
import Mathlib.Topology.Order.DenselyOrdered

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.PlanarCuffsTail

open Set Topology Model Theta
open MetricPants.ActualCollars MetricPants.ActualEnds MetricPants.EndComparison
open MetricPants.LiftedSides MetricPants.CutCollarLift MetricPants.CutClosedCollar
open MetricPants.CutCollarTails MetricPants.CompactCollarCore MetricPants.TrimmedCollarBands
open scoped UpperHalfPlane

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {A : Collars D} {b : Bool} {z : ℍ}
variable {hz : X.val.projection z ∈ D.side b} {q : Adjacent A b} {R : ℝ}

def cutTail (hz : X.val.projection z ∈ D.side b) (δ : Width) (q : Adjacent A b) :
    Set (CutInterior A b z) :=
  (view (A := A) hz) ⁻¹' actualTail A b δ q

private theorem cutTail_image (T : InwardLift hz q) (hR : R < A.width)
    (δ : Width) (hδ : δ.val ≤ R) :
    Subtype.val '' cutTail hz δ q = closedCollar T hR ''
      ({r : Icc (0 : ℝ) R | r.val ∈ Ioo 0 δ.val} ×ˢ (univ : Set UnitAddCircle)) := by
  ext p
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨u, hpos, hlt, he⟩ := actualTail_into_closedCollar T hR δ hδ v hv
    exact ⟨u, ⟨⟨hpos, hlt⟩, mem_univ _⟩, he⟩
  · rintro ⟨u, hu, rfl⟩
    refine ⟨⟨closedCollar T hR u, closedCollar_positive T hR u hu.1.1⟩, ?_, rfl⟩
    exact positive_closedCollar_into_actualTail T hR δ hδ u hu.1.1 hu.1.2

private theorem radialStrip_closure (δ : Width) (hδ : δ.val ≤ R) :
    closure ({r : Icc (0 : ℝ) R | r.val ∈ Ioo 0 δ.val} ×ˢ (univ : Set UnitAddCircle)) =
      {u : Icc (0 : ℝ) R × UnitAddCircle | u.1.val ≤ δ.val} := by
  have himage : (Subtype.val : Icc (0 : ℝ) R → ℝ) ''
      {r : Icc (0 : ℝ) R | r.val ∈ Ioo 0 δ.val} = Ioo 0 δ.val := by
    ext r
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact hu
    · intro hr
      exact ⟨⟨r, hr.1.le, hr.2.le.trans hδ⟩, hr, rfl⟩
  rw [closure_prod_eq, closure_univ, IsEmbedding.subtypeVal.closure_eq_preimage_closure_image,
    himage, closure_Ioo δ.property.ne]
  ext u
  constructor
  · intro hu
    change (u.1.val ∈ Icc (0 : ℝ) δ.val) ∧ u.2 ∈ (univ : Set UnitAddCircle) at hu
    exact hu.1.2
  · intro hu
    exact ⟨⟨u.1.property.1, hu⟩, mem_univ _⟩

/-- In the closed cut, the radial tail closes up to the full signed band.
The closure includes the actual cuff and the circle at radius `δ`. -/
theorem closure_cutTail_image (T : InwardLift hz q) (hR : R < A.width)
    (δ : Width) (hδ : δ.val ≤ R) :
    closure (Subtype.val '' cutTail hz δ q) = closedBand T hR δ.val := by
  unfold closedBand
  rw [cutTail_image T hR δ hδ, (closedCollar_embedding T hR).closure_image_eq,
    radialStrip_closure δ hδ]

/-- In the open cut, only the positive-radius circle remains on the
frontier of the radial tail. -/
theorem mem_frontier_cutTail_iff (T : InwardLift hz q) (hR : R < A.width)
    (δ : Width) (hδ : δ.val ≤ R) (p : CutInterior A b z) :
    p ∈ frontier (cutTail hz δ q) ↔
      ∃ θ : UnitAddCircle, closedCollar T hR (⟨δ.val, δ.property.le, hδ⟩, θ) = p.val := by
  have hopen : IsOpen (cutTail hz δ q) :=
    ((actualEnds A b).open_tail δ q).preimage (view (A := A) hz).continuous
  rw [frontier, hopen.interior_eq, IsEmbedding.subtypeVal.closure_eq_preimage_closure_image,
    closure_cutTail_image T hR δ hδ]
  constructor
  · rintro ⟨hp, hout⟩
    exact closedBand_outer_coordinate T hR δ hδ p hp hout
  · rintro ⟨θ, he⟩
    have hδle : δ.val ≤ δ.val := le_rfl
    refine ⟨⟨(⟨δ.val, δ.property.le, hδ⟩, θ), hδle, he⟩, ?_⟩
    intro hp
    obtain ⟨u, _, hlt, hu⟩ := actualTail_into_closedCollar T hR δ hδ p hp
    have h := (closedCollar_embedding T hR).injective (hu.trans he.symm)
    have hr : u.1.val = δ.val := congrArg (fun v : Icc (0 : ℝ) R × UnitAddCircle => v.1.val) h
    exact hlt.ne hr

end Bolza.PaperSkeleton.MetricPants.PlanarCuffsTail
