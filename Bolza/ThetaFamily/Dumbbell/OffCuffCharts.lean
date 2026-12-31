/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.Dumbbell.PantsCharts
public import Bolza.ThetaFamily.Dumbbell.PieceChart

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.ThetaFamily.Dumbbell.OffCuffCharts

open scoped UpperHalfPlane MatrixGroups
open Set Topology
open HyperbolicPants.Gluing
open PaperSkeleton.Theta (Lengths Triple)
open ThetaFamily.CuffCircle ThetaFamily.DoubleAtlasBall
open ThetaFamily.Dumbbell.Cuffs ThetaFamily.Dumbbell.Quotient
open ThetaFamily.Dumbbell.PieceChart ThetaFamily.Dumbbell.PantsCharts

variable {l : Lengths} {t : Triple} {b : Bool}

private theorem off_cuff_fibre {p : Pants (hexagon l b)}
    (hp : ∀ i, p ∉ range (cuffParam (hexagon l b) i)) {x : Representatives l}
    (he : incl l t b p = proj l t x) : (⟨b, p⟩ : Representatives l) = x := by
  rcases (proj_eq_iff ⟨b, p⟩ x).mp he with h | ⟨i, e, s, hp', _⟩
  · exact h
  · obtain ⟨j, hj⟩ := endPoint_on_cuff hp'.symm
    exact (hp j hj).elim

theorem off_cuff_image_open {V : Set (Pants (hexagon l b))}
    (hV : IsOpen V) (hn : ∀ p ∈ V, ∀ i, p ∉ range (cuffParam (hexagon l b) i)) :
    IsOpen (incl l t b '' V) := by
  apply (proj_quotient l t).isCoinducing.isOpen_preimage.mp
  have he : proj l t ⁻¹' (incl l t b '' V) = Sigma.mk b '' V := by
    ext x
    constructor
    · rintro ⟨p, hp, he⟩
      exact ⟨p, hp, off_cuff_fibre (hn p hp) he⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, hp, rfl⟩
  rw [he]
  have hmk : IsOpenMap (@Sigma.mk Bool (fun c => Pants (hexagon l c)) b) :=
    isOpenMap_sigmaMk
  exact hmk V hV

private theorem off_cuff_incl (A : PantsChart (hexagon l b)) :
    IsOpenEmbedding (fun x : A.dom => incl l t b x.val) := by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap
  · exact ((proj_quotient l t).continuous.comp continuous_sigmaMk).comp continuous_subtypeVal
  · intro p q h
    exact Subtype.ext (same_side_injective l b
      (off_cuff_fibre (A.offCuff p.val p.property) (x := ⟨b, q.val⟩) h))
  · intro W hW
    have hW' := A.isOpen_dom.isOpenEmbedding_subtypeVal.isOpenMap W hW
    have he : (fun x : A.dom => incl l t b x.val) '' W = incl l t b '' (Subtype.val '' W) :=
      (image_image _ _ _).symm
    rw [he]
    exact off_cuff_image_open hW' (by rintro _ ⟨p, _, rfl⟩; exact A.offCuff p.val p.property)

private theorem lift_pantsChart (A : PantsChart (hexagon l b)) :
    ∃ C : PieceChart l t (fun _ => pieceOrientation), C.dom = incl l t b '' A.dom := by
  let f : A.dom → Dumbbell l t := fun x => incl l t b x.val
  have hf : IsOpenEmbedding f := off_cuff_incl A
  have hu : range f = incl l t b '' A.dom := by
    ext z
    exact ⟨fun ⟨p, hp⟩ => ⟨p.val, p.property, hp⟩, fun ⟨p, hp, hz⟩ => ⟨⟨p, hp⟩, hz⟩⟩
  let e : A.dom ≃ₜ range f := hf.isEmbedding.toHomeomorph
  refine ⟨⟨range f, A.coord ∘ e.symm, hf.isOpen_range,
    A.isOpenEmbedding_coord.comp e.symm.isOpenEmbedding, ?_⟩, hu⟩
  intro d c
  by_cases hdb : d = b
  · subst d
    obtain ⟨a, ha⟩ := A.pieces c
    refine ⟨fun _ => a, fun q hq => ⟨false, ?_⟩⟩
    have hq' : pieceInclusion (hexagon l b) c q ∈ A.dom := by
      obtain ⟨p, he⟩ := hq
      have hpq : p.val = pieceInclusion (hexagon l b) c q :=
        same_side_injective l b (off_cuff_fibre (A.offCuff p.val p.property)
          (x := ⟨b, pieceInclusion (hexagon l b) c q⟩) he)
      exact hpq ▸ p.property
    have hI : e ⟨pieceInclusion (hexagon l b) c q, hq'⟩ =
        ⟨incl l t b (pieceInclusion (hexagon l b) c q), hq⟩ := rfl
    change A.coord (e.symm ⟨incl l t b (pieceInclusion (hexagon l b) c q), hq⟩) = _
    rw [← hI, e.symm_apply_apply]
    exact ha q hq'
  · refine ⟨fun _ => 1, fun q hq => ?_⟩
    obtain ⟨p, he⟩ := hq
    have hs : b = d := congrArg Sigma.fst (off_cuff_fibre (A.offCuff p.val p.property)
      (x := ⟨d, pieceInclusion (hexagon l d) c q⟩) he)
    exact (hdb hs.symm).elim

/-- All pants interiors and seam points give genuine quotient charts. -/
theorem off_cuff_pieceChart (l : Lengths) (t : Triple) (b : Bool) (p : Pants (hexagon l b))
    (hp : ∀ i, p ∉ range (cuffParam (hexagon l b) i)) :
    ∃ A : PieceChart l t (fun _ => pieceOrientation), incl l t b p ∈ A.dom := by
  obtain ⟨A, hA⟩ := off_cuff_pantsChart (hexagon l b) p hp
  obtain ⟨C, hC⟩ := lift_pantsChart (t := t) A
  exact ⟨C, hC.symm ▸ mem_image_of_mem (incl l t b) hA⟩

end Bolza.ThetaFamily.Dumbbell.OffCuffCharts
