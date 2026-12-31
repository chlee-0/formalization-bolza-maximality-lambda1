/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.Dumbbell.Quotient
import Bolza.HyperbolicPants.Topology
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Separation.Regular

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.ThetaFamily.Dumbbell.Topology

open Set _root_.Topology
open HyperbolicPants.Gluing
open PaperSkeleton.Theta (Lengths Triple)
open ThetaFamily.Dumbbell.Cuffs ThetaFamily.Dumbbell.Quotient

private instance representativesCompact (l : Lengths) : CompactSpace (Representatives l) := by
  have h : range (@Sigma.mk Bool (fun b => Pants (hexagon l b)) false) ∪
      range (@Sigma.mk Bool (fun b => Pants (hexagon l b)) true) = univ := by
    apply eq_univ_of_forall
    rintro ⟨b, p⟩
    cases b
    · exact Or.inl ⟨p, rfl⟩
    · exact Or.inr ⟨p, rfl⟩
  refine ⟨?_⟩
  rw [← h]
  exact (isCompact_range continuous_sigmaMk).union (isCompact_range continuous_sigmaMk)

instance dumbbellCompact (l : Lengths) (t : Triple) : CompactSpace (Dumbbell l t) :=
  inferInstanceAs (CompactSpace (_root_.Quotient (sewingSetoid l t)))

private theorem paired_closed (l : Lengths) (t : Triple) :
    IsClosed {xy : Representatives l × Representatives l | Paired l t xy.1 xy.2} := by
  have he : {xy : Representatives l × Representatives l | Paired l t xy.1 xy.2} =
      ⋃ k : Fin 3 × Bool, range (fun s : AddCircle (l.val k.1) =>
        (endPoint l t k.1 k.2 s, endPoint l t k.1 (!k.2) s)) := by
    ext ⟨x, y⟩
    rw [mem_iUnion]
    constructor
    · rintro ⟨i, e, s, hx, hy⟩
      exact ⟨(i, e), s, Prod.ext hx.symm hy.symm⟩
    · rintro ⟨⟨i, e⟩, s, h⟩
      exact ⟨i, e, s, (congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩
  rw [he]
  apply isClosed_iUnion_of_finite
  rintro ⟨i, e⟩
  letI lengthPos : Fact (0 < l.val i) := ⟨l.property i⟩
  exact (isCompact_range ((endPoint_continuous l t i e).prodMk
    (endPoint_continuous l t i (!e)))).isClosed

private theorem proj_relation_closed (l : Lengths) (t : Triple) :
    IsClosed {xy : Representatives l × Representatives l | proj l t xy.1 = proj l t xy.2} := by
  have he : {xy : Representatives l × Representatives l | proj l t xy.1 = proj l t xy.2} =
      diagonal (Representatives l) ∪ {xy | Paired l t xy.1 xy.2} := by
    ext ⟨x, y⟩
    exact proj_eq_iff x y
  rw [he]
  exact isClosed_diagonal.union (paired_closed l t)

theorem proj_closedMap (l : Lengths) (t : Triple) : IsClosedMap (proj l t) := by
  intro K hK
  apply (proj_quotient l t).isCoinducing.isClosed_preimage.mp
  have he : proj l t ⁻¹' (proj l t '' K) =
      Prod.snd '' ((K ×ˢ (univ : Set (Representatives l))) ∩
        {xy : Representatives l × Representatives l | proj l t xy.1 = proj l t xy.2}) := by
    ext y
    constructor
    · rintro ⟨x, hx, hxy⟩
      exact ⟨(x, y), ⟨⟨hx, mem_univ _⟩, hxy⟩, rfl⟩
    · rintro ⟨⟨x, z⟩, ⟨⟨hx, _⟩, hxy⟩, rfl⟩
      exact ⟨x, hx, hxy⟩
  rw [he]
  exact isClosedMap_snd_of_compactSpace _ ((hK.prod isClosed_univ).inter
    (proj_relation_closed l t))

private theorem closed_fibre (l : Lengths) (t : Triple) (z : Dumbbell l t) :
    IsClosed (proj l t ⁻¹' {z}) := by
  obtain ⟨x, rfl⟩ := (proj_quotient l t).surjective z
  exact (proj_relation_closed l t).preimage (continuous_id.prodMk continuous_const)

instance dumbbellHausdorff (l : Lengths) (t : Triple) : T2Space (Dumbbell l t) := by
  constructor
  intro z w hzw
  let p := proj l t
  have hd : Disjoint (p ⁻¹' {z}) (p ⁻¹' {w}) := by
    refine disjoint_left.mpr (fun x hx hw => hzw ?_)
    exact (mem_singleton_iff.mp hx).symm.trans (mem_singleton_iff.mp hw)
  obtain ⟨U, V, hU, hV, hzu, hwv, huv⟩ :=
    normal_separation (closed_fibre l t z) (closed_fibre l t w) hd
  refine ⟨(p '' Uᶜ)ᶜ, (p '' Vᶜ)ᶜ,
    (proj_closedMap l t _ hU.isClosed_compl).isOpen_compl,
    (proj_closedMap l t _ hV.isClosed_compl).isOpen_compl, ?_, ?_, ?_⟩
  · rintro ⟨x, hx, hxz⟩
    exact hx (hzu (mem_singleton_iff.mpr hxz))
  · rintro ⟨x, hx, hxw⟩
    exact hx (hwv (mem_singleton_iff.mpr hxw))
  · refine disjoint_left.mpr ?_
    intro y hyU hyV
    obtain ⟨x, rfl⟩ := (proj_quotient l t).surjective y
    exact disjoint_left.mp huv
      (not_not.mp (fun hx => hyU ⟨x, hx, rfl⟩))
      (not_not.mp (fun hx => hyV ⟨x, hx, rfl⟩))

theorem incl_continuous (l : Lengths) (t : Triple) (b : Bool) : Continuous (incl l t b) :=
  (proj_quotient l t).continuous.comp continuous_sigmaMk

theorem incl_cover (l : Lengths) (t : Triple) :
    range (incl l t false) ∪ range (incl l t true) = univ := by
  apply eq_univ_of_forall
  intro z
  obtain ⟨⟨b, p⟩, rfl⟩ := (proj_quotient l t).surjective z
  cases b
  · exact Or.inl ⟨p, rfl⟩
  · exact Or.inr ⟨p, rfl⟩

instance dumbbellConnected (l : Lengths) (t : Triple) : ConnectedSpace (Dumbbell l t) := by
  apply connectedSpace_iff_univ.mpr
  rw [← incl_cover l t]
  have hi : (range (incl l t false) ∩ range (incl l t true)).Nonempty :=
    ⟨proj l t (endPoint l t 0 false 0), ⟨(endPoint l t 0 false 0).2, rfl⟩,
      ⟨(endPoint l t 0 true 0).2, (glue_eq l t 0 0).symm⟩⟩
  exact IsConnected.union hi (isConnected_range (incl_continuous l t false))
    (isConnected_range (incl_continuous l t true))

end Bolza.ThetaFamily.Dumbbell.Topology
