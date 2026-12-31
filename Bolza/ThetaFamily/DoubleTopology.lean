/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.Double
import Bolza.HyperbolicPants.Topology
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Separation.Regular

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.ThetaFamily.DoubleTopology
open Set Topology
open HyperbolicPolygons.Hexagon HyperbolicPants.Gluing
open ThetaFamily.CuffCircle ThetaFamily.Double

instance doubleCompact (H : RightAngledHexagon) (t : Fin 3 → ℝ) :
    CompactSpace (Double H t) :=
  inferInstanceAs (CompactSpace (Quotient (doubleSetoid H t)))

private theorem cross_closed (H : RightAngledHexagon) (t : Fin 3 → ℝ) :
    IsClosed {pq : Pants H × Pants H | Cross H t pq.1 pq.2} := by
  have he : {pq : Pants H × Pants H | Cross H t pq.1 pq.2} =
      ⋃ i : Fin 3, range (fun s : AddCircle (period H i) => (cuffParam H i s, paired H t i s)) := by
    ext ⟨p, q⟩
    rw [mem_iUnion]
    constructor
    · rintro ⟨i, s, hp, hq⟩
      exact ⟨i, s, Prod.ext hp.symm hq.symm⟩
    · rintro ⟨i, s, he⟩
      exact ⟨i, s, (congrArg Prod.fst he).symm, (congrArg Prod.snd he).symm⟩
  rw [he]
  apply isClosed_iUnion_of_finite
  intro i
  letI positivePeriod : Fact (0 < period H i) := ⟨period_pos H i⟩
  exact (isCompact_range ((cuffParam_continuous H i).prodMk
    ((cuffParam_continuous H i).comp (Fold.fold (period H i) (t i)).toHomeomorph.continuous))).isClosed

private theorem proj_relation_closed (H : RightAngledHexagon) (t : Fin 3 → ℝ) :
    IsClosed {xy : (Bool × Pants H) × (Bool × Pants H) | proj H t xy.1 = proj H t xy.2} := by
  have he : {xy : (Bool × Pants H) × (Bool × Pants H) | proj H t xy.1 = proj H t xy.2} =
      diagonal (Bool × Pants H) ∪
      ({xy : (Bool × Pants H) × (Bool × Pants H) | xy.1.1 = xy.2.1}ᶜ ∩
       (fun xy => (xy.1.2, xy.2.2)) ⁻¹' {pq : Pants H × Pants H | Cross H t pq.1 pq.2}) := by
    ext ⟨⟨b, p⟩, ⟨c, q⟩⟩
    change incl H t b p = incl H t c q ↔
      (b, p) = (c, q) ∨ (b ≠ c ∧ Cross H t p q)
    rw [incl_eq_iff]
    simp only [Prod.mk.injEq]
  rw [he]
  have hd : IsClosed {xy : (Bool × Pants H) × (Bool × Pants H) | xy.1.1 = xy.2.1}ᶜ :=
    (isClosed_discrete {bc : Bool × Bool | bc.1 ≠ bc.2}).preimage
      (continuous_fst.fst.prodMk continuous_snd.fst)
  have hc : Continuous (fun xy : (Bool × Pants H) × (Bool × Pants H) => (xy.1.2, xy.2.2)) :=
    continuous_fst.snd.prodMk continuous_snd.snd
  exact isClosed_diagonal.union (hd.inter ((cross_closed H t).preimage hc))

private theorem proj_closedMap (H : RightAngledHexagon) (t : Fin 3 → ℝ) :
    IsClosedMap (proj H t) := by
  intro K hK
  apply (proj_quotient H t).isCoinducing.isClosed_preimage.mp
  have he : proj H t ⁻¹' (proj H t '' K) =
      Prod.snd '' ((K ×ˢ (univ : Set (Bool × Pants H))) ∩
        {xy : (Bool × Pants H) × (Bool × Pants H) | proj H t xy.1 = proj H t xy.2}) := by
    ext y
    constructor
    · rintro ⟨x, hx, hxy⟩
      exact ⟨(x, y), ⟨⟨hx, mem_univ _⟩, hxy⟩, rfl⟩
    · rintro ⟨⟨x, z⟩, ⟨⟨hx, _⟩, hxy⟩, rfl⟩
      exact ⟨x, hx, hxy⟩
  rw [he]
  exact isClosedMap_snd_of_compactSpace _ ((hK.prod isClosed_univ).inter
    (proj_relation_closed H t))

private theorem closed_fibre (H : RightAngledHexagon) (t : Fin 3 → ℝ) (z : Double H t) :
    IsClosed (proj H t ⁻¹' {z}) := by
  obtain ⟨x, rfl⟩ := (proj_quotient H t).surjective z
  exact (proj_relation_closed H t).preimage (continuous_id.prodMk continuous_const)

instance doubleHausdorff (H : RightAngledHexagon) (t : Fin 3 → ℝ) :
    T2Space (Double H t) := by
  constructor
  intro z w hzw
  let p := proj H t
  have hd : Disjoint (p ⁻¹' {z}) (p ⁻¹' {w}) := by
    refine disjoint_left.mpr (fun x hx hw => hzw ?_)
    exact (mem_singleton_iff.mp hx).symm.trans (mem_singleton_iff.mp hw)
  obtain ⟨U, V, hU, hV, hzu, hwv, huv⟩ :=
    normal_separation (closed_fibre H t z) (closed_fibre H t w) hd
  refine ⟨(p '' Uᶜ)ᶜ, (p '' Vᶜ)ᶜ,
    (proj_closedMap H t _ hU.isClosed_compl).isOpen_compl,
    (proj_closedMap H t _ hV.isClosed_compl).isOpen_compl, ?_, ?_, ?_⟩
  · rintro ⟨x, hx, hxz⟩
    exact hx (hzu (mem_singleton_iff.mpr hxz))
  · rintro ⟨x, hx, hxw⟩
    exact hx (hwv (mem_singleton_iff.mpr hxw))
  · refine disjoint_left.mpr ?_
    intro y hyU hyV
    obtain ⟨x, rfl⟩ := (proj_quotient H t).surjective y
    exact disjoint_left.mp huv
      (not_not.mp (fun hx => hyU ⟨x, hx, rfl⟩))
      (not_not.mp (fun hx => hyV ⟨x, hx, rfl⟩))

theorem incl_continuous (H : RightAngledHexagon) (t : Fin 3 → ℝ) (b : Bool) :
    Continuous (incl H t b) :=
  (proj_quotient H t).continuous.comp (continuous_const.prodMk continuous_id)

theorem incl_closedEmbedding (H : RightAngledHexagon) (t : Fin 3 → ℝ) (b : Bool) :
    IsClosedEmbedding (incl H t b) := by
  apply (incl_continuous H t b).isClosedEmbedding
  intro p q hpq
  rcases (incl_eq_iff H t b b p q).mp hpq with he | he
  · exact he.2
  · exact (he.1 rfl).elim

theorem incl_cover (H : RightAngledHexagon) (t : Fin 3 → ℝ) :
    range (incl H t false) ∪ range (incl H t true) = univ := by
  refine eq_univ_of_forall ?_
  intro z
  obtain ⟨⟨b, p⟩, rfl⟩ := (proj_quotient H t).surjective z
  cases b
  · exact Or.inl ⟨p, rfl⟩
  · exact Or.inr ⟨p, rfl⟩

instance doubleConnected (H : RightAngledHexagon) (t : Fin 3 → ℝ) :
    ConnectedSpace (Double H t) := by
  apply connectedSpace_iff_univ.mpr
  rw [← incl_cover H t]
  have hi : (range (incl H t false) ∩ range (incl H t true)).Nonempty :=
    ⟨incl H t false (cuffParam H 0 0), ⟨_, rfl⟩, ⟨_, (glue_eq H t 0 0).symm⟩⟩
  exact IsConnected.union hi (isConnected_range (incl_continuous H t false))
    (isConnected_range (incl_continuous H t true))

end Bolza.ThetaFamily.DoubleTopology
