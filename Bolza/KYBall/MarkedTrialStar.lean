/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.ThinPartFermi
import Mathlib.Topology.Connected.Basic
import TauCeti.Analysis.Normed.Module.Connected
import Mathlib.Topology.LocallyFinite

/-! The closed pieces incident to a vertex can be joined through their
intersections in a connected punctured neighborhood. -/

set_option autoImplicit false

namespace Bolza.KYBall.MarkedTrialStar

open Filter Set Topology

/-- A finite closed cover of a preconnected set has a connected overlap graph
when each piece meets the set. Applied to a punctured neighborhood, the
connecting intersections use points away from the vertex. -/
theorem reachable_of_closed_cover {ι X : Type*} [Finite ι] [TopologicalSpace X]
    {W : Set X} (hW : IsPreconnected W) (piece : ι → Set X)
    (hclosed : ∀ i, IsClosed (piece i)) (hcover : W ⊆ ⋃ i, piece i)
    (hmeet : ∀ i, (W ∩ piece i).Nonempty) (i j : ι) :
    Relation.ReflTransGen (fun a b => ∃ x ∈ W, x ∈ piece a ∧ x ∈ piece b) i j := by
  classical
  let r : ι → ι → Prop := fun a b => ∃ x ∈ W, x ∈ piece a ∧ x ∈ piece b
  let T : Set ι := {a | Relation.ReflTransGen r i a}
  change j ∈ T
  by_contra hj
  let A := ⋃ a ∈ T, piece a
  let B := ⋃ b ∈ Tᶜ, piece b
  have hA : IsClosed A := (Set.toFinite T).isClosed_biUnion fun a _ => hclosed a
  have hB : IsClosed B := (Set.toFinite Tᶜ).isClosed_biUnion fun b _ => hclosed b
  have hsub : W ⊆ A ∪ B := by
    intro x hx
    obtain ⟨k, hk⟩ := mem_iUnion.mp (hcover hx)
    by_cases ht : k ∈ T
    · exact Or.inl (mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨ht, hk⟩⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨ht, hk⟩⟩)
  have ha : (W ∩ A).Nonempty := by
    obtain ⟨x, hx, hi⟩ := hmeet i
    exact ⟨x, hx, mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨Relation.ReflTransGen.refl, hi⟩⟩⟩
  have hb : (W ∩ B).Nonempty := by
    obtain ⟨x, hx, hj'⟩ := hmeet j
    exact ⟨x, hx, mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hj, hj'⟩⟩⟩
  obtain ⟨x, hx, hxA, hxB⟩ := isPreconnected_closed_iff.mp hW A B hA hB hsub ha hb
  obtain ⟨a, ha⟩ := mem_iUnion.mp hxA
  obtain ⟨haT, hxa⟩ := mem_iUnion.mp ha
  obtain ⟨b, hb⟩ := mem_iUnion.mp hxB
  obtain ⟨hbT, hxb⟩ := mem_iUnion.mp hb
  exact hbT ((show Relation.ReflTransGen r i a from haT).tail ⟨x, hx, hxa, hxb⟩)

/-- A locally finite closed planar cover has a neighborhood at each point
where only incident pieces occur. If the center is a limit point of every
incident piece, those pieces are joined through overlaps off the center. -/
theorem incident_reachable_near {ι : Type*} {U : Set ThinPartFermi.Plane}
    (hU : IsOpen U) (piece : ι → Set ThinPartFermi.Plane) (hclosed : ∀ i, IsClosed (piece i))
    (hcover : U ⊆ ⋃ i, piece i)
    {p : ThinPartFermi.Plane} (hp : p ∈ U)
    (hlf : ∃ S ∈ 𝓝 p, {i | (piece i ∩ S).Nonempty}.Finite)
    (hlim : ∀ i, p ∈ piece i → p ∈ closure (piece i \ {p})) :
    ∃ r > 0, Metric.ball p r ⊆ U ∧
      ∀ i j : {i // p ∈ piece i},
        Relation.ReflTransGen
          (fun a b : {i // p ∈ piece i} =>
            ∃ q ∈ Metric.ball p r \ {p}, q ∈ piece a.val ∧ q ∈ piece b.val) i j := by
  classical
  obtain ⟨S, hS, hfin⟩ := hlf
  have hpS := mem_of_mem_nhds hS
  let J := {i | p ∈ piece i}
  let K := {i | (piece i ∩ S).Nonempty}
  have hJK : J ⊆ K := fun i hi => ⟨p, hi, hpS⟩
  letI : Finite J := (hfin.subset hJK).to_subtype
  let outside := ⋃ i ∈ K \ J, piece i
  have houtside : IsClosed outside :=
    (hfin.subset sdiff_subset).isClosed_biUnion fun i _ => hclosed i
  have hpo : p ∈ outsideᶜ := by
    intro he
    obtain ⟨i, hi⟩ := mem_iUnion.mp he
    obtain ⟨hiKJ, hip⟩ := mem_iUnion.mp hi
    exact hiKJ.2 hip
  obtain ⟨r, hr, hsub⟩ :=
    Metric.mem_nhds_iff.mp (Filter.inter_mem (hU.mem_nhds hp) (Filter.inter_mem hS (houtside.isOpen_compl.mem_nhds hpo)))
  refine ⟨r, hr, fun _ hx => (hsub hx).1, ?_⟩
  have hdim : 1 < Module.rank ℝ ThinPartFermi.Plane := by
    rw [← Module.finrank_eq_rank]
    norm_num [ThinPartFermi.Plane, Module.finrank_prod]
  have hW := (TauCeti.isPathConnected_ball_sdiff_singleton hdim p hr).isConnected.isPreconnected
  intro i j
  refine reachable_of_closed_cover hW (fun a : J => piece a.val)
    (fun a => hclosed a.val) ?_ ?_ i j
  · intro q hq
    have hq' := hsub hq.1
    obtain ⟨a, ha⟩ := mem_iUnion.mp (hcover hq'.1)
    have haJ : a ∈ J := by
      by_contra hn
      exact hq'.2.2 (mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨⟨⟨q, ha, hq'.2.1⟩, hn⟩, ha⟩⟩)
    exact mem_iUnion.mpr ⟨⟨a, haJ⟩, ha⟩
  · intro a
    obtain ⟨q, hq, hqa⟩ := mem_closure_iff_nhds.mp (hlim a.val a.property)
      (Metric.ball p r) (Metric.ball_mem_nhds _ hr)
    exact ⟨q, ⟨hq, hqa.2⟩, hqa.1⟩

/-- The ambient locally finite case follows from finiteness near the center. -/
theorem incident_reachable {ι : Type*} {U : Set ThinPartFermi.Plane}
    (hU : IsOpen U) (piece : ι → Set ThinPartFermi.Plane) (hclosed : ∀ i, IsClosed (piece i))
    (hlf : LocallyFinite piece) (hcover : U ⊆ ⋃ i, piece i)
    {p : ThinPartFermi.Plane} (hp : p ∈ U)
    (hlim : ∀ i, p ∈ piece i → p ∈ closure (piece i \ {p})) :
    ∃ r > 0, Metric.ball p r ⊆ U ∧
      ∀ i j : {i // p ∈ piece i},
        Relation.ReflTransGen
          (fun a b : {i // p ∈ piece i} =>
            ∃ q ∈ Metric.ball p r \ {p}, q ∈ piece a.val ∧ q ∈ piece b.val) i j :=
  incident_reachable_near hU piece hclosed hcover hp (hlf p) hlim

/-- Agreement checked on overlaps with a second point suffices for
agreement between every pair of branches at the center. -/
theorem eq_of_incident_overlaps {ι A : Type*} {U : Set ThinPartFermi.Plane}
    (hU : IsOpen U) (piece : ι → Set ThinPartFermi.Plane) (hclosed : ∀ i, IsClosed (piece i))
    (hcover : U ⊆ ⋃ i, piece i)
    {p : ThinPartFermi.Plane} (hp : p ∈ U)
    (hlf : ∃ S ∈ 𝓝 p, {i | (piece i ∩ S).Nonempty}.Finite)
    (hlim : ∀ i, p ∈ piece i → p ∈ closure (piece i \ {p}))
    (data : ι → A)
    (hmatch : ∀ i j, p ∈ piece i → p ∈ piece j →
      ∀ q ∈ U, q ≠ p → q ∈ piece i → q ∈ piece j → data i = data j)
    {i j : ι} (hi : p ∈ piece i) (hj : p ∈ piece j) : data i = data j := by
  obtain ⟨r, _, hball, hreach⟩ := incident_reachable_near hU piece hclosed hcover hp hlf hlim
  let a : {k // p ∈ piece k} := ⟨i, hi⟩
  have hchain (b : {k // p ∈ piece k})
      (h : Relation.ReflTransGen
        (fun c e : {k // p ∈ piece k} =>
          ∃ q ∈ Metric.ball p r \ {p}, q ∈ piece c.val ∧ q ∈ piece e.val) a b) :
      data a.val = data b.val := by
    induction h with
    | refl => rfl
    | @tail k l _ hstep ih =>
      obtain ⟨q, hq, hqi, hqj⟩ := hstep
      exact ih.trans (hmatch k.val l.val k.property l.property q (hball hq.1) hq.2 hqi hqj)
  exact hchain ⟨j, hj⟩ (hreach a ⟨j, hj⟩)

end Bolza.KYBall.MarkedTrialStar

#print axioms Bolza.KYBall.MarkedTrialStar.reachable_of_closed_cover

#print axioms Bolza.KYBall.MarkedTrialStar.incident_reachable

#print axioms Bolza.KYBall.MarkedTrialStar.incident_reachable_near
#print axioms Bolza.KYBall.MarkedTrialStar.eq_of_incident_overlaps
