/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperbolicPants.Topology
import Mathlib.Topology.Constructions.SumProd

@[expose] public section
noncomputable section

namespace Bolza.HyperbolicPants.PantsDescent
open Set Function _root_.Topology
open HyperbolicPolygons.Hexagon HyperbolicPants.Gluing

private theorem cover_cases (H : RightAngledHexagon) (x : Pants H) :
    x ∈ range (left H) ∨ x ∈ range (right H) := by
  change x ∈ range (left H) ∪ range (right H)
  rw [range_left_union_right]
  exact mem_univ x

/-- Descend the two piece maps through the metric separation quotient. -/
def descend (H : RightAngledHexagon) {T : Type*}
    (f g : Piece H → T) (h : ∀ p ∈ seamSet H, f p = g p) : Pants H → T :=
  Quotient.lift (Sum.elim f g) (fun a b hab => by
    have he : (Quotient.mk'' a : Pants H) = Quotient.mk'' b := Quotient.sound hab
    cases a with
    | inl p =>
      cases b with
      | inl q =>
        have hpq : p = q := (left_isometry H).injective he
        exact congrArg f hpq
      | inr q =>
        obtain ⟨hpq, hp⟩ := (left_eq_right_iff H p q).mp he
        subst q
        exact h p hp
    | inr p =>
      cases b with
      | inl q =>
        obtain ⟨hpq, hq⟩ := (left_eq_right_iff H q p).mp he.symm
        subst p
        exact (h q hq).symm
      | inr q =>
        have hpq : p = q := (right_isometry H).injective he
        exact congrArg g hpq)

@[simp] theorem descend_left (H : RightAngledHexagon) {T : Type*}
    (f g : Piece H → T) (h : ∀ p ∈ seamSet H, f p = g p) (p : Piece H) :
    descend H f g h (left H p) = f p := rfl

@[simp] theorem descend_right (H : RightAngledHexagon) {T : Type*}
    (f g : Piece H → T) (h : ∀ p ∈ seamSet H, f p = g p) (p : Piece H) :
    descend H f g h (right H p) = g p := rfl

/-- The canonical sum map is a topological quotient for the ordinary sum topology. -/
private theorem isQuotientMap_cover (H : RightAngledHexagon) :
    IsQuotientMap (Sum.elim (left H) (right H)) := by
  apply IsQuotientMap.of_surjective_continuous
  · intro x
    rcases cover_cases H x with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · exact ⟨Sum.inl p, rfl⟩
    · exact ⟨Sum.inr p, rfl⟩
  · exact (left_isometry H).continuous.sumElim (right_isometry H).continuous

private theorem continuous_descend (H : RightAngledHexagon) {T : Type*} [TopologicalSpace T]
    (f g : Piece H → T) (h : ∀ p ∈ seamSet H, f p = g p)
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (descend H f g h) := by
  apply (isQuotientMap_cover H).continuous_iff.mpr
  have he : descend H f g h ∘ Sum.elim (left H) (right H) = Sum.elim f g := by
    funext x
    cases x <;> rfl
  rw [he]
  exact hf.sumElim hg

private theorem bijective_descend (H : RightAngledHexagon) {T : Type*}
    (f g : Piece H → T) (hf : Injective f) (hg : Injective g)
    (hc : ∀ p q, f p = g q ↔ p = q ∧ p ∈ seamSet H)
    (hs : range f ∪ range g = univ) :
    Bijective (descend H f g (fun p hp => (hc p p).mpr ⟨rfl, hp⟩)) := by
  constructor
  · intro x y hxy
    rcases cover_cases H x with ⟨p, rfl⟩ | ⟨p, rfl⟩ <;>
      rcases cover_cases H y with ⟨q, rfl⟩ | ⟨q, rfl⟩ <;>
      simp only [descend_left, descend_right] at hxy
    · exact congrArg (left H) (hf hxy)
    · exact (left_eq_right_iff H p q).mpr ((hc p q).mp hxy)
    · exact ((left_eq_right_iff H q p).mpr ((hc q p).mp hxy.symm)).symm
    · exact congrArg (right H) (hg hxy)
  · intro y
    have hy : y ∈ range f ∪ range g := hs.symm ▸ mem_univ y
    rcases hy with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · exact ⟨left H p, rfl⟩
    · exact ⟨right H p, rfl⟩

/-- Two embedded copies with the prescribed seam overlap give the same
topological gluing as the metric double. -/
@[no_expose] def homeomorph_of_pieces (H : RightAngledHexagon) {T : Type*}
    [TopologicalSpace T] [T2Space T]
    (f g : Piece H → T) (hf : Continuous f) (hg : Continuous g)
    (hfi : Injective f) (hgi : Injective g)
    (hc : ∀ p q, f p = g q ↔ p = q ∧ p ∈ seamSet H)
    (hs : range f ∪ range g = univ) : Pants H ≃ₜ T :=
  let h := fun p hp => (hc p p).mpr ⟨rfl, hp⟩
  let hcont := continuous_descend H f g h hf hg
  (Equiv.ofBijective _ (bijective_descend H f g hfi hgi hc hs)).toHomeomorphOfContinuousClosed
    hcont hcont.isClosedMap

end Bolza.HyperbolicPants.PantsDescent
