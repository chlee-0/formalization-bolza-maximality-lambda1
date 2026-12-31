/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.DoubleCuffs
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Order
import Mathlib.Logic.Relation

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.ThetaFamily.Double
open Set Topology
open HyperbolicPolygons.Hexagon HyperbolicPants.Gluing
open ThetaFamily.CuffCircle ThetaFamily.DoubleCuffs

/-- The true-side image in the gluing has arclength coordinate t i - s,
as in CuffCircle.cuffFold_apply. -/
def paired (H : RightAngledHexagon) (t : Fin 3 → ℝ) (i : Fin 3)
    (s : AddCircle (period H i)) : Pants H :=
  cuffParam H i (Fold.fold (period H i) (t i) s)

theorem paired_eq_cuffFold (H : RightAngledHexagon) (t : Fin 3 → ℝ) (i : Fin 3)
    (s : AddCircle (period H i)) :
    paired H t i s = (cuffFold H i (t i) (cuffHomeomorph H i s)).val := by
  change _ = cuffParam H i (Fold.fold (period H i) (t i)
    ((cuffHomeomorph H i).symm (cuffHomeomorph H i s)))
  rw [Homeomorph.symm_apply_apply]
  rfl

theorem fold_sq (ℓ a : ℝ) (s : AddCircle ℓ) :
    Fold.fold ℓ a (Fold.fold ℓ a s) = s := by
  change (a : AddCircle ℓ) - ((a : AddCircle ℓ) - s) = s
  exact sub_sub_self _ _

/-- The cross-copy fibre uses the arclength parameter of the first point.
The same formula applies in both directions since the fold is involutive. -/
def Cross (H : RightAngledHexagon) (t : Fin 3 → ℝ) (p q : Pants H) : Prop :=
  ∃ (i : Fin 3) (s : AddCircle (period H i)), p = cuffParam H i s ∧ q = paired H t i s

private theorem cross_symm {H : RightAngledHexagon} {t : Fin 3 → ℝ} {p q : Pants H}
    (h : Cross H t p q) : Cross H t q p := by
  obtain ⟨i, s, hp, hq⟩ := h
  exact ⟨i, Fold.fold (period H i) (t i) s, hq, by rw [paired, fold_sq]; exact hp⟩

private theorem cross_functional {H : RightAngledHexagon} {t : Fin 3 → ℝ} {p q r : Pants H}
    (h : Cross H t p q) (h' : Cross H t p r) : q = r := by
  obtain ⟨i, s, hp, hq⟩ := h
  obtain ⟨j, u, hp', hr⟩ := h'
  have hij : i = j := by
    by_contra hij
    exact (disjoint_left.mp (cuffParam_disjoint H hij)) ⟨s, hp.symm⟩ ⟨u, hp'.symm⟩
  subst j
  have hsu := cuffParam_injective H i (hp.symm.trans hp')
  subst u
  exact hq.trans hr.symm

private theorem bool_eq_of_ne_ne {a b c : Bool} (h : a ≠ b) (h' : b ≠ c) : a = c := by
  cases a <;> cases b <;> cases c <;> simp_all

private def fibre (H : RightAngledHexagon) (t : Fin 3 → ℝ) (x y : Bool × Pants H) : Prop :=
  x = y ∨ (x.1 ≠ y.1 ∧ Cross H t x.2 y.2)

private theorem fibre_equivalence (H : RightAngledHexagon) (t : Fin 3 → ℝ) :
    Equivalence (fibre H t) where
  refl x := Or.inl rfl
  symm := by
    rintro x y (rfl | ⟨hb, h⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨Ne.symm hb, cross_symm h⟩
  trans := by
    rintro x y z (rfl | ⟨hb, h⟩) (rfl | ⟨hb', h'⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨hb', h'⟩
    · exact Or.inr ⟨hb, h⟩
    · exact Or.inl (Prod.ext (bool_eq_of_ne_ne hb hb') (cross_functional (cross_symm h) h'))

/-- The directed generators sew the first copy to the second copy. -/
inductive Glue (H : RightAngledHexagon) (t : Fin 3 → ℝ) :
    (Bool × Pants H) → (Bool × Pants H) → Prop
  | cuff (i : Fin 3) (s : AddCircle (period H i)) :
      Glue H t (false, cuffParam H i s) (true, paired H t i s)

def doubleSetoid (H : RightAngledHexagon) (t : Fin 3 → ℝ) : Setoid (Bool × Pants H) :=
  Relation.EqvGen.setoid (Glue H t)

/-- Two copies of the actual seam-double pants, with the quotient topology. -/
def Double (H : RightAngledHexagon) (t : Fin 3 → ℝ) : Type :=
  Quotient (doubleSetoid H t)

instance doubleTopologicalSpace (H : RightAngledHexagon) (t : Fin 3 → ℝ) :
    TopologicalSpace (Double H t) :=
  inferInstanceAs (TopologicalSpace (Quotient (doubleSetoid H t)))

def proj (H : RightAngledHexagon) (t : Fin 3 → ℝ) (x : Bool × Pants H) : Double H t :=
  Quotient.mk (doubleSetoid H t) x

theorem proj_quotient (H : RightAngledHexagon) (t : Fin 3 → ℝ) :
    IsQuotientMap (proj H t) :=
  isQuotientMap_quotient_mk'

def incl (H : RightAngledHexagon) (t : Fin 3 → ℝ) (b : Bool) (p : Pants H) : Double H t :=
  proj H t (b, p)

theorem glue_eq (H : RightAngledHexagon) (t : Fin 3 → ℝ) (i : Fin 3)
    (s : AddCircle (period H i)) :
    incl H t false (cuffParam H i s) = incl H t true (paired H t i s) :=
  Quotient.sound (Relation.EqvGen.rel _ _ (@Glue.cuff H t i s))

private theorem projected_fibre (H : RightAngledHexagon) (t : Fin 3 → ℝ)
    {x y : Bool × Pants H} (h : Relation.EqvGen (Glue H t) x y) : fibre H t x y := by
  induction h with
  | rel _ _ h =>
    cases h with
    | cuff i s => exact Or.inr ⟨Bool.false_ne_true, i, s, rfl, rfl⟩
  | refl a => exact (fibre_equivalence H t).refl a
  | symm _ _ _ h => exact (fibre_equivalence H t).symm h
  | trans _ _ _ _ _ h₁ h₂ => exact (fibre_equivalence H t).trans h₁ h₂

/-- Same-copy representatives agree only by equality. Different copies agree
exactly at the two points of a prescribed cuff pairing. -/
theorem incl_eq_iff (H : RightAngledHexagon) (t : Fin 3 → ℝ)
    (b b' : Bool) (p q : Pants H) :
    incl H t b p = incl H t b' q ↔ (b = b' ∧ p = q) ∨ (b ≠ b' ∧ Cross H t p q) := by
  constructor
  · intro h
    rcases projected_fibre H t (@Quotient.exact _ (doubleSetoid H t) (b, p) (b', q) h) with he | he
    · exact Or.inl ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩
    · exact Or.inr he
  · rintro (⟨rfl, rfl⟩ | ⟨hb, h⟩)
    · rfl
    · cases b <;> cases b'
      · exact (hb rfl).elim
      · obtain ⟨i, s, rfl, rfl⟩ := h
        exact glue_eq H t i s
      · obtain ⟨i, s, rfl, rfl⟩ := cross_symm h
        exact (glue_eq H t i s).symm
      · exact (hb rfl).elim

theorem lift_respects {H : RightAngledHexagon} {t : Fin 3 → ℝ} {X : Type*}
    (f : Bool × Pants H → X)
    (hf : ∀ i s, f (false, cuffParam H i s) = f (true, paired H t i s))
    (x y : Bool × Pants H) (h : Relation.EqvGen (Glue H t) x y) : f x = f y := by
  induction h with
  | rel _ _ h => cases h with | cuff i s => exact hf i s
  | refl _ => rfl
  | symm _ _ _ h => exact h.symm
  | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂

/-- Descend a representative map that agrees on the cuff generators. -/
def lift {H : RightAngledHexagon} {t : Fin 3 → ℝ} {X : Type*} (f : Bool × Pants H → X)
    (hf : ∀ i s, f (false, cuffParam H i s) = f (true, paired H t i s)) : Double H t → X :=
  (Quotient.lift f (lift_respects f hf) : Quotient (doubleSetoid H t) → X)

theorem lift_proj {H : RightAngledHexagon} {t : Fin 3 → ℝ} {X : Type*}
    (f : Bool × Pants H → X)
    (hf : ∀ i s, f (false, cuffParam H i s) = f (true, paired H t i s))
    (x : Bool × Pants H) : lift f hf (proj H t x) = f x :=
  rfl

theorem lift_continuous {H : RightAngledHexagon} {t : Fin 3 → ℝ} {X : Type*}
    [TopologicalSpace X] {f : Bool × Pants H → X} (hc : Continuous f)
    (hf : ∀ i s, f (false, cuffParam H i s) = f (true, paired H t i s)) :
    Continuous (lift f hf : Double H t → X) :=
  (proj_quotient H t).continuous_iff.mpr hc

end Bolza.ThetaFamily.Double
