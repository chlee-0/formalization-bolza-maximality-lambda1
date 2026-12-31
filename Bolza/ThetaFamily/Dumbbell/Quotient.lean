/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.Dumbbell.Cuffs

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.ThetaFamily.Dumbbell.Quotient

open Set Topology
open HyperbolicPants.Gluing
open PaperSkeleton.Theta (Lengths Triple)
open ThetaFamily.Dumbbell.Cuffs

/-- The two representatives of a point on a glued cuff, in either order. -/
def Paired (l : Lengths) (t : Triple) (x y : Representatives l) : Prop :=
  ∃ (i : Fin 3) (e : Bool) (s : AddCircle (l.val i)),
    x = endPoint l t i e s ∧ y = endPoint l t i (!e) s

theorem paired_symm {l : Lengths} {t : Triple} {x y : Representatives l}
    (h : Paired l t x y) : Paired l t y x := by
  obtain ⟨i, e, s, hx, hy⟩ := h
  exact ⟨i, !e, s, hy, by simpa only [Bool.not_not] using hx⟩

private theorem paired_functional {l : Lengths} {t : Triple} {x y z : Representatives l}
    (h : Paired l t x y) (h' : Paired l t x z) : y = z := by
  obtain ⟨i, e, s, hx, hy⟩ := h
  obtain ⟨j, f, u, hx', hz⟩ := h'
  obtain ⟨hij, hef⟩ := endPoint_address (hx.symm.trans hx')
  subst j
  subst f
  have hsu := endPoint_injective l t i e (hx.symm.trans hx')
  subst u
  exact hy.trans hz.symm

def sewingSetoid (l : Lengths) (t : Triple) : Setoid (Representatives l) where
  r x y := x = y ∨ Paired l t x y
  iseqv :=
    { refl := fun _ => Or.inl rfl
      symm := by
        rintro x y (rfl | h)
        · exact Or.inl rfl
        · exact Or.inr (paired_symm h)
      trans := by
        rintro x y z (rfl | h) (rfl | h')
        · exact Or.inl rfl
        · exact Or.inr h'
        · exact Or.inr h
        · exact Or.inl (paired_functional (paired_symm h) h') }

/-- The two seam-double pants with their separator and two self-gluings. -/
def Dumbbell (l : Lengths) (t : Triple) : Type :=
  _root_.Quotient (sewingSetoid l t)

instance dumbbellTopologicalSpace (l : Lengths) (t : Triple) :
    TopologicalSpace (Dumbbell l t) :=
  inferInstanceAs (TopologicalSpace (_root_.Quotient (sewingSetoid l t)))

def proj (l : Lengths) (t : Triple) (x : Representatives l) : Dumbbell l t :=
  _root_.Quotient.mk (sewingSetoid l t) x

theorem proj_quotient (l : Lengths) (t : Triple) : IsQuotientMap (proj l t) :=
  isQuotientMap_quotient_mk'

def incl (l : Lengths) (t : Triple) (b : Bool) (p : Pants (hexagon l b)) : Dumbbell l t :=
  proj l t ⟨b, p⟩

theorem proj_eq_iff {l : Lengths} {t : Triple} (x y : Representatives l) :
    proj l t x = proj l t y ↔ x = y ∨ Paired l t x y :=
  ⟨fun h => @_root_.Quotient.exact _ (sewingSetoid l t) x y h,
    fun h => @_root_.Quotient.sound _ (sewingSetoid l t) x y h⟩

theorem incl_eq_iff {l : Lengths} {t : Triple} (b c : Bool)
    (p : Pants (hexagon l b)) (q : Pants (hexagon l c)) :
    incl l t b p = incl l t c q ↔
      (b = c ∧ HEq p q) ∨ Paired l t ⟨b, p⟩ ⟨c, q⟩ := by
  change proj l t ⟨b, p⟩ = proj l t ⟨c, q⟩ ↔
    (b = c ∧ HEq p q) ∨ Paired l t ⟨b, p⟩ ⟨c, q⟩
  rw [proj_eq_iff, Sigma.mk.inj_iff]

/-- At each of the three cuffs, the full-length circle is sewn with the fold. -/
theorem glue_eq (l : Lengths) (t : Triple) (i : Fin 3) (s : AddCircle (l.val i)) :
    proj l t (endPoint l t i false s) = proj l t (endPoint l t i true s) :=
  (proj_eq_iff _ _).mpr (Or.inr ⟨i, false, s, rfl, rfl⟩)

end Bolza.ThetaFamily.Dumbbell.Quotient
