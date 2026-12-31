/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYFiniteReplay.Basic
import Mathlib.Data.List.OfFn

set_option autoImplicit false

namespace Bolza.KYFiniteReplay.Order22OpeningCheck

open Basic (Cell Interval)
open PaperSkeleton.RationalBoxes (Box)

private def endpoints (I : Interval) : ℚ × ℚ := (I.lo, I.hi)

private theorem endpoints_injective : Function.Injective endpoints := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  rfl

private def cellKey (Q : Cell) : ℚ × ℚ × List ℕ × List (ℚ × ℚ) :=
  (Q.lengths.origin, Q.lengths.width, List.ofFn Q.lengths.index,
    List.ofFn fun i => endpoints (Q.twists i))

private theorem cellKey_injective : Function.Injective cellKey := by
  rintro ⟨⟨a, b, c⟩, d⟩ ⟨⟨e, f, g⟩, i⟩ h
  simp only [cellKey, Prod.mk.injEq, List.ofFn_inj] at h
  obtain ⟨rfl, rfl, rfl, h⟩ := h
  have hd : d = i := funext fun j => endpoints_injective (congrFun h j)
  subst i
  rfl

private def boxKey (B : Box) : List (ℚ × ℚ) × List (ℚ × ℚ) :=
  (List.ofFn fun i : Fin 3 => (B.lo (.inl i), B.hi (.inl i)),
    List.ofFn fun i : Fin 3 => (B.lo (.inr i), B.hi (.inr i)))

private theorem boxKey_injective : Function.Injective boxKey := by
  rintro ⟨lo, hi⟩ ⟨lo', hi'⟩ h
  simp only [boxKey, Prod.mk.injEq, List.ofFn_inj] at h
  obtain ⟨hL, hR⟩ := h
  have hl : lo = lo' := by
    funext i
    cases i with
    | inl j => exact (Prod.mk.inj (congrFun hL j)).1
    | inr j => exact (Prod.mk.inj (congrFun hR j)).1
  have hh : hi = hi' := by
    funext i
    cases i with
    | inl j => exact (Prod.mk.inj (congrFun hL j)).2
    | inr j => exact (Prod.mk.inj (congrFun hR j)).2
  subst lo'
  subst hi'
  rfl

private def equalList {α : Type} (same : α → α → Bool) : List α → List α → Bool
  | [], [] => true
  | a :: as, b :: bs => same a b && equalList same as bs
  | _, _ => false

private theorem equalList_sound {α : Type} {same : α → α → Bool}
    (sound : ∀ {a b}, same a b = true → a = b) {as bs : List α}
    (h : equalList same as bs = true) : as = bs := by
  induction as generalizing bs with
  | nil => cases bs <;> simp_all [equalList]
  | cons a as ih =>
    cases bs with
    | nil => simp [equalList] at h
    | cons b bs =>
      simp only [equalList, Bool.and_eq_true] at h
      rw [sound h.1, ih h.2]

private def cellEqual (a b : Cell) : Bool :=
  decide (a.lengths.origin = b.lengths.origin ∧ a.lengths.width = b.lengths.width ∧
    ∀ i, a.lengths.index i = b.lengths.index i ∧
      endpoints (a.twists i) = endpoints (b.twists i))

private theorem cellEqual_sound {a b : Cell} (h : cellEqual a b = true) : a = b := by
  obtain ⟨ho, hw, haxes⟩ := of_decide_eq_true h
  exact cellKey_injective (by
    simp only [cellKey, Prod.mk.injEq, List.ofFn_inj]
    exact ⟨ho, hw, funext fun i => (haxes i).1, funext fun i => (haxes i).2⟩)

private def boxEqual (a b : Box) : Bool :=
  decide (∀ i : Fin 3, (a.lo (.inl i), a.hi (.inl i)) = (b.lo (.inl i), b.hi (.inl i)) ∧
    (a.lo (.inr i), a.hi (.inr i)) = (b.lo (.inr i), b.hi (.inr i)))

private theorem boxEqual_sound {a b : Box} (h : boxEqual a b = true) : a = b := by
  have haxes : ∀ i : Fin 3, (a.lo (.inl i), a.hi (.inl i)) = (b.lo (.inl i), b.hi (.inl i)) ∧
      (a.lo (.inr i), a.hi (.inr i)) = (b.lo (.inr i), b.hi (.inr i)) :=
    of_decide_eq_true h
  exact boxKey_injective (by
    simp only [boxKey, Prod.mk.injEq, List.ofFn_inj]
    exact ⟨funext fun i => (haxes i).1, funext fun i => (haxes i).2⟩)

def compareResult (actual : Option (List Cell × List Box))
    (after : List Cell) (leaves : List Box) : Bool :=
  match actual with
  | none => false
  | some (cells, boxes) => equalList cellEqual cells after && equalList boxEqual boxes leaves

theorem compareResult_sound {actual : Option (List Cell × List Box)}
    {after : List Cell} {leaves : List Box}
    (h : compareResult actual after leaves = true) : actual = some (after, leaves) := by
  cases actual with
  | none => simp [compareResult] at h
  | some r =>
    obtain ⟨cells, boxes⟩ := r
    simp only [compareResult, Bool.and_eq_true] at h
    rw [equalList_sound cellEqual_sound h.1, equalList_sound boxEqual_sound h.2]

end Bolza.KYFiniteReplay.Order22OpeningCheck

#print axioms Bolza.KYFiniteReplay.Order22OpeningCheck.compareResult_sound
