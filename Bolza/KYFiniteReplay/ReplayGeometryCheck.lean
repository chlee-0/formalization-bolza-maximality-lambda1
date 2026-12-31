/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYFiniteReplay.SeparatingReplay
import Bolza.KYFiniteReplay.TwoPathReplay
import Bolza.KYFiniteReplay.ThreePathReplay

set_option autoImplicit false

namespace Bolza.KYFiniteReplay.ReplayGeometryCheck

open Basic (Cell Interval Problem)
open Analytic (Tables)
open Replay (Action GeometryTest TrimChecked TrimsChecked)
open TwistGeometry (Trim)
open PaperSkeleton.KYGlobal.ShortestMatching (Admissible)
open scoped BigOperators

def value (o : Option Interval) : Interval := o.getD ⟨0, 0⟩

theorem lookup {o : Option Interval} (h : o.isSome = true) :
    o = some (value o) := by
  cases o <;> simp_all [value]

private instance (x y m : ℚ) (c z t : Interval) :
    Decidable (SeparatingIntervals.Test x y m c z t) := by
  unfold SeparatingIntervals.Test
  infer_instance

def separating (data : Tables) (Q : Cell) (i : Fin 3) (e : ℚ) : Bool :=
  let X := data.scalars.cosh (Q.lengths.hi (i + 1) / 2)
  let Y := data.scalars.cosh (Q.lengths.hi (i + 2) / 2)
  let M := data.scalars.cosh (Q.lengths.hi i / 2)
  let C := data.scalars.cosh (Q.lengths.lo i / 2)
  let Z := data.scalars.cosh (Q.lengths.lo i / 2 * e)
  let T := data.scalars.cosh (7537 / 1000 / 4)
  decide (0 < Q.lengths.lo i ∧ X.isSome = true ∧ Y.isSome = true ∧ M.isSome = true ∧
    C.isSome = true ∧ Z.isSome = true ∧ T.isSome = true ∧
    SeparatingIntervals.Test (value X).hi (value Y).hi (value M).hi
      (value C) (value Z) (value T))

theorem separating_sound {data : Tables} {Q : Cell} {i : Fin 3} {e : ℚ}
    (h : separating data Q i e = true) : SeparatingReplay.CheckedAt data Q i e := by
  unfold separating at h
  obtain ⟨hlo, hX, hY, hM, hC, hZ, hT, hTest⟩ := of_decide_eq_true h
  exact ⟨hlo, _, _, _, _, _, _, lookup hX, lookup hY, lookup hM, lookup hC, lookup hZ,
    lookup hT, hTest⟩

private def twoEndpoints (data : Tables) (a e : ℚ) : Option (TwoPathReplay.Endpoints data a e) :=
  let C := data.scalars.cosh a
  let S := data.scalars.sinh a
  let Q := data.scalars.cosh (a / 2)
  let R := data.scalars.sinh (a / 2)
  let X := data.scalars.cosh (a * (1 / 2 - e))
  let Y := data.scalars.sinh (a * (1 / 2 - e))
  if h : C.isSome = true ∧ S.isSome = true ∧ Q.isSome = true ∧ R.isSome = true ∧
      X.isSome = true ∧ Y.isSome = true ∧ 0 ≤ (value C).lo ∧ 0 < (value S).lo ∧
      0 ≤ (value Q).lo ∧ 0 ≤ (value R).lo then
    some (by
      obtain ⟨hC, hS, hQ, hR, hX, hY, c, s, q, r⟩ := h
      exact ⟨_, _, _, _, _, _, lookup hC, lookup hS, lookup hQ, lookup hR,
        lookup hX, lookup hY, c, s, q, r⟩)
  else none

open TwoPathIntervals (scoreUpper seamBounds product)

private def twoAt (data : Tables) (Q : Cell) (i : Fin 3) (e f : ℚ) : Bool :=
  let a := Q.lengths.lo i / 2
  let b := Q.lengths.lo (i + 1) / 2
  let m := data.scalars.cosh (Q.lengths.hi (i + 2) / 2)
  let h := data.scalars.cosh ((a + b) / 2)
  match twoEndpoints data a e, twoEndpoints data b f with
  | some I, some J =>
    decide (0 < a ∧ 0 < b ∧ m.isSome = true ∧ h.isSome = true ∧ 0 ≤ (value m).lo ∧
      scoreUpper (seamBounds I.lengthCosh J.lengthCosh I.lengthSinh J.lengthSinh (value m))
        (product I.quarterCosh J.quarterCosh) (product I.quarterSinh J.quarterSinh)
        I.twistCosh.hi J.twistCosh.hi I.twistSinh.hi J.twistSinh.hi < (value h).lo)
  | _, _ => false

private theorem twoAt_sound {data : Tables} {Q : Cell} {i : Fin 3} {e f : ℚ}
    (h : twoAt data Q i e f = true) : TwoPathReplay.CheckedAt data Q i e f := by
  cases hI : twoEndpoints data (Q.lengths.lo i / 2) e with
  | none => simp [twoAt, hI] at h
  | some I =>
    cases hJ : twoEndpoints data (Q.lengths.lo (i + 1) / 2) f with
    | none => simp [twoAt, hI, hJ] at h
    | some J =>
      simp only [twoAt, hI, hJ, decide_eq_true_eq] at h
      obtain ⟨ha, hb, hm, hh, hM, hScore⟩ := h
      exact ⟨ha, hb, I, J, _, _, lookup hm, lookup hh, hM, hScore⟩

def twoPath (data : Tables) (Q : Cell) (i j : Fin 3) (e f : ℚ) : Bool :=
  (decide (j = i + 1) && twoAt data Q i e f) ||
    (decide (i = j + 1) && twoAt data Q j f e)

theorem twoPath_sound {data : Tables} {Q : Cell} {i j : Fin 3} {e f : ℚ}
    (h : twoPath data Q i j e f = true) : TwoPathReplay.CheckedPair data Q i j e f := by
  simp only [twoPath, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨he, h⟩ | ⟨he, h⟩
  · exact Or.inl ⟨he, twoAt_sound h⟩
  · exact Or.inr ⟨he, twoAt_sound h⟩

open ThreePathIntervals (halfLength upperTwist)

private def threeEndpoints (data : Tables) (Q : Cell) :
    Option (ThreePathIntervals.Endpoints data.scalars Q) :=
  let C (i : Fin 3) := data.scalars.cosh (halfLength Q i)
  let S (i : Fin 3) := data.scalars.sinh (halfLength Q i)
  let U (i : Fin 3) := data.scalars.cosh (Q.lengths.hi i / 2)
  let X (i : Fin 3) := data.scalars.cosh (halfLength Q i * upperTwist Q i)
  let Y (i : Fin 3) := data.scalars.sinh (halfLength Q i * upperTwist Q i)
  let M := data.scalars.cosh ((∑ i, halfLength Q i) / 3)
  if h : (∀ i, (C i).isSome = true ∧ (S i).isSome = true ∧ (U i).isSome = true ∧
      (X i).isSome = true ∧ (Y i).isSome = true ∧
      0 ≤ (value (C i)).lo ∧ 0 < (value (S i)).lo ∧ 0 ≤ (value (U i)).lo) ∧
      M.isSome = true then
    some ⟨fun i => value (C i), fun i => value (S i), fun i => value (U i),
      fun i => value (X i), fun i => value (Y i), value M,
      fun i => lookup (h.1 i).1, fun i => lookup (h.1 i).2.1,
      fun i => lookup (h.1 i).2.2.1, fun i => lookup (h.1 i).2.2.2.1,
      fun i => lookup (h.1 i).2.2.2.2.1, lookup h.2,
      fun i => (h.1 i).2.2.2.2.2.1, fun i => (h.1 i).2.2.2.2.2.2.1,
      fun i => (h.1 i).2.2.2.2.2.2.2⟩
  else none

def exclude (data : Tables) (Q : Cell) : GeometryTest → Bool
  | .separating i => separating data Q i (upperTwist Q i)
  | .twoPath i j => twoPath data Q i j (TwoPathReplay.absLower (Q.twists i))
      (TwoPathReplay.absLower (Q.twists j))
  | .threePath => match threeEndpoints data Q with
    | none => false
    | some D => decide ((∀ i, 0 < halfLength Q i) ∧
        (∑ i, D.crossingUpper i) < 3 * D.meanCosh.lo)

theorem exclude_sound {problem : Problem} {data : Tables} {Q : Cell} {g : GeometryTest}
    (physical : ∀ p, problem.admissible p → Admissible p)
    (h : exclude data Q g = true) : (Action.excludeGeometry g).checked problem data Q := by
  cases g with
  | separating i => exact SeparatingReplay.checked_exclusion physical (separating_sound h)
  | twoPath i j => exact TwoPathReplay.checked_exclusion physical (twoPath_sound h)
  | threePath =>
    cases he : threeEndpoints data Q with
    | none => simp [exclude, he] at h
    | some D =>
      simp only [exclude, he, decide_eq_true_eq] at h
      exact ThreePathReplay.checked_exclusion physical D h.1 h.2

private def partners (data : Tables) (Q : Cell) (i : Fin 3) (e : ℚ) : Bool :=
  (List.finRange 3).any fun j =>
    twoPath data Q i j e (TwoPathReplay.absLower (Q.twists j))

private theorem partners_sound {data : Tables} {Q : Cell} {i : Fin 3} {e : ℚ}
    (h : partners data Q i e = true) :
    ∃ j, TwoPathReplay.CheckedPair data Q i j e (TwoPathReplay.absLower (Q.twists j)) := by
  obtain ⟨j, _, hj⟩ := List.any_eq_true.mp h
  exact ⟨j, twoPath_sound hj⟩

def trim (data : Tables) (Q : Cell) : Trim → Bool
  | .lower i q => decide ((Q.twists i).lo ≤ q ∧ q ≤ (Q.twists i).hi) &&
      ((decide (0 ≤ (Q.twists i).lo) && separating data Q i q) ||
        partners data Q i (-q))
  | .upper i q => decide ((Q.twists i).lo ≤ q ∧ q ≤ (Q.twists i).hi) &&
      ((decide ((Q.twists i).hi ≤ 0) && separating data Q i (-q)) ||
        partners data Q i q)

theorem trim_sound {problem : Problem} {data : Tables} {Q : Cell} {t : Trim}
    (physical : ∀ p, problem.admissible p → Admissible p)
    (h : trim data Q t = true) : TrimChecked problem data Q t := by
  cases t with
  | lower i q =>
    simp only [trim, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨hl, hh⟩, ⟨hs, hs'⟩ | hp⟩
    · exact SeparatingReplay.checked_lower physical hs hl hh (separating_sound hs')
    · obtain ⟨j, hj⟩ := partners_sound hp
      exact TwoPathReplay.checked_lower physical hl hh hj
  | upper i q =>
    simp only [trim, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨hl, hh⟩, ⟨hs, hs'⟩ | hp⟩
    · exact SeparatingReplay.checked_upper physical hs hl hh (separating_sound hs')
    · obtain ⟨j, hj⟩ := partners_sound hp
      exact TwoPathReplay.checked_upper physical hl hh hj

def trims (data : Tables) (Q : Cell) : List Trim → Bool
  | [] => true
  | t :: ts => trim data Q t && trims data (t.apply Q) ts

theorem trims_sound {problem : Problem} {data : Tables} {Q : Cell} {ts : List Trim}
    (physical : ∀ p, problem.admissible p → Admissible p)
    (h : trims data Q ts = true) : TrimsChecked problem data Q ts := by
  induction ts generalizing Q with
  | nil => trivial
  | cons t ts ih =>
    have hh : trim data Q t = true ∧ trims data (t.apply Q) ts = true := by
      simpa only [trims, Bool.and_eq_true] using h
    exact ⟨trim_sound physical hh.1, ih hh.2⟩

end Bolza.KYFiniteReplay.ReplayGeometryCheck

#print axioms Bolza.KYFiniteReplay.ReplayGeometryCheck.exclude_sound
#print axioms Bolza.KYFiniteReplay.ReplayGeometryCheck.trims_sound
