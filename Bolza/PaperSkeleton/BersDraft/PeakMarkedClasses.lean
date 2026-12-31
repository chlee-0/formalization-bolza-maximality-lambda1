/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.FiniteTraces
import Mathlib.Tactic.Group

/-!
The fixed-surface unoriented classes and bounded-length finiteness for
Gendulphe §5.2.1. An index is the inverse pair of deck conjugacy classes
of a simple geodesic. This keeps distinct twists distinct even at equal length.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.PeakMarkedClasses

open Model Geodesics ClosedGeodesics ClosedGeodesicsFinite ClosedGeodesicsLengths
open scoped UpperHalfPlane

/-- The two possible oriented classes of one unoriented deck motion. -/
def deckPair (X : Surface) (g : X.group) : Set (ConjClasses X.group) :=
  {k | k = ConjClasses.mk g ∨ k = ConjClasses.mk g⁻¹}

private theorem inverse_isConj {X : Surface} {g h : X.group}
    (hc : IsConj g h) : IsConj g⁻¹ h⁻¹ := by
  obtain ⟨k, hk⟩ := isConj_iff.mp hc
  refine isConj_iff.mpr ⟨k, ?_⟩
  rw [← hk]
  group

theorem deckPair_eq_iff {X : Surface} {g h : X.group} :
    deckPair X g = deckPair X h ↔ IsConj g h ∨ IsConj g⁻¹ h := by
  constructor
  · intro heq
    have hm : ConjClasses.mk h ∈ deckPair X g := by
      rw [heq]
      exact Or.inl rfl
    change ConjClasses.mk h = ConjClasses.mk g ∨ ConjClasses.mk h = ConjClasses.mk g⁻¹ at hm
    rcases hm with hm | hm
    · exact Or.inl (ConjClasses.mk_eq_mk_iff_isConj.mp hm.symm)
    · exact Or.inr (ConjClasses.mk_eq_mk_iff_isConj.mp hm.symm)
  · rintro (hc | hc)
    · have he := ConjClasses.mk_eq_mk_iff_isConj.mpr hc
      have hi := ConjClasses.mk_eq_mk_iff_isConj.mpr (inverse_isConj (X := X) hc)
      ext k
      change (k = ConjClasses.mk g ∨ k = ConjClasses.mk g⁻¹) ↔
        (k = ConjClasses.mk h ∨ k = ConjClasses.mk h⁻¹)
      rw [he, hi]
    · have he := ConjClasses.mk_eq_mk_iff_isConj.mpr hc
      have hi : ConjClasses.mk g = ConjClasses.mk h⁻¹ :=
        ConjClasses.mk_eq_mk_iff_isConj.mpr
          (by simpa only [inv_inv] using inverse_isConj (X := X) hc)
      ext k
      change (k = ConjClasses.mk g ∨ k = ConjClasses.mk g⁻¹) ↔
        (k = ConjClasses.mk h ∨ k = ConjClasses.mk h⁻¹)
      rw [he, hi]
      exact or_comm

/-- Unoriented classes realized by actual simple geodesics on the reference surface. -/
def CurveClass (X : Surface) :=
  {k : Set (ConjClasses X.group) // ∃ (c : SimpleGeodesic X) (g : X.group),
    Represents X g c.path ∧ c.length = translationLength X g ∧ deckPair X g = k}

/-- Recover one native representative from a realized class. -/
def realize {X : Surface} (k : CurveClass X) : SimpleGeodesic X :=
  Classical.choose k.property

theorem positive {X : Surface} (k : CurveClass X) : 0 < (realize k).length :=
  (realize k).positive

theorem realize_spec {X : Surface} (k : CurveClass X) :
    ∃ g : X.group, Represents X g (realize k).path ∧
      (realize k).length = translationLength X g ∧ deckPair X g = k.val :=
  Classical.choose_spec k.property

private theorem translationLength_inv (X : Surface) (g : X.group) :
    translationLength X g⁻¹ = translationLength X g := by
  let e : ℍ ≃ᵢ ℍ := g
  have hd (z : ℍ) : dist z (e.symm z) = dist z (e z) := calc
    _ = dist (e z) (e (e.symm z)) := (e.dist_eq _ _).symm
    _ = _ := by rw [e.apply_symm_apply, dist_comm]
  unfold translationLength
  exact congrArg (fun f : ℍ → ℝ => ⨅ z : ℍ, f z) (funext hd)

/-- Every deck motion representing a simple geodesic has its native length. -/
theorem length_eq_translation_of_represents {X : Surface} (c : SimpleGeodesic X)
    {g : X.group} (hg : Represents X g c.path) : c.length = translationLength X g := by
  obtain ⟨h, _, hh, hlen⟩ := simpleGeodesic_length_eq_translation X c
  exact hlen.trans (translationLength_eq_of_isConj X
    (FiniteTraces.Realization.represents_isConj c.path hh hg))

/-- Assign the class using any deck motion from a lift of one period. -/
def classOf {X : Surface} (c : SimpleGeodesic X) (g : X.group)
    (hg : Represents X g c.path) : CurveClass X :=
  ⟨deckPair X g, ⟨c, g, hg, length_eq_translation_of_represents c hg, rfl⟩⟩

theorem classOf_eq_iff {X : Surface} (c d : SimpleGeodesic X) {g h : X.group}
    (hg : Represents X g c.path) (hh : Represents X h d.path) :
    classOf c g hg = classOf d h hh ↔ IsConj g h ∨ IsConj g⁻¹ h := by
  constructor
  · intro heq
    exact deckPair_eq_iff.mp (congrArg Subtype.val heq)
  · intro hc
    exact Subtype.ext (deckPair_eq_iff.mpr hc)

theorem realize_classOf {X : Surface} (c : SimpleGeodesic X) {g : X.group}
    (hg : Represents X g c.path) :
    Set.range (realize (classOf c g hg)).path = Set.range c.path ∧
      (realize (classOf c g hg)).length = c.length := by
  obtain ⟨h, hh, hl, hk⟩ := realize_spec (classOf c g hg)
  have hc : IsConj h g ∨ IsConj h⁻¹ g := deckPair_eq_iff.mp hk
  refine ⟨FiniteTraces.trace_eq_of_isConj_or_inv _ c hh hg hc, ?_⟩
  rw [hl, length_eq_translation_of_represents c hg]
  rcases hc with hc | hc
  · exact translationLength_eq_of_isConj X hc
  · exact (translationLength_inv X h).symm.trans (translationLength_eq_of_isConj X hc)

private def pairOfConj (X : Surface) (k : ConjClasses X.group) : Set (ConjClasses X.group) :=
  deckPair X (Classical.choose (ConjClasses.exists_rep k))

private theorem pairOfConj_mk (X : Surface) (g : X.group) :
    pairOfConj X (ConjClasses.mk g) = deckPair X g :=
  deckPair_eq_iff.mpr (Or.inl (ConjClasses.mk_eq_mk_iff_isConj.mp
    (Classical.choose_spec (ConjClasses.exists_rep (ConjClasses.mk g)))))

/-- Bounded length cuts out finitely many distinct unoriented classes on a fixed surface. -/
theorem finiteShort (X : Surface) (R : ℝ) :
    {k : CurveClass X | (realize k).length ≤ R}.Finite := by
  apply Set.Finite.of_finite_image (f := fun k : CurveClass X => k.val)
  · apply ((finite_bounded_conjugacy_classes X R).image (pairOfConj X)).subset
    rintro _ ⟨k, hk, rfl⟩
    obtain ⟨g, _, hlen, hpair⟩ := realize_spec k
    exact ⟨ConjClasses.mk g, ⟨g, rfl, hlen.symm.trans_le hk⟩,
      (pairOfConj_mk X g).trans hpair⟩
  · intro a _ b _ hab
    exact Subtype.ext hab

end Bolza.PaperSkeleton.BersDraft.PeakMarkedClasses
