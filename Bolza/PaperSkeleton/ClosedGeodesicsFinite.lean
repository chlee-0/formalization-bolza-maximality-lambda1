/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.ClosedGeodesics
public import Mathlib.Algebra.Group.Conj

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.ClosedGeodesicsFinite

open Model ClosedGeodesics Set
open scoped UpperHalfPlane
open ThinPartEmbeddedCollar ThinPartCompactDisplacement ThinPartNativeMinimum

private theorem conjugated_apply (X : Surface) (k g : X.group) (u : ℍ) :
    (k : ℍ ≃ᵢ ℍ) (((k⁻¹ * g * k : X.group) : ℍ ≃ᵢ ℍ) u) =
      (g : ℍ ≃ᵢ ℍ) ((k : ℍ ≃ᵢ ℍ) u) :=
  (k : ℍ ≃ᵢ ℍ).apply_symm_apply _

theorem translationLength_eq_of_isConj (X : Surface) {g v : X.group} (h : IsConj g v) :
    translationLength X g = translationLength X v := by
  obtain ⟨k, hk⟩ := isConj_iff.mp h
  have hv : v = k * g * k⁻¹ := hk.symm
  have hle (a b j : X.group) (hb : b = j⁻¹ * a * j) :
      translationLength X b ≤ translationLength X a := by
    obtain ⟨z, hz⟩ := translationLength_attained X a
    let u := (j : ℍ ≃ᵢ ℍ).symm z
    have hu : (j : ℍ ≃ᵢ ℍ) u = z := (j : ℍ ≃ᵢ ℍ).apply_symm_apply z
    calc
      translationLength X b ≤ dist u ((b : ℍ ≃ᵢ ℍ) u) := translationLength_le X b u
      _ = dist ((j : ℍ ≃ᵢ ℍ) u) ((j : ℍ ≃ᵢ ℍ) ((b : ℍ ≃ᵢ ℍ) u)) :=
        ((j : ℍ ≃ᵢ ℍ).dist_eq _ _).symm
      _ = translationLength X a := by rw [hb, conjugated_apply, hu, hz]
  exact le_antisymm (hle v g k (by rw [hv]; group))
    (hle g v k⁻¹ (by simpa only [inv_inv] using hv))

/-- Move an attaining point to a compact orbit cover. Each resulting deck motion
belongs to a finite set by local orbit separation and the diameter bound. -/
theorem finite_bounded_conjugacy_classes (X : Surface) (L : ℝ) :
    {c : ConjClasses X.group | ∃ g : X.group,
        ConjClasses.mk g = c ∧ translationLength X g ≤ L}.Finite := by
  letI : CompactSpace (Ambient X.group) := X.quotient.symm.compactSpace
  obtain ⟨K, hK, hcover⟩ := compact_orbits_exist X.group
  refine ((finite_motions X.group X.disjoint K hK L).image ConjClasses.mk).subset ?_
  rintro c ⟨g, rfl, hL⟩
  obtain ⟨z, hz⟩ := translationLength_attained X g
  obtain ⟨k, u, hu, hku⟩ := hcover z
  let v : X.group := k⁻¹ * g * k
  have hd : dist u ((v : ℍ ≃ᵢ ℍ) u) = translationLength X g := by
    calc
      _ = dist ((k : ℍ ≃ᵢ ℍ) u) ((k : ℍ ≃ᵢ ℍ) ((v : ℍ ≃ᵢ ℍ) u)) :=
        ((k : ℍ ≃ᵢ ℍ).dist_eq _ _).symm
      _ = translationLength X g := by
        rw [show v = k⁻¹ * g * k from rfl, conjugated_apply, hku, hz]
  refine ⟨v, ⟨u, hu, hd.trans_le hL⟩, ConjClasses.mk_eq_mk_iff_isConj.mpr ?_⟩
  exact isConj_iff.mpr ⟨k, by dsimp [v]; group⟩

end Bolza.PaperSkeleton.ClosedGeodesicsFinite
