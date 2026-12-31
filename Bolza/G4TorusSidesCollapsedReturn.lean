/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4TorusSidesReturnRegion
import Bolza.G4TorusSidesPeriodicWindow
import all Bolza.G4TorusSidesEmptyReturnSpan
import Mathlib.Tactic.Linarith

@[expose] public section
set_option autoImplicit false

namespace Bolza.G4TorusSidesCollapsedReturn

open Set TauCeti G4TorusSidesReturnRegion
open G4TorusSidesEmptyReturnSpan (period_injOn)
open G4TorusSidesPeriodicWindow (range_eq_half_open_period)

private theorem image_span_eq_range_of_equal_marks {Y : Type*} (p : ℝ → Y)
    (hper : Function.Periodic p 1) (hi : InjOn p (Ico (0 : ℝ) 1))
    {a b : ℝ} (hab : a < b) (he : p a = p b) : p '' Icc a b = range p := by
  have hperiod : a + 1 ≤ b := by
    by_contra hn
    exact hab.ne (period_injOn p hper hi a ⟨le_rfl, by linarith⟩
      ⟨hab.le, lt_of_not_ge hn⟩ he)
  refine Subset.antisymm (image_subset_range _ _) ?_
  rw [range_eq_half_open_period p hper a]
  exact image_mono (fun _ h => ⟨h.1, h.2.le.trans hperiod⟩)

private theorem image_unordered_span_eq_range {Y : Type*} (p : ℝ → Y)
    (hper : Function.Periodic p 1) (hi : InjOn p (Ico (0 : ℝ) 1))
    {a b : ℝ} (hab : a ≠ b) (he : p a = p b) : p '' uIcc a b = range p := by
  rcases lt_or_gt_of_ne hab with hlt | hlt
  · rw [uIcc_of_le hlt.le]
    exact image_span_eq_range_of_equal_marks p hper hi hlt he
  · rw [uIcc_comm a b, uIcc_of_le hlt.le]
    exact image_span_eq_range_of_equal_marks p hper hi hlt he.symm

/-- If the corners of a return have the same native mark, its bank
spans a full period. With the exact opposite bank mark, every native
contact must then be that common corner mark. -/
theorem native_contacts_subsingleton_of_collapsed_corners
    {ι κ Y : Type*} {L : ι → C(ℝ, ℂ)} {M : κ → C(ℝ, ℂ)}
    (D : ReturnRegion L M) {f : ℂ → Y} {P K : Set Y}
    (hP : range (f ∘ L D.i) = P)
    (hper : Function.Periodic (f ∘ L D.i) 1)
    (hi : InjOn (f ∘ L D.i) (Ico (0 : ℝ) 1))
    (hK : f ⁻¹' K ∩ D.region = M D.j '' uIcc D.u D.v)
    (he : f (L D.i D.s) = f (L D.i D.t)) : (P ∩ K).Subsingleton := by
  have hsingle (z : Y) (hz : z ∈ P ∩ K) : z = f (L D.i D.s) := by
    have hspan := image_unordered_span_eq_range (f ∘ L D.i) hper hi D.distinct he
    obtain ⟨r, hr, hrz⟩ := hspan.symm.subset (hP.symm.subset hz.1)
    change f (L D.i r) = z at hrz
    have hrP : L D.i r ∈ L D.i '' uIcc D.s D.t := ⟨r, hr, rfl⟩
    have hrA : L D.i r ∈ D.region :=
      subset_filledHull (show L D.i r ∈ D.rim from Or.inl hrP)
    have hrK : f (L D.i r) ∈ K := hrz.symm ▸ hz.2
    have hrQ := hK.subset ⟨hrK, hrA⟩
    have hend := D.meet.subset ⟨hrP, hrQ⟩
    rcases hend with hs | ht
    · exact hrz.symm.trans (congrArg f hs)
    · have ht : L D.i r = L D.i D.t := ht
      exact hrz.symm.trans ((congrArg f ht).trans he.symm)
  intro a ha b hb
  exact (hsingle a ha).trans (hsingle b hb).symm

end Bolza.G4TorusSidesCollapsedReturn
