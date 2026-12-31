/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.SpectralTrace.NativeCountedSpectrumSource

@[expose] public section

namespace Bolza.SpectralTrace

/-- At the first disagreement, the smaller value has an extra occurrence.
Every occurrence in the other sequence is confined to the common prefix. -/
private theorem extra_occurrence {a b : ℕ → ℝ} {k : ℕ} (hb : Monotone b)
    (hprefix : ∀ i < k, a i = b i) (hlt : a k < b k)
    (finite : {i | a i ≤ a k}.Finite) :
    {i | b i = a k}.ncard < {i | a i = a k}.ncard := by
  apply Set.ncard_lt_ncard
  · constructor
    · intro i hi
      change b i = a k at hi
      have hik : i < k := by
        by_contra! h
        exact hlt.not_ge ((hb h).trans_eq hi)
      exact (hprefix i hik).trans hi
    · intro h
      have he : b k = a k := h (show k ∈ {i | a i = a k} from rfl)
      exact hlt.ne he.symm
  · exact finite.subset fun i hi => le_of_eq (show a i = a k from hi)

/-- Monotone sequences with finite sublevels are determined by their multiplicities. -/
theorem countedSequence_unique {a b : ℕ → ℝ} (ha : Monotone a) (hb : Monotone b)
    (fa : ∀ t, {i | a i ≤ t}.Finite) (fb : ∀ t, {i | b i ≤ t}.Finite)
    (counts : ∀ t, {i | a i = t}.ncard = {i | b i = t}.ncard) : a = b := by
  funext k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases lt_trichotomy (a k) (b k) with hlt | he | hgt
    · exact False.elim ((extra_occurrence hb ih hlt (fa _)).ne (counts _).symm)
    · exact he
    · exact False.elim ((extra_occurrence ha (fun i hi => (ih i hi).symm) hgt (fb _)).ne
        (counts _))

end Bolza.SpectralTrace

#print axioms Bolza.SpectralTrace.countedSequence_unique
