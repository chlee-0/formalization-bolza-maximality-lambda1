/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.Model
public import Bolza.SpectralTrace.CountedSequenceUniqueness
public import Bolza.LocalMaximalityCurveDensityRegularity

@[expose] public section
noncomputable section

namespace Bolza.PaperSkeleton.Model
open Filter Topology

/-- Multiplicity on the given surface, using its own metric and volume. -/
def weakMultiplicity (X : Surface) (t : ℝ) : ℕ := by
  letI := X.quotient.symm.compactSpace
  letI := ThinPartUniformizingAction.finite_volume X.group X.disjoint
    (ThinPartIsometryAnalytic.groups_analytic X.group)
  letI := regularMetric X
  exact Module.finrank ℝ (ThinPartSourceOperator.eigenspace X.group X.disjoint
    X.projection X.quotient X.projection_eq X.localDiffeo
    X.pullback (ThinPartAmbientL2.canonicalCover X.group X.disjoint) t)

def NumbersSpectrum (X : Surface) (a : ℕ → ℝ) : Prop :=
  Monotone a ∧ Tendsto a atTop atTop ∧ a 0 = 0 ∧ (∀ n, 0 < a (n + 1)) ∧
    ∀ t, weakMultiplicity X t = {i | a i = t}.ncard

theorem exists_numbering (X : Surface) : ∃ a, NumbersSpectrum X a := by
  letI := regularMetric X
  obtain ⟨_, a, _, hm, ht, hz, _, hp, _, _, _, hc⟩ :=
    SpectralTrace.NativeCountedSpectrumSource.exists_source_counted_weak_spectrum
      X.group X.disjoint X.projection X.quotient X.projection_eq X.localDiffeo
      X.pullback (ThinPartAmbientL2.canonicalCover X.group X.disjoint)
  exact ⟨a, hm, ht, hz, hp, hc⟩

private theorem finite_sublevels {a : ℕ → ℝ} (h : Tendsto a atTop atTop) (t : ℝ) :
    {i | a i ≤ t}.Finite := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h.eventually (eventually_gt_atTop t))
  exact (Set.finite_Iio N).subset fun i hi =>
    lt_of_not_ge fun hle => (hN i hle).not_ge hi

/-- Index zero is the constant mode. Repeated values occupy consecutive slots. -/
def eigenvalue (X : Surface) : ℕ → ℝ := (exists_numbering X).choose

theorem eigenvalue_spec (X : Surface) : NumbersSpectrum X (eigenvalue X) :=
  (exists_numbering X).choose_spec

theorem eigenvalue_eq_of_numbering {X : Surface} {a : ℕ → ℝ} (ha : NumbersSpectrum X a) :
    eigenvalue X = a := by
  obtain ⟨hm, ht, _, _, hc⟩ := eigenvalue_spec X
  obtain ⟨hm', ht', _, _, hc'⟩ := ha
  exact SpectralTrace.countedSequence_unique hm hm' (finite_sublevels ht)
    (finite_sublevels ht') fun t => (hc t).symm.trans (hc' t)

/-- The constant mode occurs exactly once on every surface. -/
theorem weakMultiplicity_zero (X : Surface) : weakMultiplicity X 0 = 1 := by
  obtain ⟨_, _, hz, hp, hc⟩ := eigenvalue_spec X
  have h : {i | eigenvalue X i = 0} = {0} := by
    ext i
    change eigenvalue X i = 0 ↔ i = 0
    cases i with
    | zero => exact iff_of_true hz rfl
    | succ n => exact iff_of_false (hp n).ne' (Nat.succ_ne_zero n)
  rw [hc 0, h, Set.ncard_singleton]

/-- The first positive slot agrees with the intrinsic weak Laplacian. -/
theorem eigenvalue_one (X : Surface) : eigenvalue X 1 = lambda1 X := by
  letI := X.quotient.symm.compactSpace
  letI := ThinPartUniformizingAction.finite_volume X.group X.disjoint
    (ThinPartIsometryAnalytic.groups_analytic X.group)
  letI := regularMetric X
  let A := ThinPartAmbientL2.canonicalCover X.group X.disjoint
  have hm := ThinPartMetricFirstValue.mem_positiveEigenvalues_iff X.group X.disjoint
    X.quotient X.projection X.projection_eq X.localDiffeo X.pullback A
  have hl := ThinPartMetricFirstValue.firstValue_isLeast X.group X.disjoint
    X.quotient X.projection X.projection_eq X.localDiffeo X.pullback A
  rw [lambda1, ThinPartIntrinsicSpectrum.lambda1_eq_firstValue X.group X.disjoint
    X.projection X.quotient X.projection_eq X.localDiffeo X.pullback A]
  obtain ⟨mono, ht, hz, hp, hc⟩ := eigenvalue_spec X
  apply le_antisymm
  · obtain ⟨htpos, x, hx, he⟩ := (hm _).mp hl.1
    letI := ThinPartSourceOperator.compact_eigenspace_finite X.group X.disjoint
      X.projection X.quotient X.projection_eq X.localDiffeo X.pullback A
      (ThinPartSourceThin.firstValue X.group X.disjoint X.quotient A)
    have hd : 0 < weakMultiplicity X (ThinPartSourceThin.firstValue X.group X.disjoint X.quotient A) := by
      unfold weakMultiplicity
      exact Module.finrank_pos_iff_exists_ne_zero.mpr
        ⟨⟨x, he⟩, fun h => hx (congrArg Subtype.val h)⟩
    rw [hc] at hd
    obtain ⟨i, hi⟩ := Set.nonempty_of_ncard_ne_zero hd.ne'
    change eigenvalue X i = ThinPartSourceThin.firstValue X.group X.disjoint X.quotient A at hi
    cases i with
    | zero => exact False.elim (htpos.ne' (hi.symm.trans hz))
    | succ n => exact (mono (Nat.succ_le_succ (Nat.zero_le n))).trans_eq hi
  · apply hl.2
    apply (hm _).mpr
    have hf := (finite_sublevels ht (eigenvalue X 1)).subset
      (show {i | eigenvalue X i = eigenvalue X 1} ⊆ _ from fun i hi => le_of_eq hi)
    have hd : 0 < weakMultiplicity X (eigenvalue X 1) := by
      rw [hc]
      exact (Set.ncard_pos hf).mpr ⟨1, rfl⟩
    letI := ThinPartSourceOperator.compact_eigenspace_finite X.group X.disjoint
      X.projection X.quotient X.projection_eq X.localDiffeo X.pullback A (eigenvalue X 1)
    unfold weakMultiplicity at hd
    obtain ⟨x, hx⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hd
    exact ⟨hp 0, x.val, fun h => hx (Subtype.ext h), x.property⟩

end Bolza.PaperSkeleton.Model

#print axioms Bolza.PaperSkeleton.Model.eigenvalue_spec
#print axioms Bolza.PaperSkeleton.Model.eigenvalue_eq_of_numbering
#print axioms Bolza.PaperSkeleton.Model.weakMultiplicity_zero
#print axioms Bolza.PaperSkeleton.Model.eigenvalue_one
