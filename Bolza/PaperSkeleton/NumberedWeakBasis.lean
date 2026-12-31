/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.NumberedSpectrum
public import Bolza.SpectralTrace.NativeCountedSpectrumSource

@[expose] public section
noncomputable section

namespace Bolza.PaperSkeleton.Model
open MeasureTheory
open scoped InnerProductSpace

/-- A real basis with weak equations on the full native Sobolev domain. -/
theorem exists_numbered_weak_basis (X : Surface) :
    letI := regularMetric X
    let A := ThinPartAmbientL2.canonicalCover X.group X.disjoint
    let H := ThinPartSourceH1.ScalarH1 X.group X.disjoint X.projection X.quotient X.projection_eq X.localDiffeo X.pullback A
    let J := ThinPartSourceH1.value X.group X.disjoint X.projection X.quotient X.projection_eq X.localDiffeo X.pullback A
    let D := ThinPartSourceOperator.dirichlet X.group X.disjoint X.projection X.quotient X.projection_eq X.localDiffeo X.pullback A
    ∃ (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (ThinPartSourceVolume.metricVolume X.group X.disjoint X.quotient)))
      (u : ℕ → H), (∀ n, J (u n) = b n) ∧
      ∀ n (v : H), D (u n) v = inner ℝ (eigenvalue X n • b n) (J v) := by
  letI := regularMetric X
  obtain ⟨b, a, u, hm, ht, hz, _, hp, _, hv, hw, hc⟩ :=
    SpectralTrace.NativeCountedSpectrumSource.exists_source_counted_weak_spectrum
      X.group X.disjoint X.projection X.quotient X.projection_eq X.localDiffeo
      X.pullback (ThinPartAmbientL2.canonicalCover X.group X.disjoint)
  have ha : NumbersSpectrum X a := ⟨hm, ht, hz, hp, hc⟩
  rw [eigenvalue_eq_of_numbering ha]
  exact ⟨b, u, hv, hw⟩

/-- Each numbered basis element belongs to the source operator domain. -/
theorem exists_numbered_operator_basis (X : Surface) :
    letI := regularMetric X
    let A := ThinPartAmbientL2.canonicalCover X.group X.disjoint
    ∃ b : HilbertBasis ℕ ℝ (Lp ℝ 2 (ThinPartSourceVolume.metricVolume X.group X.disjoint X.quotient)),
      ∀ n, b n ∈ ThinPartSourceOperator.eigenspace X.group X.disjoint
      X.projection X.quotient X.projection_eq X.localDiffeo X.pullback A (eigenvalue X n) := by
  letI := regularMetric X
  let A := ThinPartAmbientL2.canonicalCover X.group X.disjoint
  obtain ⟨b, u, hv, hw⟩ := exists_numbered_weak_basis X
  refine ⟨b, fun n => ?_⟩
  rw [ThinPartSourceOperator.eigenspace_iff X.group X.disjoint
      X.projection X.quotient X.projection_eq X.localDiffeo X.pullback A,
    ThinPartSourceOperator.operator_graph_iff X.group X.disjoint
      X.projection X.quotient X.projection_eq X.localDiffeo X.pullback A]
  exact ⟨u n, hv n, hw n⟩

/-- The source operator and full weak equation describe the same eigenspace. -/
theorem mem_eigenspace_iff_weak (X : Surface) (t : ℝ)
    (x : Lp ℝ 2 (ThinPartSourceVolume.metricVolume X.group X.disjoint X.quotient)) :
    letI := regularMetric X
    let A := ThinPartAmbientL2.canonicalCover X.group X.disjoint
    let H := ThinPartSourceH1.ScalarH1 X.group X.disjoint X.projection X.quotient X.projection_eq X.localDiffeo X.pullback A
    let J := ThinPartSourceH1.value X.group X.disjoint X.projection X.quotient X.projection_eq X.localDiffeo X.pullback A
    let D := ThinPartSourceOperator.dirichlet X.group X.disjoint X.projection X.quotient X.projection_eq X.localDiffeo X.pullback A
    x ∈ ThinPartSourceOperator.eigenspace X.group X.disjoint
      X.projection X.quotient X.projection_eq X.localDiffeo X.pullback A t ↔
      ∃ u : H, J u = x ∧ ∀ v : H, D u v = t * inner ℝ x (J v) := by
  letI := regularMetric X
  let A := ThinPartAmbientL2.canonicalCover X.group X.disjoint
  dsimp only
  rw [ThinPartSourceOperator.eigenspace_iff X.group X.disjoint
      X.projection X.quotient X.projection_eq X.localDiffeo X.pullback A,
    ThinPartSourceOperator.operator_graph_iff X.group X.disjoint
      X.projection X.quotient X.projection_eq X.localDiffeo X.pullback A]
  unfold ThinPartSourceOperator.Represents
  constructor
  · rintro ⟨u, hu, hw⟩
    exact ⟨u, hu, fun v => (hw v).trans (real_inner_smul_left _ _ _)⟩
  · rintro ⟨u, hu, hw⟩
    exact ⟨u, hu, fun v => (hw v).trans (real_inner_smul_left _ _ _).symm⟩

end Bolza.PaperSkeleton.Model

#print axioms Bolza.PaperSkeleton.Model.exists_numbered_weak_basis
#print axioms Bolza.PaperSkeleton.Model.exists_numbered_operator_basis
#print axioms Bolza.PaperSkeleton.Model.mem_eigenspace_iff_weak
