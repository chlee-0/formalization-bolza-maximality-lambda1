/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.SpectralTrace.NativeCountedSpectrumBasis
public import Bolza.SpectralTrace.NativeCountedSpectrumMultiplicity

/-! The native spectral sequence used by the heat trace. The relevant index is the fourth
positive position. Its comparison with `formFourthValue` and
the heat-trace identity require further proofs.

TauCeti `f98bd9c3c208db35fc8f57a4d28b8c152fb83008` supplies the Hilbert basis of the
given compact injective symmetric operator, reindexing via finite sublevels, and the dimension
of a diagonal eigenspace. The operator in all these applications is the existing native weak
resolvent. The smooth manifold `SobolevH1` eigenbasis would require identifying TauCeti's
smooth completion, volume and weak graph with the native ones. For `formFourthValue`,
`CompactFormPair.eigenvalue_eq_rayleighMinMax` gives the entry at index 3 on the mean-zero form
pair. Applying it here requires the actual mean-zero compact form pair, the basis with the
constant removed, and transport from dimension-exact H¹ planes to the native L² upper levels. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Bolza.SpectralTrace.NativeCountedSpectrum

open Filter MeasureTheory Set
open scoped UpperHalfPlane InnerProductSpace
open ThinPartEmbeddedCollar ThinPartAmbientCharts ThinPartAmbientScalarH1
open ThinPartAmbientResolvent ThinPartAmbientEigenspaces
open NativeCountedSpectrumWeak NativeCountedSpectrumBasis NativeCountedSpectrumMultiplicity

variable {Γ : Subgroup (ℍ ≃ᵢ ℍ)} {h : LocalDisjoint Γ}
variable (C : ThinPartAmbientL2.Cover Γ h) (ha : AnalyticAction Γ)
local notation "Ltwo" => ThinPartAmbientWeakGraph.Scalar Γ h

private theorem shifted_fiber (μ : ℕ → ℝ) (ν : ℝ) :
    {n | μ n = (ν + 1)⁻¹} = {n | (μ n)⁻¹ - 1 = ν} := by
  ext n
  change μ n = (ν + 1)⁻¹ ↔ (μ n)⁻¹ - 1 = ν
  constructor
  · intro hn
    rw [hn, inv_inv, add_sub_cancel_right]
  · intro hn
    have he : (μ n)⁻¹ = ν + 1 := by linarith only [hn]
    rw [← he, inv_inv]

private theorem native_finrank_eq_count (b : HilbertBasis ℕ ℝ Ltwo) (μ : ℕ → ℝ)
    (hb : ∀ n, resolvent C ha (b n) = μ n • b n)
    (hn : ∀ n, 0 ≤ (μ n)⁻¹ - 1) (hfinite : ∀ t : ℝ, {n | (μ n)⁻¹ - 1 ≤ t}.Finite)
    (ν : ℝ) : Module.finrank ℝ (eigenspace C ha ν) = {n | (μ n)⁻¹ - 1 = ν}.ncard := by
  rcases lt_or_ge ν 0 with hneg | hnonneg
  · have he : {n | (μ n)⁻¹ - 1 = ν} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro n hmem
      change (μ n)⁻¹ - 1 = ν at hmem
      exact hneg.not_ge (hmem ▸ hn n)
    rw [eigenspace_negative C ha ν hneg, he]
    simp
  · rw [eigenspace_eq_resolvent_eigenspace C ha ν hnonneg, ← shifted_fiber μ ν]
    apply eigenspace_finrank_eq_ncard (resolvent C ha) (fun f g => resolvent_symmetric C ha f g) b μ hb
    rw [shifted_fiber μ ν]
    exact (hfinite ν).subset (fun _ hi => le_of_eq hi)

private theorem first_position_zero {lambda : ℕ → ℝ} (hm : Monotone lambda)
    (hn : ∀ n, 0 ≤ lambda n) (hc : {n | lambda n = 0}.ncard = 1) :
    lambda 0 = 0 ∧ ∀ n, 0 < lambda (n + 1) := by
  obtain ⟨j, hj⟩ := Set.ncard_eq_one.mp hc
  have hjz : lambda j = 0 := by
    change j ∈ {n | lambda n = 0}
    rw [hj]
    exact Set.mem_singleton j
  have hzero : lambda 0 = 0 := le_antisymm ((hm (Nat.zero_le j)).trans hjz.le) (hn 0)
  refine ⟨hzero, fun n => ?_⟩
  by_contra! hp
  have hm₀ : 0 ∈ {n | lambda n = 0} := hzero
  have hmₙ : n + 1 ∈ {n | lambda n = 0} := le_antisymm hp (hn (n + 1))
  simp only [hj, Set.mem_singleton_iff] at hm₀ hmₙ
  omega

/-- The actual native weak spectrum has one ordered L² Hilbert basis. The distinguished constant
mode is at index zero, every positive index is counted with multiplicity, and the eigen-equations
are tested on the entire native H¹ domain. -/
theorem exists_counted_weak_spectrum [CompactSpace (Ambient Γ)]
    [IsFiniteMeasure (ThinPartAmbientVolume.metricVolume Γ h)] :
    ∃ (b : HilbertBasis ℕ ℝ Ltwo) (lambda : ℕ → ℝ) (u : ℕ → ScalarH1 C ha),
      Monotone lambda ∧ Tendsto lambda atTop atTop ∧
      lambda 0 = 0 ∧ b 0 ∈ Submodule.span ℝ {ThinPartAmbientCentering.constantValue (h := h) 1} ∧
      (∀ n, 0 < lambda (n + 1)) ∧
      (∀ n, resolvent C ha (b n) = (lambda n + 1)⁻¹ • b n) ∧
      (∀ n, value C ha (u n) = b n) ∧
      (∀ n (v : ScalarH1 C ha), dirichlet C ha (u n) v = inner ℝ (lambda n • b n) (value C ha v)) ∧
      ∀ ν : ℝ, Module.finrank ℝ (eigenspace C ha ν) = {n | lambda n = ν}.ncard := by
  obtain ⟨b, μ, hμ, hb, hm, ht⟩ := exists_ordered_resolvent_basis C ha
  let lambda (n : ℕ) : ℝ := (μ n)⁻¹ - 1
  have hv (n : ℕ) : b n ∈ eigenspace C ha (lambda n) :=
    (resolvent_eigenspace_iff C ha _ (hμ n) _).mp (Module.End.mem_eigenspace_iff.mpr (hb n))
  have hn (n : ℕ) : 0 ≤ lambda n := eigenvalue_nonneg C ha _ _ (hv n) (b.orthonormal.ne_zero n)
  have hc := native_finrank_eq_count C ha b μ hb hn (finite_shifted_sublevel C ha b μ hμ hb)
  obtain ⟨hzero, hpos⟩ := first_position_zero (lambda := lambda) hm hn
    ((hc 0).symm.trans (zero_multiplicity C ha))
  have hz : b 0 ∈ eigenspace C ha 0 := by simpa only [hzero] using hv 0
  have hconst : b 0 ∈ Submodule.span ℝ {ThinPartAmbientCentering.constantValue (h := h) 1} := by
    rw [← zero_eigenspace C ha]
    exact hz
  have hweak (n : ℕ) := (eigenspace_iff_full_weak C ha _ _).mp (hv n)
  choose u hu hw using hweak
  refine ⟨b, lambda, u, hm, ht, hzero, hconst, hpos, ?_, hu, hw, hc⟩
  intro n
  have he : (lambda n + 1)⁻¹ = μ n := by
    change (((μ n)⁻¹ - 1) + 1)⁻¹ = μ n
    rw [sub_add_cancel, inv_inv]
  rw [he]
  exact hb n

end Bolza.SpectralTrace.NativeCountedSpectrum
