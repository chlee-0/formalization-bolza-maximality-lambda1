/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.SpectralTrace.NativeCountedSpectrumDimension
public import Bolza.SpectralTrace.NativeCountedSpectrumWeak
public import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Dimension
import TauCeti.Analysis.Normed.Operator.Compact.Orthonormal
import TauCeti.Order.Northcott.Enumeration

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Bolza.SpectralTrace.NativeCountedSpectrumBasis

open Filter Set
open scoped UpperHalfPlane InnerProductSpace
open ThinPartEmbeddedCollar ThinPartAmbientCharts ThinPartAmbientResolvent
open ThinPartAmbientEigenspaces NativeCountedSpectrumWeak

variable {Γ : Subgroup (ℍ ≃ᵢ ℍ)} {h : LocalDisjoint Γ}
variable (C : ThinPartAmbientL2.Cover Γ h) (ha : AnalyticAction Γ)
local notation "Ltwo" => ThinPartAmbientWeakGraph.Scalar Γ h

variable [CompactSpace (Ambient Γ)]

/-- The full native resolvent gives the basis, including the mode at resolvent eigenvalue one. -/
theorem exists_resolvent_basis :
    ∃ (s : Set Ltwo) (b : HilbertBasis s ℝ Ltwo) (μ : s → ℝ),
      (∀ i, μ i ≠ 0) ∧ (∀ i, resolvent C ha (b i) = μ i • b i) := by
  have hinj := ThinPartAmbientSmoothScalar.resolvent_injective Γ h ha C
  have hker : LinearMap.ker (resolvent C ha).toLinearMap = ⊥ := LinearMap.ker_eq_bot.mpr hinj
  obtain ⟨s, b, μ, hb, hμ, hv⟩ :=
    ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector_ne_zero
      (ThinPartAmbientRellich.resolvent_compact Γ h ha C)
      (fun f g => resolvent_symmetric C ha f g) hker
  refine ⟨s, b, μ, hμ, fun i => ?_⟩
  have hi : b i = i.val := congrFun hb i
  rw [hi]
  exact Module.End.mem_eigenspace_iff.mp (hv i).1

/-- Each basis index contributes to the finite sublevel set with its own multiplicity. -/
theorem finite_shifted_sublevel {ι : Type*} (b : HilbertBasis ι ℝ Ltwo) (μ : ι → ℝ)
    (hμ : ∀ i, μ i ≠ 0) (hb : ∀ i, resolvent C ha (b i) = μ i • b i) (t : ℝ) :
    {i | (μ i)⁻¹ - 1 ≤ t}.Finite := by
  have hn (i : ι) : 0 ≤ (μ i)⁻¹ - 1 := by
    apply eigenvalue_nonneg C ha _ (b i) _ (b.orthonormal.ne_zero i)
    exact (resolvent_eigenspace_iff C ha _ (hμ i) _).mp (Module.End.mem_eigenspace_iff.mpr (hb i))
  by_cases ht : 0 < t + 1
  · have hfin := IsCompactOperator.finite_setOf_le_norm_of_orthonormal
      (T := (resolvent C ha).toLinearMap) (ThinPartAmbientRellich.resolvent_compact Γ h ha C)
      b.orthonormal hb (inv_pos.mpr ht)
    refine hfin.subset fun i hi => ?_
    have hpos : 0 < (μ i)⁻¹ := by linarith only [hn i]
    have hle : (μ i)⁻¹ ≤ t + 1 := by
      change (μ i)⁻¹ - 1 ≤ t at hi
      linarith only [hi]
    change (t + 1)⁻¹ ≤ ‖μ i‖
    simpa only [inv_inv, Real.norm_eq_abs, abs_of_pos (inv_pos.mp hpos)] using inv_anti₀ hpos hle
  · refine Set.finite_empty.subset fun i hi => ?_
    change (μ i)⁻¹ - 1 ≤ t at hi
    exact (ht (by linarith only [hn i, hi])).elim

open MeasureTheory in
/-- Reindex the actual Hilbert basis along an increasing enumeration of the shifted values. -/
theorem exists_ordered_resolvent_basis [IsFiniteMeasure (ThinPartAmbientVolume.metricVolume Γ h)] :
    ∃ (b : HilbertBasis ℕ ℝ Ltwo) (μ : ℕ → ℝ),
      (∀ n, μ n ≠ 0) ∧ (∀ n, resolvent C ha (b n) = μ n • b n) ∧
      Monotone (fun n => (μ n)⁻¹ - 1) ∧ Tendsto (fun n => (μ n)⁻¹ - 1) atTop atTop := by
  obtain ⟨s, b, μ, hμ, hb⟩ := exists_resolvent_basis C ha
  letI : Infinite s := b.infinite_iff_not_finiteDimensional.mpr
    (NativeCountedSpectrumDimension.scalar_not_finiteDimensional (h := h) ha)
  have hf := finite_shifted_sublevel C ha b μ hμ hb
  obtain ⟨e, he⟩ := TauCeti.exists_equiv_monotone_comp_of_finite_setOf_le
    (fun i => (μ i)⁻¹ - 1) hf
  refine ⟨b.reindexOfRepr e.symm, μ ∘ e, fun n => hμ (e n), fun n => ?_, he,
    TauCeti.tendsto_comp_atTop_of_finite_setOf_le hf e.injective⟩
  have hbn : b.reindexOfRepr e.symm n = b (e n) := by simp
  rw [hbn]
  exact hb (e n)

end Bolza.SpectralTrace.NativeCountedSpectrumBasis
