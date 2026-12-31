/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Algebra.Module.Prod
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Constructions.SumProd
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Order.Filter.Finite
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.RuledChartJacobian

abbrev Plane := ℝ × ℝ

end Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.RuledChartJacobian

namespace Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.NextStep.ClosedCoverLipschitz

open Set Topology Filter
open scoped NNReal
open RuledChartJacobian (Plane)

/-- A finite closed cover of a convex set preserves a common Lipschitz
constant. At an interface a nearby point lies in some cell also containing
the interface point. No transversality or count of crossings is needed. -/
theorem finite_cover {ι : Type*} [Finite ι] (s : ι → Set Plane)
    (hc : ∀ i, IsClosed (s i)) (hv : Convex ℝ (⋃ i, s i))
    {K : ℝ≥0} {F : Plane → ℝ} (hl : ∀ i, LipschitzOnWith K F (s i)) :
    LipschitzOnWith K F (⋃ i, s i) := by
  refine LipschitzOnWith.of_dist_le_mul ?_
  intro y hy x hx
  let γ : ℝ → Plane := fun t => x + t • (y - x)
  have hγ : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have h0 : γ 0 = x := by simp [γ]
  have h1 : γ 1 = y := by simp only [γ, one_smul]; abel
  have hmem (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ∃ i, γ t ∈ s i := by
    apply mem_iUnion.mp
    have he : γ t = (1 - t) • x + t • y := by
      simp only [γ, sub_smul, one_smul, smul_sub]
      abel
    rw [he]
    exact hv hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)
  let T : Set ℝ := {t | dist (F (γ t)) (F x) ≤ (K : ℝ) * (t * dist y x)}
  let J : ι → Set ℝ := fun i => Icc (0 : ℝ) 1 ∩ γ ⁻¹' s i
  have hclosed : IsClosed (T ∩ Icc (0 : ℝ) 1) := by
    have he : T ∩ Icc (0 : ℝ) 1 = ⋃ i, J i ∩ T := by
      ext t
      constructor
      · rintro ⟨ht, ht'⟩
        obtain ⟨i, hi⟩ := hmem t ht'
        exact mem_iUnion.mpr ⟨i, ⟨ht', hi⟩, ht⟩
      · intro ht
        obtain ⟨i, hi, ht'⟩ := mem_iUnion.mp ht
        exact ⟨ht', hi.1⟩
    rw [he]
    apply isClosed_iUnion_of_finite
    intro i
    have hJ : IsClosed (J i) := isClosed_Icc.inter ((hc i).preimage hγ)
    have hF : ContinuousOn (F ∘ γ) (J i) :=
      (hl i).continuousOn.comp hγ.continuousOn (fun _ ht => ht.2)
    have hB : Continuous (fun t : ℝ => (K : ℝ) * (t * dist y x)) :=
      continuous_const.mul (continuous_id.mul continuous_const)
    have hdist : ContinuousOn (fun t => dist (F (γ t)) (F x)) (J i) := by
      intro t ht
      exact Filter.Tendsto.dist (hF t ht) continuousWithinAt_const
    exact hJ.isClosed_le hdist hB.continuousOn
  have ht0 : (0 : ℝ) ∈ T := by simp [T, h0]
  have ht1 : (1 : ℝ) ∈ T := by
    apply hclosed.mem_of_ge_of_forall_exists_gt ht0 zero_le_one
    rintro t ⟨ht, hta, htb⟩
    have hn : ∀ᶠ r in 𝓝 t, ∀ i, γ r ∈ s i → γ t ∈ s i := by
      rw [Filter.eventually_all]
      intro i
      by_cases hi : γ t ∈ s i
      · exact Eventually.of_forall fun _ _ => hi
      · have he : ∀ᶠ r in 𝓝 t, γ r ∈ (s i)ᶜ :=
          hγ.continuousAt ((hc i).isOpen_compl.mem_nhds hi)
        exact he.mono fun _ hr hh => False.elim (hr hh)
    have hn' : ∀ᶠ r in 𝓝[>] t, ∀ i, γ r ∈ s i → γ t ∈ s i := nhdsWithin_le_nhds hn
    obtain ⟨r, hr, htr, hr1⟩ := Filter.nonempty_of_mem (inter_mem hn' (Ioc_mem_nhdsGT htb))
    obtain ⟨i, hi⟩ := hmem r ⟨hta.trans htr.le, hr1⟩
    have hd : dist (γ r) (γ t) = (r - t) * dist y x := by
      have he : γ r - γ t = (r - t) • (y - x) := by simp only [γ, sub_smul]; abel
      rw [dist_eq_norm, he, norm_smul, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr htr),
        dist_eq_norm]
    refine ⟨r, ?_, htr, hr1⟩
    calc
      dist (F (γ r)) (F x)
          ≤ dist (F (γ r)) (F (γ t)) + dist (F (γ t)) (F x) := dist_triangle _ _ _
      _ ≤ (K : ℝ) * dist (γ r) (γ t) + (K : ℝ) * (t * dist y x) :=
          add_le_add ((hl i).dist_le_mul _ hi _ (hr i hi)) ht
      _ = (K : ℝ) * (r * dist y x) := by rw [hd]; ring
  simpa only [T, mem_ofPred_eq, h1, one_mul] using ht1

#print axioms finite_cover

end Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.NextStep.ClosedCoverLipschitz
