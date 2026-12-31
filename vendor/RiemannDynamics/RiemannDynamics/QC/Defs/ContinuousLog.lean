/-
Copyright (c) 2026 Will (Ziang) Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will (Ziang) Li
-/
/- Added in the Bolza source tree relative to RiemannDynamics at b3fa37cc0f18. -/
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Order.ProjIcc
import TauCeti.Analysis.Complex.ContinuousLog.Basic

/-! # Continuous logarithms on closed real intervals and rectangles

The lift statements come from `Hyperbolic.PathWinding.LogLiftHomotopy`.
Clamping to the closed domain extends the input continuously and without zeros.
TauCeti's continuous-log theorem on the whole ambient space then supplies the lift.
-/

namespace RiemannDynamics

private theorem continuous_log_lift_univ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E → ℂ} (hu_cont : Continuous u) (hu_ne : ∀ x, u x ≠ 0) :
    ∃ L : E → ℂ, Continuous L ∧ ∀ x, Complex.exp (L x) = u x := by
  letI : ContractibleSpace ↥(Set.univ : Set E) :=
    (convex_univ : Convex ℝ (Set.univ : Set E)).contractibleSpace ⟨0, Set.mem_univ _⟩
  have hsc : IsSimplyConnected (Set.univ : Set E) :=
    SimplyConnectedSpace.ofContractible _
  letI : LocallyPathConnectedSpace E :=
    LocallyPathConnectedSpace.of_bases (fun x : E => Metric.nhds_basis_ball (x := x))
      (fun _ _ hr => Metric.isPathConnected_ball hr)
  obtain ⟨L, hL_cont, hL_exp⟩ := TauCeti.hasContinuousLogOn_iff.mp
    (hsc.hasContinuousLogOn isOpen_univ hu_cont.continuousOn fun x _ => hu_ne x)
  exact ⟨L, continuousOn_univ.mp hL_cont, fun x => hL_exp x (Set.mem_univ x)⟩

/-- A continuous nonvanishing function on a closed real interval has a globally continuous
logarithmic lift that agrees under exponentiation at every point of the interval. -/
theorem continuous_log_lift_of_continuous_ne_zero_Icc
    {a b : ℝ} (hab : a ≤ b) (u : ℝ → ℂ)
    (hu_cont : ContinuousOn u (Set.Icc a b))
    (hu_ne : ∀ t ∈ Set.Icc a b, u t ≠ 0) :
    ∃ L : ℝ → ℂ, Continuous L ∧
      ∀ t ∈ Set.Icc a b, Complex.exp (L t) = u t := by
  let clamp : ℝ → ℝ := fun t => (Set.projIcc a b hab t : ℝ)
  have hclamp : Continuous clamp := continuous_subtypeVal.comp continuous_projIcc
  have hmem (t : ℝ) : clamp t ∈ Set.Icc a b := (Set.projIcc a b hab t).property
  obtain ⟨L, hL_cont, hL_exp⟩ :=
    continuous_log_lift_univ (hu_cont.comp_continuous hclamp hmem) (fun t => hu_ne _ (hmem t))
  refine ⟨L, hL_cont, ?_⟩
  intro t ht
  rw [hL_exp t]
  change u (Set.projIcc a b hab t) = u t
  rw [Set.projIcc_of_mem hab ht]

/-- A continuous nonvanishing function on a closed real rectangle has a globally jointly
continuous logarithmic lift. Each coordinate projection also works on a degenerate interval. -/
theorem continuous_log_lift_param_of_continuous_ne_zero
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (u : ℝ → ℝ → ℂ)
    (hu_cont : ContinuousOn (Function.uncurry u) (Set.Icc a b ×ˢ Set.Icc c d))
    (hu_ne : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc c d, u s t ≠ 0) :
    ∃ L : ℝ → ℝ → ℂ, Continuous (Function.uncurry L) ∧
      ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc c d, Complex.exp (L s t) = u s t := by
  let clamp : ℝ × ℝ → ℝ × ℝ := fun p => (Set.projIcc a b hab p.1, Set.projIcc c d hcd p.2)
  have hs : Continuous (fun s => (Set.projIcc a b hab s : ℝ)) :=
    continuous_subtypeVal.comp continuous_projIcc
  have ht : Continuous (fun t => (Set.projIcc c d hcd t : ℝ)) :=
    continuous_subtypeVal.comp continuous_projIcc
  have hclamp : Continuous clamp := (hs.comp continuous_fst).prodMk (ht.comp continuous_snd)
  have hmem (p : ℝ × ℝ) : clamp p ∈ Set.Icc a b ×ˢ Set.Icc c d :=
    Set.mk_mem_prod (Set.projIcc a b hab p.1).property (Set.projIcc c d hcd p.2).property
  obtain ⟨L, hL_cont, hL_exp⟩ :=
    continuous_log_lift_univ (hu_cont.comp_continuous hclamp hmem) fun p => by
      have hp := Set.mem_prod.mp (hmem p)
      exact hu_ne _ hp.1 _ hp.2
  refine ⟨fun s t => L (s, t), hL_cont, ?_⟩
  intro s hs_mem t ht_mem
  rw [hL_exp (s, t)]
  change u (Set.projIcc a b hab s) (Set.projIcc c d hcd t) = u s t
  rw [Set.projIcc_of_mem hab hs_mem, Set.projIcc_of_mem hcd ht_mem]

end RiemannDynamics
