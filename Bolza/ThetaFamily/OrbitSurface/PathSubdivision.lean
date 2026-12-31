/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.AtlasMetric.ChainTransition

@[expose] public section

namespace Bolza.ThetaFamily.OrbitSurface.PathSubdivision

open scoped unitInterval
open Set Metric

/-- A local constant bound on speed on a covering by open intervals
bounds the distance of the endpoints. -/
theorem dist_endpoints_le {Y : Type*} [PseudoMetricSpace Y]
    (f : unitInterval → Y) (L : ℝ)
    (hlocal : ∀ t, ∃ U : Set unitInterval, IsOpen U ∧ t ∈ U ∧
      ∀ s ∈ U, ∀ u ∈ U, dist (f s) (f u) ≤ L * |(s : ℝ) - u|) :
    dist (f 0) (f 1) ≤ L := by
  choose U hU ht hbound using hlocal
  have hcover : (univ : Set unitInterval) ⊆ ⋃ t, U t :=
    fun t _ => mem_iUnion.mpr ⟨t, ht t⟩
  obtain ⟨p, hp₀, hp, ⟨n, hn⟩, hsub⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval (c := U) hU hcover
  have hstep (k : ℕ) : dist (f (p k)) (f (p (k + 1))) ≤
      L * ((p (k + 1) : ℝ) - p k) := by
    obtain ⟨i, hi⟩ := hsub k
    have hle := hp (Nat.le_succ k)
    have hdiff : 0 ≤ (p (k + 1) : ℝ) - p k := sub_nonneg.mpr hle
    have h := hbound i _ (hi ⟨le_rfl, hle⟩) _ (hi ⟨hle, le_rfl⟩)
    rwa [abs_sub_comm, abs_of_nonneg hdiff] at h
  have hsum (k : ℕ) : dist (f (p 0)) (f (p k)) ≤ L * ((p k : ℝ) - p 0) := by
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        _ ≤ dist (f (p 0)) (f (p k)) + dist (f (p k)) (f (p (k + 1))) :=
          dist_triangle _ _ _
        _ ≤ L * ((p k : ℝ) - p 0) + L * ((p (k + 1) : ℝ) - p k) :=
          add_le_add ih (hstep k)
        _ = _ := by ring
  simpa [hp₀, hn n le_rfl] using hsum n

end Bolza.ThetaFamily.OrbitSurface.PathSubdivision
