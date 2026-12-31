/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.AtlasMetric.Chain

@[expose] public section
noncomputable section

namespace Bolza.ThetaFamily.AtlasMetric.ChainTransition

open scoped UpperHalfPlane MatrixGroups unitInterval
open Filter Set Topology
open ThetaFamily.MobiusAtlas
open ThetaFamily.AtlasMetric.Chain
open ThinPartUniformizingAction (nativeSL2)

universe u v
variable {X : Type u} [TopologicalSpace X] {A : MobiusAtlas.{u, v} X}
variable {x y : X}

/-- The pullbacks of the neighborhoods of one Möbius transition give an open cover
of the parameter interval. The finite subdivision telescopes the parameter increments. -/
theorem link_chart_dist_le (L : Link A x y) (i : A.ι)
    (hL : ∀ s, L.path s ∈ A.dom i) :
    dist (A.chart i x) (A.chart i y) ≤ L.cost := by
  let V : SL(2, ℝ) → Set unitInterval := fun a =>
    interior {s | A.chart i (L.path s) = nativeSL2 a (A.chart L.index (L.path s))}
  have hc : (univ : Set unitInterval) ⊆ ⋃ a, V a := by
    intro s _
    obtain ⟨a, ha⟩ := A.compat L.index i (L.path s) (L.mem_dom s) (hL s)
    refine mem_iUnion.mpr ⟨a, mem_interior_iff_mem_nhds.mpr ?_⟩
    exact L.path.continuous.continuousAt.eventually ha
  obtain ⟨t, h0, ht, ⟨n, hn⟩, hsub⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval (c := V) (fun _ => isOpen_interior) hc
  let f : unitInterval → ℍ := fun s => A.chart i (L.path s)
  have hstep (k : ℕ) : dist (f (t k)) (f (t (k + 1))) =
      L.cost * ((t (k + 1) : ℝ) - t k) := by
    obtain ⟨a, ha⟩ := hsub k
    have hle : t k ≤ t (k + 1) := ht (Nat.le_succ k)
    have hnonneg : 0 ≤ (t (k + 1) : ℝ) - t k := sub_nonneg.mpr hle
    have hl := interior_subset (ha ⟨le_rfl, hle⟩)
    have hr := interior_subset (ha ⟨hle, le_rfl⟩)
    change f (t k) = nativeSL2 a (A.chart L.index (L.path (t k))) at hl
    change f (t (k + 1)) = nativeSL2 a (A.chart L.index (L.path (t (k + 1)))) at hr
    rw [hl, hr, (nativeSL2 a).dist_eq, L.dist_path, abs_sub_comm, abs_of_nonneg hnonneg, Link.cost]
  have hsum (k : ℕ) : dist (f (t 0)) (f (t k)) ≤ L.cost * ((t k : ℝ) - t 0) := by
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        _ ≤ dist (f (t 0)) (f (t k)) + dist (f (t k)) (f (t (k + 1))) := dist_triangle _ _ _
        _ ≤ L.cost * ((t k : ℝ) - t 0) + L.cost * ((t (k + 1) : ℝ) - t k) :=
          add_le_add ih (hstep k).le
        _ = _ := by ring
  simpa [h0, hn n le_rfl, f, L.path.source, L.path.target] using hsum n

theorem chain_chart_dist_le (c : Chain A x y) (i : A.ι)
    (hc : c.Stays (A.dom i)) : dist (A.chart i x) (A.chart i y) ≤ c.cost := by
  induction c with
  | nil => simp [Chain.cost]
  | cons L c ih =>
    change (∀ s, L.path s ∈ A.dom i) ∧ c.Stays (A.dom i) at hc
    exact (dist_triangle _ _ _).trans (add_le_add (link_chart_dist_le L i hc.1) (ih hc.2))

end Bolza.ThetaFamily.AtlasMetric.ChainTransition
