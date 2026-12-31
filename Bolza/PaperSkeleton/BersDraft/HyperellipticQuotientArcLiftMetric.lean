/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientBranchArc
public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientRegular

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientArcLiftMetric

open Model Hyperelliptic HyperellipticQuotientBasic HyperellipticQuotientMetric
open HyperellipticQuotientBranchArc HyperellipticQuotientOpen HyperellipticQuotientRegular
open Metric Set Topology

variable {X : GenusTwo}

/-- A continuous lift of a branch arc has the same local speed at
each regular parameter. -/
theorem branchArc_lift_local_speed (h : Hyperelliptic X) {u v : Space h}
    (a : BranchArc h u v) {p q : X.val.carrier} (F : Path p q)
    (hF : ∀ t : unitInterval, project h (F t) = a.path t)
    (t : unitInterval) (ht₀ : t ≠ 0) (ht₁ : t ≠ 1) :
    letI := intrinsicFiniteMetric X.val
    ∃ r > 0, ∀ s ∈ ball t r, ∀ w ∈ ball t r, dist (F s) (F w) = a.length * dist s w := by
  letI := intrinsicFiniteMetric X.val
  have hreg : h.ι (F t) ≠ F t := by
    intro he
    have hv := (project_mem_branch_values h (F t)).2 he
    rw [hF t, a.branch_iff t] at hv
    exact hv.elim ht₀ ht₁
  obtain ⟨R, hR, _, _, ⟨e, he⟩, _⟩ := exists_regular_sheets h (F t) hreg
  have hB : nativeBall X.val (F t) R ∈ 𝓝 (F t) :=
    (isOpen_nativeBall X.val (F t) R).mem_nhds (mem_ball_self hR)
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp
    (F.continuous.continuousAt.preimage_mem_nhds hB)
  obtain ⟨δ, hδ, hd⟩ := a.local_distance t
  refine ⟨min ε δ, lt_min hε hδ, fun s hs w hw => ?_⟩
  have hsub₁ : ball t (min ε δ) ⊆ ball t ε := ball_subset_ball (min_le_left _ _)
  have hsub₂ : ball t (min ε δ) ⊆ ball t δ := ball_subset_ball (min_le_right _ _)
  let x : nativeBall X.val (F t) R := ⟨F s, hb (hsub₁ hs)⟩
  let y : nativeBall X.val (F t) R := ⟨F w, hb (hsub₁ hw)⟩
  have hxy : dist ((e x).val) ((e y).val) = dist (F s) (F w) := e.dist_eq x y
  rw [he x, he y] at hxy
  change dist (project h (F s)) (project h (F w)) = _ at hxy
  rw [hF s, hF w] at hxy
  exact hxy.symm.trans (hd s (hsub₂ hs) w (hsub₂ hw))

end Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientArcLiftMetric
