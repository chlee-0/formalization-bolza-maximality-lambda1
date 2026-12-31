/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientMetric
public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientLocalVariation
public import Mathlib.Topology.Path

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientBranchArc

open Model Hyperelliptic HyperellipticQuotientBasic HyperellipticQuotientMetric
open HyperellipticQuotientLocalVariation
open Metric Set
open scoped ENNReal

variable {X : GenusTwo}

/-- An embedded constant-speed geodesic arc with branch endpoints and
regular interior. The distance condition is local on the parameter interval,
including its one-sided neighborhoods at the endpoints. -/
structure BranchArc (h : Hyperelliptic X) (u v : Space h) where
  path : Path u v
  length : ℝ
  positive : 0 < length
  injective : Function.Injective path
  branch_iff : ∀ t : unitInterval, path t ∈ project h '' fixedPoints h ↔ t = 0 ∨ t = 1
  local_distance : ∀ t : unitInterval, ∃ r > 0, ∀ s ∈ ball t r, ∀ w ∈ ball t r,
    dist (path s) (path w) = length * dist s w

theorem branchArc_variation {h : Hyperelliptic X} {u v : Space h} (a : BranchArc h u v) :
    eVariationOn a.path univ = ENNReal.ofReal a.length :=
  variation_eq_of_local_speed a.path a.length a.positive a.local_distance

theorem branchArc_endpoints_ne {h : Hyperelliptic X} {u v : Space h} (a : BranchArc h u v) :
    u ≠ v := by
  intro he
  have h01 := a.injective (a.path.source.trans (he.trans a.path.target.symm))
  have hc : (0 : ℝ) = 1 := congrArg (fun t : unitInterval => (t : ℝ)) h01
  exact zero_ne_one hc

theorem project_mem_branch_values (h : Hyperelliptic X) (x : X.val.carrier) :
    project h x ∈ project h '' fixedPoints h ↔ x ∈ fixedPoints h := by
  constructor
  · rintro ⟨p, hp, he⟩
    have hp' : h.ι p = p := hp
    have hx : x = p := ((project_eq h p x).1 he).elim id (fun e => e.trans hp')
    rwa [hx]
  · exact fun hx => mem_image_of_mem (project h) hx

end Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientBranchArc
