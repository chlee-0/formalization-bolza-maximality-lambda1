/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientCuffAxis
public import Bolza.PaperSkeleton.Straightening.CrosscutLift
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientWindingSlideCrossings

open Set Model Geodesics ClosedGeodesics ClosedGeodesicsLoops
open HyperellipticQuotientCuffAxis Bolza.ThinBalancedCut.CuffGeometry
open Straightening.Simplicity
open scoped Topology UpperHalfPlane

variable {X : GenusTwo}

private theorem crossingParameter (γ : SimpleGeodesic X.val) {p : X.val.carrier}
    (hp : p ∈ range γ.path) :
    ∃ t ∈ Ico (0 : ℝ) 1, γ.periodicExtension t = p := by
  rw [← range_periodic_cuff γ, periodic_range_eq_image_Ico _ γ.periodic 0] at hp
  obtain ⟨t, ht, he⟩ := hp
  exact ⟨t, by simpa only [zero_add] using ht, he⟩

/-- Exactly two geometric crossings give two ordered phases and their
integer translates. The open intervals between consecutive phases avoid
the separator. -/
theorem exists_ordered_crossing_parameters (ξ γ : SimpleGeodesic X.val)
    (htwo : (range γ.path ∩ range ξ.path).ncard = 2) :
    ∃ s t : ℝ, 0 ≤ s ∧ s < t ∧ t < 1 ∧
      ∀ u : ℝ, γ.periodicExtension u ∈ range ξ.path ↔
        (∃ k : ℤ, u = s + (k : ℝ)) ∨ ∃ k : ℤ, u = t + (k : ℝ) := by
  obtain ⟨p, q, hpq, he⟩ := Set.ncard_eq_two.mp htwo
  have hp : p ∈ range γ.path ∩ range ξ.path := he.symm ▸ mem_insert p ({q} : Set X.val.carrier)
  have hq : q ∈ range γ.path ∩ range ξ.path :=
    he.symm ▸ mem_insert_of_mem p (mem_singleton q)
  obtain ⟨s, hs, hsp⟩ := crossingParameter γ hp.1
  obtain ⟨t, ht, htq⟩ := crossingParameter γ hq.1
  have hcases (u : ℝ) : γ.periodicExtension u ∈ range ξ.path ↔
      (∃ k : ℤ, u = s + (k : ℝ)) ∨ ∃ k : ℤ, u = t + (k : ℝ) := by
    constructor
    · intro hu
      have hc : γ.periodicExtension u ∈ range γ.path ∩ range ξ.path :=
        ⟨range_periodic_cuff γ ▸ mem_range_self u, hu⟩
      rw [he, mem_insert_iff, mem_singleton_iff] at hc
      rcases hc with hc | hc
      · exact Or.inl ((cuff_eq_iff_integer γ s u).mp (hsp.trans hc.symm))
      · exact Or.inr ((cuff_eq_iff_integer γ t u).mp (htq.trans hc.symm))
    · intro hu
      rcases hu with hu | hu
      · rw [← (cuff_eq_iff_integer γ s u).mpr hu, hsp]
        exact hp.2
      · rw [← (cuff_eq_iff_integer γ t u).mpr hu, htq]
        exact hq.2
  have hst : s ≠ t := fun h => hpq (hsp.symm.trans ((congrArg γ.periodicExtension h).trans htq))
  rcases lt_or_gt_of_ne hst with h | h
  · exact ⟨s, t, hs.1, h, ht.2, hcases⟩
  · exact ⟨t, s, ht.1, h, hs.2, fun u => (hcases u).trans or_comm⟩

private theorem between_periods_impossible {a u : ℝ} (h₁ : a < u) (h₂ : u < a + 1) :
    ¬ ∃ k : ℤ, u = a + (k : ℝ) := by
  rintro ⟨k, rfl⟩
  have hpos : (0 : ℝ) < (k : ℝ) := by linarith only [h₁]
  have hlt : (k : ℝ) < 1 := by linarith only [h₂]
  have hpos' : 0 < k := by exact_mod_cast hpos
  have hlt' : k < 1 := by exact_mod_cast hlt
  omega

theorem crossing_arcs_avoid_separator (ξ γ : SimpleGeodesic X.val) {s t : ℝ}
    (hst : s < t) (hts : t < s + 1)
    (hphase : ∀ u : ℝ, γ.periodicExtension u ∈ range ξ.path ↔
      (∃ k : ℤ, u = s + (k : ℝ)) ∨ ∃ k : ℤ, u = t + (k : ℝ)) :
    ∀ u ∈ Ioo s t ∪ Ioo t (s + 1), γ.periodicExtension u ∉ range ξ.path := by
  intro u hu hm
  rcases hu with hu | hu
  · refine ((hphase u).mp hm).elim
      (between_periods_impossible hu.1 (hu.2.trans hts)) ?_
    rintro ⟨k, hk⟩
    have he : u + 1 = t + ((k + 1 : ℤ) : ℝ) := by
      rw [Int.cast_add, Int.cast_one, hk, add_assoc]
    exact between_periods_impossible (by linarith only [hts, hu.1] : t < u + 1)
      (by linarith only [hu.2] : u + 1 < t + 1) ⟨k + 1, he⟩
  · exact ((hphase u).mp hm).elim
      (between_periods_impossible (hst.trans hu.1) hu.2)
      (between_periods_impossible hu.1
        (hu.2.trans (show s + 1 < t + 1 by linarith only [hst])))

end Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientWindingSlideCrossings
