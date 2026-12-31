/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientCuffBranchArc
public import Bolza.PaperSkeleton.BersDraft.Incidence

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientLemmaU

open Model Geodesics Theta Hyperelliptic HyperellipticQuotientBasic
open HyperellipticQuotientBranchArc HyperellipticQuotientCuffBranchArc
open MetricPants.ActualCollars Incidence Set

variable {X : GenusTwo}

/-- Uniqueness of the hyperelliptic involution beside a common
invariant separating geodesic, as an explicit input. -/
def LemmaU (X : GenusTwo) : Prop :=
  ∀ (h k : Hyperelliptic X) (ξ : SimpleGeodesic X.val),
    (¬ IsPreconnected (range ξ.path)ᶜ) →
    h.ι '' range ξ.path = range ξ.path →
    k.ι '' range ξ.path = range ξ.path →
    h.ι = k.ι

/-- The labelled cut input for comparison with the one-mixed-cuff
involution. It retains the actual supplied traces. -/
def OneMixedTraceCut (c : Fin 3 → SimpleGeodesic X.val) (j : Fin 3) : Prop :=
  ∃ (D : PantsDecomposition X ⟨fun i => (c i).length, fun i => (c i).positive⟩)
    (A : Collars D), (∀ i, Mixed A i ↔ i = j) ∧ ∀ i, range (D.curves i).path = range (c i).path

/-- The two nonmixed cuffs project to branch arcs of half length. -/
def SideCuffArcs (h : Hyperelliptic X) (c : Fin 3 → SimpleGeodesic X.val) (j : Fin 3) : Prop :=
  ∀ i, i ≠ j → ∃ (u v : Space h) (a : BranchArc h u v),
    range a.path = project h '' range (c i).path ∧ (c i).length = 2 * a.length

/-- Interpret the model involution's fixed-point counts as quotient
geometry for its three actual cuffs. -/
theorem cuff_quotient_of_model_counts (h : Hyperelliptic X)
    (c : Fin 3 → SimpleGeodesic X.val) (j : Fin 3)
    (hzero : {p ∈ range (c j).path | h.ι p = p}.ncard = 0)
    (hpair : ∀ i, i ≠ j → {p ∈ range (c i).path | h.ι p = p}.ncard = 2) :
    Disjoint (fixedPoints h) (range (c j).path) ∧ SideCuffArcs h c j := by
  have hfinite (i : Fin 3) : (fixedPoints h ∩ range (c i).path).Finite :=
    (fixedPoints_finite h).subset inter_subset_left
  have hcount (i : Fin 3) :
      {p ∈ range (c i).path | h.ι p = p} = fixedPoints h ∩ range (c i).path := by
    ext p
    change (p ∈ range (c i).path ∧ h.ι p = p) ↔ (h.ι p = p ∧ p ∈ range (c i).path)
    exact and_comm
  constructor
  · rw [hcount j] at hzero
    exact Set.disjoint_iff_inter_eq_empty.mpr ((Set.ncard_eq_zero (hfinite j)).1 hzero)
  · intro i hi
    have hn := hpair i hi
    rw [hcount i] at hn
    have hfixed := Set.nonempty_of_ncard_ne_zero (s := fixedPoints h ∩ range (c i).path)
      (by rw [hn]; exact Nat.succ_ne_zero 1)
    obtain ⟨u, v, a, htrace, _, hl⟩ := branchArc_of_fixed_cuff h (c i) hfixed
    exact ⟨u, v, a, htrace, hl⟩

/-- Use Lemma U to transfer invariance and the fixed-point counts to the
given involution on the same surface. -/
theorem compare_cuff_involutions (h k : Hyperelliptic X) (hU : LemmaU X)
    (c : Fin 3 → SimpleGeodesic X.val) (j : Fin 3)
    (hsep : ¬ IsPreconnected (range (c j).path)ᶜ)
    (hh : h.ι '' range (c j).path = range (c j).path)
    (hk : ∀ i, k.ι '' range (c i).path = range (c i).path)
    (hzero : {p ∈ range (c j).path | k.ι p = p}.ncard = 0)
    (hpair : ∀ i, i ≠ j → {p ∈ range (c i).path | k.ι p = p}.ncard = 2) :
    (∀ i, h.ι '' range (c i).path = range (c i).path) ∧
      Disjoint (fixedPoints h) (range (c j).path) ∧ SideCuffArcs h c j := by
  have he := hU h k (c j) hsep hh (hk j)
  exact ⟨(by simpa only [he] using hk), cuff_quotient_of_model_counts h c j
    (by simpa only [he] using hzero) (by simpa only [he] using hpair)⟩

end Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientLemmaU
