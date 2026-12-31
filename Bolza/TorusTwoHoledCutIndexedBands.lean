/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutIndexedCore
import all Bolza.PaperSkeleton.BersDraft.CutTopologyBandClosure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Instances.AddCircle.Real

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledCutIndexedBands

open Set Topology PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft.CutTopologyCuffCylinder (Radial)
open PaperSkeleton.BersDraft.CutTopologyTruncation (signedRadius)
open PaperSkeleton.BersDraft.CutTopologyBandClosure (closure_radial_band)
open TorusTwoHoledCutIndexedCore

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X}

def ambientChart (A : Collars c) (i : Fin n) (u : Radial × UnitAddCircle) : X.carrier :=
  (A.chart i u).val

theorem ambientChart_openEmbedding (A : Collars c) (i : Fin n) :
    IsOpenEmbedding (ambientChart A i) :=
  (A.openTube i).isOpenEmbedding_subtypeVal.comp (A.chart i).isOpenEmbedding

def removedBand (A : Collars c) (i : Fin n) : Set X.carrier :=
  ambientChart A i '' {u | |u.1.val| < 1}

theorem removedBand_open (A : Collars c) (i : Fin n) : IsOpen (removedBand A i) :=
  (ambientChart_openEmbedding A i).isOpenMap _ (isOpen_lt
    (continuous_subtypeVal.comp continuous_fst).abs continuous_const)

theorem core_closed (A : Collars c) : IsClosed (truncatedCore A) := by
  change IsClosed ((⋃ i, removedBand A i)ᶜ)
  exact (isOpen_iUnion (removedBand_open A)).isClosed_compl

def bandAt (A : Collars c) (a : ℝ) (i : Fin n) : Set X.carrier :=
  ambientChart A i '' {u | |u.1.val| ≤ a}

def clearAt (A : Collars c) (a : ℝ) : Set X.carrier := (⋃ i, bandAt A a i)ᶜ

private def embedRadius {a : ℝ} (ha : a < 2) (r : Icc (-a) a) : Radial :=
  ⟨r.val, ⟨by linarith [r.property.1], r.property.2.trans_lt ha⟩⟩

theorem bandAt_compact (A : Collars c) {a : ℝ} (ha : a < 2) (i : Fin n) :
    IsCompact (bandAt A a i) := by
  letI compactInterval : CompactSpace (Icc (-a) a) := isCompact_iff_compactSpace.mp isCompact_Icc
  let f : Icc (-a) a × UnitAddCircle → Radial × UnitAddCircle :=
    fun u => (embedRadius ha u.1, u.2)
  have hc : Continuous (embedRadius ha) := continuous_subtypeVal.subtype_mk _
  have hf : Continuous f := (hc.comp continuous_fst).prodMk continuous_snd
  have hrange : range f = {u : Radial × UnitAddCircle | |u.1.val| ≤ a} := by
    ext u
    constructor
    · rintro ⟨v, rfl⟩
      exact abs_le.mpr v.1.property
    · intro hu
      exact ⟨(⟨u.1.val, abs_le.mp hu⟩, u.2), Prod.ext (Subtype.ext rfl) rfl⟩
  unfold bandAt
  rw [← hrange]
  exact (isCompact_range hf).image (ambientChart_openEmbedding A i).continuous

theorem clearAt_open (A : Collars c) {a : ℝ} (ha : a < 2) : IsOpen (clearAt A a) :=
  (isClosed_iUnion_of_finite fun i => (bandAt_compact A ha i).isClosed).isOpen_compl

theorem clearAt_antitone (A : Collars c) : Antitone (clearAt A) := by
  intro a b hab x hx
  change x ∉ ⋃ i, bandAt A a i
  intro he
  obtain ⟨i, u, hu, rfl⟩ := mem_iUnion.mp he
  change |u.1.val| ≤ a at hu
  exact hx (mem_iUnion.mpr ⟨i, u, hu.trans hab, rfl⟩)

theorem chart_mem_clearAt_iff (A : Collars c) (a : ℝ) (i : Fin n)
    (u : Radial × UnitAddCircle) : ambientChart A i u ∈ clearAt A a ↔ a < |u.1.val| := by
  change ambientChart A i u ∉ (⋃ j, bandAt A a j) ↔ a < |u.1.val|
  constructor
  · intro h
    apply lt_of_not_ge
    intro hu
    exact h (mem_iUnion.mpr ⟨i, u, hu, rfl⟩)
  · intro h hu
    obtain ⟨j, v, hv, he⟩ := mem_iUnion.mp hu
    by_cases hij : i = j
    · subst j
      have he' : ambientChart A i v = ambientChart A i u := he
      have hp := (ambientChart_openEmbedding A i).injective he'
      subst v
      exact (not_le_of_gt h) hv
    · have hi : ambientChart A i u ∈ A.tube i := (A.chart i u).property
      have hj : ambientChart A i u ∈ A.tube j := he ▸ (A.chart j v).property
      exact Set.disjoint_left.mp (A.disjointTube hij) hi hj

private theorem zeroBand_eq_cuff (A : Collars c) (i : Fin n) :
    bandAt A 0 i = range (c i).path := by
  rw [← A.centerTrace i]
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨u, hu, rfl⟩
    change |u.1.val| ≤ (0 : ℝ) at hu
    have hr : u.1 = PaperSkeleton.BersDraft.CutTopologyCuffCylinder.center :=
      Subtype.ext (abs_eq_zero.mp (le_antisymm hu (abs_nonneg _)))
    exact ⟨u.2, congrArg (ambientChart A i) (Prod.ext hr.symm rfl)⟩
  · rintro _ ⟨θ, rfl⟩
    refine ⟨(PaperSkeleton.BersDraft.CutTopologyCuffCylinder.center, θ), ?_, rfl⟩
    change |(0 : ℝ)| ≤ 0
    exact (abs_zero : |(0 : ℝ)| = 0).le

theorem clearAt_zero (A : Collars c) :
    clearAt A 0 = (⋃ i, range (c i).path)ᶜ := by
  unfold clearAt
  rw [show (⋃ i, bandAt A 0 i) = ⋃ i, range (c i).path from iUnion_congr (zeroBand_eq_cuff A)]

theorem closure_removedBand (A : Collars c) (i : Fin n) :
    closure (removedBand A i) = bandAt A 1 i := by
  refine le_antisymm (closure_minimal ?_ (bandAt_compact A (by norm_num) i).isClosed) ?_
  · apply image_mono
    intro u hu
    change |u.1.val| < (1 : ℝ) at hu
    exact hu.le
  · change ambientChart A i '' _ ⊆ closure (ambientChart A i '' _)
    rw [← closure_radial_band]
    exact image_closure_subset_closure_image (ambientChart_openEmbedding A i).continuous

theorem clearAt_one (A : Collars c) : clearAt A 1 = interior (truncatedCore A) := by
  change clearAt A 1 = interior ((⋃ i, removedBand A i)ᶜ)
  rw [interior_compl, closure_iUnion_of_finite, clearAt]
  simp only [closure_removedBand]

theorem core_subset_clearAt_zero (A : Collars c) : truncatedCore A ⊆ clearAt A 0 := by
  intro x hx
  change x ∉ ⋃ i, bandAt A 0 i
  change x ∉ ⋃ i, removedBand A i at hx
  intro hband
  obtain ⟨i, u, hu, rfl⟩ := mem_iUnion.mp hband
  change |u.1.val| ≤ (0 : ℝ) at hu
  have hlt : |u.1.val| < (1 : ℝ) := hu.trans_lt zero_lt_one
  exact hx (mem_iUnion.mpr ⟨i, u, hlt, rfl⟩)

theorem sufficiently_far_mem_core (A : Collars c) (i : Fin n) (u : Radial × UnitAddCircle)
    (hu : 1 ≤ |u.1.val|) : ambientChart A i u ∈ truncatedCore A := by
  change ambientChart A i u ∉ ⋃ j, removedBand A j
  intro hx
  obtain ⟨j, v, hv, he⟩ := mem_iUnion.mp hx
  by_cases hij : i = j
  · subst j
    have he' : ambientChart A i v = ambientChart A i u := he
    exact (not_lt_of_ge hu) ((ambientChart_openEmbedding A i).injective he' ▸ hv)
  · have hi : ambientChart A i u ∈ A.tube i := (A.chart i u).property
    have hj : ambientChart A i u ∈ A.tube j := he ▸ (A.chart j v).property
    exact Set.disjoint_left.mp (A.disjointTube hij) hi hj

private theorem signedRadius_abs (b : Bool) : |(signedRadius b).val| = 1 := by
  cases b <;> norm_num [signedRadius]

theorem bank_subset_core (A : Collars c) (q : Fin n × Bool) :
    bank A q ⊆ truncatedCore A := by
  rintro _ ⟨θ, rfl⟩
  exact sufficiently_far_mem_core A q.1 (signedRadius q.2, θ) (signedRadius_abs q.2).ge

theorem core_frontier (A : Collars c) :
    frontier (truncatedCore A) = ⋃ q : Fin n × Bool, bank A q := by
  change frontier ((⋃ i, removedBand A i)ᶜ) = _
  rw [frontier_compl, frontier, (isOpen_iUnion (removedBand_open A)).interior_eq,
    closure_iUnion_of_finite]
  refine Set.Subset.antisymm ?_ ?_
  · rintro x ⟨hx, hnot⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    rw [closure_removedBand] at hi
    obtain ⟨u, hu, rfl⟩ := hi
    change |u.1.val| ≤ (1 : ℝ) at hu
    have he : |u.1.val| = 1 := le_antisymm hu (le_of_not_gt fun hlt =>
      hnot (mem_iUnion.mpr ⟨i, u, hlt, rfl⟩))
    have hr : ∃ b : Bool, u.1 = signedRadius b := by
      by_cases hs : 0 ≤ u.1.val
      · rw [abs_of_nonneg hs] at he
        exact ⟨true, Subtype.ext he⟩
      · rw [abs_of_neg (lt_of_not_ge hs), neg_eq_iff_eq_neg] at he
        exact ⟨false, Subtype.ext he⟩
    obtain ⟨b, hb⟩ := hr
    exact mem_iUnion.mpr ⟨(i, b), u.2, congrArg (ambientChart A i) (Prod.ext hb.symm rfl)⟩
  · intro x hx
    obtain ⟨q, hq⟩ := mem_iUnion.mp hx
    refine ⟨mem_iUnion.mpr ⟨q.1, ?_⟩, bank_subset_core A q hq⟩
    rw [closure_removedBand]
    obtain ⟨θ, rfl⟩ := hq
    exact ⟨(signedRadius q.2, θ), (signedRadius_abs q.2).le, rfl⟩

end Bolza.TorusTwoHoledCutIndexedBands
