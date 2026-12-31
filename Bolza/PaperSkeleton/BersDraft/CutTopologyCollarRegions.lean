/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutTopologyBandClosure
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Instances.AddCircle.Real

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutTopologyCollarRegions

open Set Topology Model Geodesics CutTopologyCuffCylinder CutTopologyTruncation
open CutTopologyBandClosure

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}

def bandAt (A : CuffCollars c) (a : ℝ) (i : Fin 3) : Set X.carrier :=
  ambientChart A i '' {u | |u.1.val| ≤ a}

def clearAt (A : CuffCollars c) (a : ℝ) : Set X.carrier := (⋃ i, bandAt A a i)ᶜ

private def embedRadius {a : ℝ} (ha : a < 2) (r : Icc (-a) a) : Radial :=
  ⟨r.val, ⟨by linarith [r.property.1], r.property.2.trans_lt ha⟩⟩

theorem bandAt_compact (A : CuffCollars c) {a : ℝ} (ha : a < 2) (i : Fin 3) :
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

theorem clearAt_open (A : CuffCollars c) {a : ℝ} (ha : a < 2) : IsOpen (clearAt A a) :=
  (isClosed_iUnion_of_finite fun i => (bandAt_compact A ha i).isClosed).isOpen_compl

theorem clearAt_antitone (A : CuffCollars c) : Antitone (clearAt A) := by
  intro a b hab x hx
  change x ∉ ⋃ i, bandAt A a i
  intro he
  obtain ⟨i, u, hu, rfl⟩ := mem_iUnion.mp he
  change |u.1.val| ≤ a at hu
  exact hx (mem_iUnion.mpr ⟨i, u, hu.trans hab, rfl⟩)

theorem chart_mem_clearAt_iff (A : CuffCollars c) (a : ℝ) (i : Fin 3)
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

private theorem zeroBand_eq_cuff (A : CuffCollars c) (i : Fin 3) :
    bandAt A 0 i = range (c i).path := by
  rw [← A.coreTrace i]
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨u, hu, rfl⟩
    change |u.1.val| ≤ (0 : ℝ) at hu
    have hr : u.1 = CutTopologyCuffCylinder.center :=
      Subtype.ext (abs_eq_zero.mp (le_antisymm hu (abs_nonneg _)))
    exact ⟨u.2, congrArg (ambientChart A i) (Prod.ext hr.symm rfl)⟩
  · rintro _ ⟨θ, rfl⟩
    refine ⟨(CutTopologyCuffCylinder.center, θ), ?_, rfl⟩
    change |(0 : ℝ)| ≤ 0
    exact (abs_zero : |(0 : ℝ)| = 0).le

theorem clearAt_zero (A : CuffCollars c) :
    clearAt A 0 = (⋃ i, range (c i).path)ᶜ := by
  unfold clearAt
  rw [show (⋃ i, bandAt A 0 i) = ⋃ i, range (c i).path from iUnion_congr (zeroBand_eq_cuff A)]

theorem clearAt_one (A : CuffCollars c) : clearAt A 1 = interior (truncatedCore A) := by
  rw [truncatedCore, interior_compl, closure_iUnion_of_finite, clearAt]
  simp only [closure_removedBand, closedBand, bandAt]

end Bolza.PaperSkeleton.BersDraft.CutTopologyCollarRegions
