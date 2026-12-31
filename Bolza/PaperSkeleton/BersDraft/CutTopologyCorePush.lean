/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutTopologyPushSegment
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutTopologyCorePush

open Set Topology Model Geodesics CutTopologyCuffCylinder CutTopologyTruncation
open CutTopologyCoreCharts CutTopologyCollarRegions CutTopologyRadialPush CutTopologyPushSegment

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}

private def tubePush (A : CuffCollars c) (i : Fin 3) (x : A.tube i) : X.carrier :=
  let u := (A.chart i).symm x
  ambientChart A i (pushRadius u.1, u.2)

private theorem tubePush_continuous (A : CuffCollars c) (i : Fin 3) : Continuous (tubePush A i) :=
  (ambientChart_openEmbedding A i).continuous.comp
    (((pushRadius_continuous.comp continuous_fst).prodMk continuous_snd).comp
      (A.chart i).symm.continuous)

private theorem chart_symm_val (A : CuffCollars c) (i : Fin 3) (x : A.tube i) :
    ambientChart A i ((A.chart i).symm x) = x.val :=
  congrArg (fun y : A.tube i => y.val) ((A.chart i).apply_symm_apply x)

/-- Push a point of the core inward within its cuff tube, with the exterior fixed. -/
@[no_expose] def corePush (A : CuffCollars c) (x : truncatedCore A) : X.carrier := by
  classical
  exact if h : ∃ i, x.val ∈ A.tube i then
    tubePush A h.choose ⟨x.val, h.choose_spec⟩ else x.val

private theorem corePush_on_tube (A : CuffCollars c) (x : truncatedCore A) (i : Fin 3)
    (hi : x.val ∈ A.tube i) : corePush A x = tubePush A i ⟨x.val, hi⟩ := by
  have h : ∃ j, x.val ∈ A.tube j := ⟨i, hi⟩
  rw [corePush, dif_pos h]
  have hj : h.choose = i := by
    by_contra hne
    exact Set.disjoint_left.mp (A.disjointTube hne) h.choose_spec hi
  have he (j : Fin 3) (hj' : x.val ∈ A.tube j) (hji : j = i) :
      tubePush A j ⟨x.val, hj'⟩ = tubePush A i ⟨x.val, hi⟩ := by
    subst j
    rfl
  exact he _ _ hj

private theorem corePush_off_tubes (A : CuffCollars c) (x : truncatedCore A)
    (hx : ¬ ∃ i, x.val ∈ A.tube i) : corePush A x = x.val := by
  rw [corePush, dif_neg hx]

private theorem corePush_fixed_exterior (A : CuffCollars c) (x : truncatedCore A)
    (hx : x.val ∈ clearAt A (3 / 2)) : corePush A x = x.val := by
  by_cases h : ∃ i, x.val ∈ A.tube i
  · obtain ⟨i, hi⟩ := h
    let u := (A.chart i).symm ⟨x.val, hi⟩
    have he : ambientChart A i u = x.val := chart_symm_val A i ⟨x.val, hi⟩
    have hu : (3 / 2 : ℝ) < |u.1.val| := (chart_mem_clearAt_iff A _ i u).mp (he.symm ▸ hx)
    rw [corePush_on_tube A x i hi]
    change ambientChart A i (pushRadius u.1, u.2) = x.val
    rw [pushRadius_fixed u.1 hu.le]
    exact he
  · exact corePush_off_tubes A x h

theorem corePush_mem_interior (A : CuffCollars c) (x : truncatedCore A) :
    corePush A x ∈ interior (truncatedCore A) := by
  rw [← clearAt_one A]
  by_cases h : ∃ i, x.val ∈ A.tube i
  · obtain ⟨i, hi⟩ := h
    let u := (A.chart i).symm ⟨x.val, hi⟩
    have he : ambientChart A i u = x.val := chart_symm_val A i ⟨x.val, hi⟩
    have hu : 1 ≤ |u.1.val| := (chart_inCore_iff A i u).mp (he.symm ▸ x.property)
    rw [corePush_on_tube A x i hi]
    change ambientChart A i (pushRadius u.1, u.2) ∈ clearAt A 1
    exact (chart_mem_clearAt_iff A 1 i _).mpr (push_interior hu)
  · rw [corePush_off_tubes A x h]
    change x.val ∉ ⋃ i, bandAt A 1 i
    intro hx
    obtain ⟨i, u, _, he⟩ := mem_iUnion.mp hx
    exact h ⟨i, he ▸ (A.chart i u).property⟩

theorem corePush_continuous (A : CuffCollars c) : Continuous (corePush A) := by
  let patches : Option (Fin 3) → Set (truncatedCore A) := fun k =>
    (Subtype.val : truncatedCore A → X.carrier) ⁻¹'
      (match k with | none => clearAt A (3 / 2) | some i => A.tube i)
  have hopen (k : Option (Fin 3)) : IsOpen (patches k) := by
    cases k with
    | none => exact (clearAt_open A (by norm_num : (3 / 2 : ℝ) < 2)).preimage continuous_subtypeVal
    | some i => exact (A.openTube i).preimage continuous_subtypeVal
  have hcover : (⋃ k, patches k) = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hx : ∃ i, x.val ∈ A.tube i
    · obtain ⟨i, hi⟩ := hx
      exact mem_iUnion.mpr ⟨some i, hi⟩
    · refine mem_iUnion.mpr ⟨none, ?_⟩
      change x.val ∉ ⋃ i, bandAt A (3 / 2) i
      intro h
      obtain ⟨i, u, _, he⟩ := mem_iUnion.mp h
      exact hx ⟨i, he ▸ (A.chart i u).property⟩
  apply continuous_of_continuousOn_iUnion_of_isOpen _ hopen hcover
  intro k
  cases k with
  | none =>
      exact continuous_subtypeVal.continuousOn.congr (fun x hx => corePush_fixed_exterior A x hx)
  | some i =>
      apply continuousOn_iff_continuous_restrict.mpr
      let incl (p : patches (some i)) : A.tube i := ⟨p.val.val, p.property⟩
      have hc : Continuous incl := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
      exact ((tubePush_continuous A i).comp hc).congr
        (fun p => (corePush_on_tube A p.val i p.property).symm)

theorem exists_corePushSegment (A : CuffCollars c) (x : truncatedCore A) :
    ∃ S : Set X.carrier, IsConnected S ∧ x.val ∈ S ∧ corePush A x ∈ S ∧
      S ⊆ truncatedCore A ∧ (x.val ∈ interior (truncatedCore A) → S ⊆ interior (truncatedCore A)) := by
  by_cases h : ∃ i, x.val ∈ A.tube i
  · obtain ⟨i, hi⟩ := h
    let u := (A.chart i).symm ⟨x.val, hi⟩
    have he : ambientChart A i u = x.val := chart_symm_val A i ⟨x.val, hi⟩
    have hu : 1 ≤ |u.1.val| := (chart_inCore_iff A i u).mp (he.symm ▸ x.property)
    obtain ⟨S, hS, hstart, hend, hcore, hint⟩ := exists_radialPushSegment A i u hu
    refine ⟨S, hS, he ▸ hstart, ?_, hcore, ?_⟩
    · rw [corePush_on_tube A x i hi]
      exact hend
    · intro hx
      rw [← clearAt_one A, ← he] at hx
      exact hint ((chart_mem_clearAt_iff A 1 i u).mp hx)
  · refine ⟨{x.val}, isConnected_singleton, mem_singleton _, ?_,
      singleton_subset_iff.mpr x.property, fun hx => singleton_subset_iff.mpr hx⟩
    simpa only [corePush_off_tubes A x h] using (mem_singleton x.val : x.val ∈ ({x.val} : Set X.carrier))

end Bolza.PaperSkeleton.BersDraft.CutTopologyCorePush
