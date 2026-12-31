/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutTopologyTruncation
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Connected.LocallyConnected

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutTopologyCoreCharts

open Set Topology Model Geodesics CutTopologyCuffCylinder CutTopologyTruncation

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}

theorem chart_inCore_iff (A : CuffCollars c) (i : Fin 3) (u : Radial × UnitAddCircle) :
    ambientChart A i u ∈ truncatedCore A ↔ 1 ≤ |u.1.val| := by
  change ambientChart A i u ∉ (⋃ j, removedBand A j) ↔ 1 ≤ |u.1.val|
  constructor
  · intro h
    apply le_of_not_gt
    intro hu
    exact h (mem_iUnion.mpr ⟨i, u, hu, rfl⟩)
  · intro h hu
    obtain ⟨j, v, hv, he⟩ := mem_iUnion.mp hu
    by_cases hij : i = j
    · subst j
      have he' : ambientChart A i v = ambientChart A i u := he
      have hp := (ambientChart_openEmbedding A i).injective he'
      subst v
      exact (not_lt_of_ge h) hv
    · have hi : ambientChart A i u ∈ A.tube i := (A.chart i u).property
      have hj : ambientChart A i u ∈ A.tube j := he ▸ (A.chart j v).property
      exact Set.disjoint_left.mp (A.disjointTube hij) hi hj

def signedInterval (b : Bool) : Set ℝ :=
  if b then Ico 1 2 else Ioc (-2) (-1)

private def toRadial (b : Bool) (r : signedInterval b) : Radial :=
  ⟨r.val, by
    have hr := r.property
    cases b
    · change -2 < r.val ∧ r.val ≤ -1 at hr
      exact ⟨hr.1, by linarith only [hr.2]⟩
    · change 1 ≤ r.val ∧ r.val < 2 at hr
      exact ⟨by linarith only [hr.1], hr.2⟩⟩

private theorem toRadial_embedding (b : Bool) : IsEmbedding (toRadial b) :=
  (IsEmbedding.of_comp_iff (g := (Subtype.val : Radial → ℝ)) IsEmbedding.subtypeVal).mp
    IsEmbedding.subtypeVal

private def signCondition (b : Bool) (r : ℝ) : Prop := if b then 0 < r else r < 0

private theorem interval_sign_and_abs (b : Bool) (r : signedInterval b) :
    signCondition b r.val ∧ 1 ≤ |r.val| := by
  have hr := r.property
  cases b
  · change -2 < r.val ∧ r.val ≤ -1 at hr
    have hneg : r.val < 0 := by linarith only [hr.2]
    exact ⟨hneg, by rw [abs_of_neg hneg]; linarith only [hr.2]⟩
  · change 1 ≤ r.val ∧ r.val < 2 at hr
    have hpos : 0 < r.val := by linarith only [hr.1]
    refine ⟨hpos, ?_⟩
    rw [abs_of_pos hpos]
    exact hr.1

private theorem mem_signedInterval (b : Bool) (s : Radial)
    (hs : signCondition b s.val) (ha : 1 ≤ |s.val|) : s.val ∈ signedInterval b := by
  cases b
  · change s.val < 0 at hs
    rw [abs_of_neg hs] at ha
    exact ⟨s.property.1, by linarith only [ha]⟩
  · change 0 < s.val at hs
    rw [abs_of_pos hs] at ha
    exact ⟨ha, s.property.2⟩

@[no_expose] def signedChart (A : CuffCollars c) (i : Fin 3) (b : Bool)
    (p : signedInterval b × UnitAddCircle) : truncatedCore A :=
  ⟨ambientChart A i (toRadial b p.1, p.2),
    (chart_inCore_iff A i _).mpr (interval_sign_and_abs b p.1).2⟩

theorem signedChart_at_boundary (A : CuffCollars c) (i : Fin 3) (b : Bool)
    (r : signedInterval b) (θ : UnitAddCircle) (hr : r.val = (signedRadius b).val) :
    (signedChart A i b (r, θ)).val = boundaryMap A (i, b) θ := by
  change ambientChart A i (toRadial b r, θ) = ambientChart A i (signedRadius b, θ)
  exact congrArg (ambientChart A i) (Prod.ext (Subtype.ext hr) rfl)

private theorem signedChart_range (A : CuffCollars c) (i : Fin 3) (b : Bool) :
    range (signedChart A i b) = (Subtype.val : truncatedCore A → X.carrier) ⁻¹'
      (ambientChart A i '' {u | signCondition b u.1.val}) := by
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨(toRadial b p.1, p.2), (interval_sign_and_abs b p.1).1, rfl⟩
  · rintro ⟨u, hu, he⟩
    have hm : ambientChart A i u ∈ truncatedCore A := he.symm ▸ x.property
    let r : signedInterval b := ⟨u.1.val, mem_signedInterval b u.1 hu ((chart_inCore_iff A i u).mp hm)⟩
    refine ⟨(r, u.2), Subtype.ext ?_⟩
    change ambientChart A i (toRadial b r, u.2) = x.val
    exact (congrArg (ambientChart A i) (Prod.ext (Subtype.ext rfl) rfl)).trans he

theorem signedChart_openEmbedding (A : CuffCollars c) (i : Fin 3) (b : Bool) :
    IsOpenEmbedding (signedChart A i b) := by
  refine ⟨(IsEmbedding.of_comp_iff (g := (Subtype.val : truncatedCore A → X.carrier))
    IsEmbedding.subtypeVal).mp ?_, ?_⟩
  · exact (ambientChart_openEmbedding A i).isEmbedding.comp
      ((toRadial_embedding b).prodMap IsEmbedding.id)
  · rw [signedChart_range]
    apply IsOpen.preimage continuous_subtypeVal
    apply (ambientChart_openEmbedding A i).isOpenMap
    cases b
    · exact isOpen_lt (continuous_subtypeVal.comp continuous_fst) continuous_const
    · exact isOpen_lt continuous_const (continuous_subtypeVal.comp continuous_fst)

end Bolza.PaperSkeleton.BersDraft.CutTopologyCoreCharts
