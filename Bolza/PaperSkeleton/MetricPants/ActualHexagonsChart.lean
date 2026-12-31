/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.ActualChamberLifts
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.ActualHexagonsChart

open Set Metric Topology Model Theta TauCeti HyperbolicPants.Gluing
open MetricPants.ActualCollars MetricPants.EndComparison MetricPants.CutCollarLift
open MetricPants.CollarCompressionMap MetricPants.SeamLiftData MetricPants.ProjectedSeamDisjoint
open MetricPants.LabelledSeamWalk MetricPants.AlternatingSixEdges
open MetricPants.SignedCuffWalkArc MetricPants.PlanarCuffsChart MetricPants.PlanarCuffs
open MetricPants.PlanarCrosscutExhaustion.Domain MetricPants.SeamComplementCover
open scoped UpperHalfPlane

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {A : Collars D} {b : Bool} {z : ℍ}
variable {hz : X.val.projection z ∈ D.side b}

def bits (d a c : Bool) (i : Fin 3) : Bool :=
  if i = 0 then d else if i = 1 then a else c

theorem bits_compl (d a c : Bool) (i : Fin 3) :
    bits (!d) (!a) (!c) i = !(bits d a c i) := by
  fin_cases i <;> rfl

variable (q : Fin 3 ≃ Adjacent A b) (T : ∀ c : Adjacent A b, InwardLift hz c)
variable (S : Fin 3 → SeamLift A b z) (s t : Fin 3 → ℝ) (f : Adjacent A b ≃ Fin 3)

def chartJordan (F : BaseCut D b z → ℂ) (d a c : Bool) : Set ℂ :=
  let k := f.symm.trans q.symm
  let E := fun (i : Fin 3) (bit : Bool) =>
    range (F ∘ cuffWalkArc (T (q (k i))) (s (k i)) (t (k i)) bit)
  (⋃ i, range (F ∘ projectedSegment (S i))) ∪ (E 0 d ∪ (E 1 a ∪ E 2 c))

def chartChamber (F : BaseCut D b z → ℂ) (d a c : Bool) : Set (BaseCut D b z) :=
  F ⁻¹' inside (chartJordan q T S s t f F d a c)

theorem mem_chartJordan_iff (F : BaseCut D b z → ℂ) (hF : Function.Injective F)
    (d a c : Bool) (x : BaseCut D b z) :
    F x ∈ chartJordan q T S s t f F d a c ↔
      ∃ j v, walkEdge q T S s t (fun i => bits d a c (f (q i))) j v = x := by
  let k := f.symm.trans q.symm
  let side := fun i => bits d a c (f (q i))
  let E := fun (i : Fin 3) => range (F ∘ cuffWalkArc (T (q (k i))) (s (k i)) (t (k i)) (bits d a c i))
  have hE : E 0 ∪ (E 1 ∪ E 2) = ⋃ i, E i := by
    ext y
    simp only [mem_union, mem_iUnion]
    exact ⟨fun h => h.elim (fun h => ⟨0, h⟩) (fun h => h.elim (fun h => ⟨1, h⟩) (fun h => ⟨2, h⟩)),
      fun ⟨i, hi⟩ => by fin_cases i <;> tauto⟩
  change F x ∈ (⋃ i, range (F ∘ projectedSegment (S i))) ∪ (E 0 ∪ (E 1 ∪ E 2)) ↔ _
  rw [hE]
  simp only [mem_union, mem_iUnion, mem_range]
  constructor
  · rintro (⟨i, v, h⟩ | ⟨i, v, h⟩)
    · have hp : projectedSegment (S i) v = x := hF h
      exact ⟨seamIndex i, v, by simpa only [walkEdge, alternate_seam] using hp⟩
    · have hi : f (q (k i)) = i := by simp [k]
      have hp : cuffWalkArc (T (q (k i))) (s (k i)) (t (k i)) (bits d a c i) v = x := hF h
      exact ⟨cuffIndex (k i), v, by simpa only [walkEdge, alternate_cuff, hi] using hp⟩
  · rintro ⟨j, v, h⟩
    rcases cuff_or_seam j with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · have hi : k (f (q i)) = i := by simp [k]
      let arc : Fin 3 → BaseCut D b z :=
        fun j => cuffWalkArc (T (q j)) (s j) (t j) (bits d a c (f (q i))) v
      have hp : arc i = x := by simpa only [walkEdge, alternate_cuff] using h
      exact Or.inr ⟨f (q i), v, congrArg F ((congrArg arc hi).trans hp)⟩
    · refine Or.inl ⟨i, v, congrArg F ?_⟩
      simpa only [walkEdge, alternate_seam] using h

theorem chartBoundary_membership (F : BaseCut D b z → ℂ) (hF : Function.Injective F)
    (d a c : Bool) (x : BaseCut D b z)
    (hcl : closure (chartChamber q T S s t f F d a c) =
      F ⁻¹' closure (inside (chartJordan q T S s t f F d a c)))
    (hf : frontier (inside (chartJordan q T S s t f F d a c)) = chartJordan q T S s t f F d a c)
    (hJ : IsJordanCurve (chartJordan q T S s t f F d a c)) :
    x ∈ closure (chartChamber q T S s t f F d a c) \ chartChamber q T S s t f F d a c ↔
      ∃ j v, walkEdge q T S s t (fun i => bits d a c (f (q i))) j v = x := by
  rw [hcl, chartChamber]
  change F x ∈ closure (inside _) \ inside _ ↔ _
  have hj : closure (inside (chartJordan q T S s t f F d a c)) \
      inside (chartJordan q T S s t f F d a c) = chartJordan q T S s t f F d a c := by
    calc
      _ = frontier (inside (chartJordan q T S s t f F d a c)) := by
        rw [frontier, (inside_open hJ).interior_eq]
      _ = _ := hf
  rw [hj]
  exact mem_chartJordan_iff q T S s t f F hF d a c x

end Bolza.PaperSkeleton.MetricPants.ActualHexagonsChart
