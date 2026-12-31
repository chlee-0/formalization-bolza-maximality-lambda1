/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.ActualPlanarSeamsCuffs
public import Bolza.PaperSkeleton.MetricPants.ActualPlanarSeamsGeometry
public import Bolza.PaperSkeleton.MetricPants.ActualPlanarSeamsRelabel
public import Bolza.PaperSkeleton.MetricPants.ActualPlanarSeamsAssemble
public import Bolza.PaperSkeleton.MetricPants.PlanarCrosscutExhaustion

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.ActualPlanarSeams

open Set Topology Model Theta TauCeti
open MetricPants.ActualCollars MetricPants.EndComparison MetricPants.CutCollarLift
open MetricPants.CollarCompressionMap MetricPants.SeamLiftData MetricPants.ProjectedSeamDisjoint
open MetricPants.LabelledSeamWalk MetricPants.CompressedJordanWalks
open MetricPants.SignedCuffPeriodCut MetricPants.SignedCuffWalkArc
open MetricPants.PlanarCuffsChart MetricPants.PlanarCuffs
open MetricPants.ActualPlanarSeamsBase MetricPants.ActualPlanarSeamsCuffs
open MetricPants.ActualPlanarSeamsGeometry MetricPants.ActualPlanarSeamsRelabel
open MetricPants.ActualPlanarSeamsAssemble MetricPants.PlanarCrosscutExhaustion
open MetricPants.PlanarCrosscutExhaustion.Domain MetricPants.PlanarCrosscutExhaustion.Inputs
open scoped UpperHalfPlane

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {A : Collars D} {b : Bool} {z : ℍ}
variable {hz : X.val.projection z ∈ D.side b}

/-- The signed cuff curves, two arcs on each cuff, and three proper seams
in the compressed chart of the actual cut. The curve at index zero is
the outer cuff selected by the planar end correspondence. -/
theorem exists_actualPlanarPantSeams
    (q : Fin 3 ≃ Adjacent A b) (T : ∀ c : Adjacent A b, InwardLift hz c)
    (R : Width) (hR : R.val < A.width) (e : D.side b ≃ₜ interior pantsRegion)
    (S : Fin 3 → SeamLift A b z) (s t : Fin 3 → ℝ)
    (hst : ∀ i, s i < t i) (hts : ∀ i, t i < s i + 1)
    (_hStart : ∀ i, cuffLabel hz (S i).startAxis = q i)
    (_hEnd : ∀ i, cuffLabel hz (S i).endAxis = q (i + 1))
    (hs : ∀ i, boundaryAt (T (q i)) (s i) = incoming S i)
    (ht : ∀ i, boundaryAt (T (q i)) (t i) = outgoing S i)
    (he : ∀ i, IsEmbedding (projectedSegment (S i)))
    (hd : Pairwise (fun i j => Disjoint (range (projectedSegment (S i)))
      (range (projectedSegment (S j)))))
    (f : Adjacent A b ≃ Fin 3) (H : PlanarCuffRegions T R hR e f) :
    let F := cutToComplex T R hR e
    let k := f.symm.trans q.symm
    ∃ P : PlanarPantSeams,
      Realizes P (fun i => range (cuffParam T R hR e (f.symm i)))
        (interior (core A b e (halfWidth R)))
        (fun i => {F (incoming S (k i)), F (outgoing S (k i))})
        (fun i bit => range (F ∘ cuffWalkArc (T (q (k i))) (s (k i)) (t (k i)) bit))
        (fun i => range (F ∘ projectedSegment (S i))) := by
  let F := cutToComplex T R hR e
  let k : Equiv.Perm (Fin 3) := f.symm.trans q.symm
  let C (i : Fin 3) := range (cuffParam T R hR e (f.symm i))
  let U := interior (core A b e (halfWidth R))
  let B : Cycle (fun i => range (cuffParam T R hR e (q i))) U :=
    ⟨F ∘ incoming S, F ∘ outgoing S,
      fun i => chartCuff T R hR e (q i) (hst i) (hts i) (hs i) (ht i),
      fun i => chartSeam T R hR e H S i (he i),
      chartFeet_ne T R hR e S hd, chartSeams_disjoint T R hR e S hd⟩
  have hC (i : Fin 3) : range (cuffParam T R hR e (q (k i))) = C i := by
    change range (cuffParam T R hR e (q (q.symm (f.symm i)))) = C i
    rw [q.apply_symm_apply]
  obtain ⟨O, σ, hf, hc, hp⟩ := relabel_cycle B k hC
  have hU : U = pantInterior (C 0) (C 1) (C 2) := (pantInterior_eq_core T R hR e H).symm
  have h₁ : filledHull (C 1) ⊆ inside (C 0) := by
    rw [show inside (C 0) = interior (cuffHull T R hR e f 0) from inside_outer T R hR e H]
    exact H.first_hole_inside
  have h₂ : filledHull (C 2) ⊆ inside (C 0) := by
    rw [show inside (C 0) = interior (cuffHull T R hR e f 0) from inside_outer T R hR e H]
    exact H.second_hole_inside
  exact ⟨toPant O hU h₁ h₂ H.holes_disjoint,
    realizes_toPant O hU h₁ h₂ H.holes_disjoint σ hf (fun i bit => (hc i bit).trans
      (chartCuff_range T R hR e (q (k i)) (hst (k i)) (hts (k i)) (hs (k i)) (ht (k i)) bit))
      (fun i => (hp i).trans (chartSeam_range T R hR e H S (σ i) (he (σ i))))⟩

/-- Two complementary actual boundary walks bound the chambers of
the compressed core after removing the three actual seams. -/
theorem actual_two_chambers
    (q : Fin 3 ≃ Adjacent A b) (T : ∀ c : Adjacent A b, InwardLift hz c)
    (R : Width) (hR : R.val < A.width) (e : D.side b ≃ₜ interior pantsRegion)
    (S : Fin 3 → SeamLift A b z) (s t : Fin 3 → ℝ)
    (hst : ∀ i, s i < t i) (hts : ∀ i, t i < s i + 1)
    (hStart : ∀ i, cuffLabel hz (S i).startAxis = q i)
    (hEnd : ∀ i, cuffLabel hz (S i).endAxis = q (i + 1))
    (hs : ∀ i, boundaryAt (T (q i)) (s i) = incoming S i)
    (ht : ∀ i, boundaryAt (T (q i)) (t i) = outgoing S i)
    (he : ∀ i, IsEmbedding (projectedSegment (S i)))
    (hd : Pairwise (fun i j => Disjoint (range (projectedSegment (S i)))
      (range (projectedSegment (S j)))))
    (f : Adjacent A b ≃ Fin 3) (H : PlanarCuffRegions T R hR e f) :
    let F := cutToComplex T R hR e
    let k := f.symm.trans q.symm
    let L := ⋃ i, range (F ∘ projectedSegment (S i))
    let E := fun (i : Fin 3) (bit : Bool) =>
      range (F ∘ cuffWalkArc (T (q (k i))) (s (k i)) (t (k i)) bit)
    let W := interior (core A b e (halfWidth R)) \ L
    ∃ a b : Bool,
      let J₀ := L ∪ (E 0 false ∪ (E 1 (!a) ∪ E 2 (!b)))
      let J₁ := L ∪ (E 0 true ∪ (E 1 a ∪ E 2 b))
      let U₀ := inside J₀
      let U₁ := inside J₁
      IsJordanCurve J₀ ∧ IsJordanCurve J₁ ∧
      frontier U₀ = J₀ ∧ frontier U₁ = J₁ ∧
      Disjoint U₀ U₁ ∧ U₀ ∪ U₁ = W ∧
      (∀ z ∈ U₀, connectedComponentIn W z = U₀) ∧
      (∀ z ∈ U₁, connectedComponentIn W z = U₁) ∧
      closure U₀ ∩ closure U₁ = L := by
  obtain ⟨P, hP⟩ :=
    exists_actualPlanarPantSeams q T R hR e S s t hst hts hStart hEnd hs ht he hd f H
  simpa only [hP.walk_eq, hP.interior_eq, hP.seam_trace] using two_chambers_exhaust P

end Bolza.PaperSkeleton.MetricPants.ActualPlanarSeams
