/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.ActualPlanarSeamsBase
public import Bolza.PaperSkeleton.MetricPants.PlanarCuffsIncidence
public import Bolza.PaperSkeleton.MetricPants.CompressedJordanWalks

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.ActualPlanarSeamsGeometry

open Set Topology Model Theta TauCeti
open MetricPants.ActualCollars MetricPants.ActualEnds MetricPants.EndComparison
open MetricPants.CutCollarLift MetricPants.CollarCompressionMap MetricPants.PlanarEnds
open MetricPants.SeamLiftData MetricPants.ProjectedSeamDisjoint MetricPants.LabelledSeamWalk
open MetricPants.PlanarCoreCompression MetricPants.CompressedJordanWalks
open MetricPants.PlanarCuffs MetricPants.PlanarCuffsChart MetricPants.PlanarCuffsIncidence
open MetricPants.PlanarCuffsAttached MetricPants.PlanarCuffsAttachedFrontier
open MetricPants.ActualPlanarSeamsBase
open MetricPants.PlanarCrosscutExhaustion.Domain MetricPants.PlanarCrosscutExhaustion.Inputs
open scoped UpperHalfPlane

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {A : Collars D} {b : Bool} {z : ℍ}
variable {hz : X.val.projection z ∈ D.side b}

variable (T : ∀ c : Adjacent A b, InwardLift hz c) (R : Width)
variable (hR : R.val < A.width) (e : D.side b ≃ₜ interior pantsRegion)
variable {f : Adjacent A b ≃ Fin 3}

theorem inside_outer (H : PlanarCuffRegions T R hR e f) :
    inside (range (cuffParam T R hR e (f.symm 0))) = interior (cuffHull T R hR e f 0) := by
  classical
  let K := cuffHull T R hR e f 0
  change K \ range (cuffParam T R hR e (f.symm 0)) = interior K
  rw [← H.frontier_hull 0, show frontier (cuffHull T R hR e f 0) = K \ interior K by
    rw [frontier, (H.closed_hull 0).closure_eq]]
  exact Subset.antisymm (fun _ hp => by
    by_contra hn
    exact hp.2 ⟨hp.1, hn⟩) (fun _ hp => ⟨interior_subset hp, fun h => h.2 hp⟩)

theorem pantInterior_eq_core (H : PlanarCuffRegions T R hR e f) :
    pantInterior (range (cuffParam T R hR e (f.symm 0)))
      (range (cuffParam T R hR e (f.symm 1))) (range (cuffParam T R hR e (f.symm 2))) =
        interior (core A b e (halfWidth R)) := by
  rw [pantInterior, inside_outer T R hR e H, H.interior_core] <;> rfl

theorem open_seam_mem_core (H : PlanarCuffRegions T R hR e f) (S : SeamLift A b z) {u : unitInterval}
    (hu : u ∈ Ioo 0 1) :
    cutToComplex T R hR e (projectedSegment S u) ∈ interior (core A b e (halfWidth R)) := by
  let p := projectedSegment S u
  let w := cutChart T R hR e p
  let V := attachedTail e (halfWidth R) f
  have hcore : core A b e (halfWidth R) = (⋃ i, V i)ᶜ :=
    core_eq_compl_iUnion_attachedTail e _ f
  have hw : w ∈ core A b e (halfWidth R) :=
    ⟨(planarCompression T R hR e p).val, (planarCompression T R hR e p).property, rfl⟩
  have hout (i : Fin 3) : w ∉ V i := by
    rw [hcore] at hw
    exact fun hi => hw (mem_iUnion.mpr ⟨i, hi⟩)
  have hm (i : Fin 3) : Matches (pullback planarEnds e) (actualEnds A b) i (f.symm i) := by
    simpa only [f.apply_symm_apply] using (H.ends_match (f.symm i)).2
  have hfront (i : Fin 3) : w ∉ frontier (V i) := by
    rw [frontier_attachedTail T R hR e f hm i, ← H.frontier_hull i]
    intro h
    rcases (compressed_seam_mem_frontier_iff T R hR e H S u i).mp h with h₀ | h₁
    · exact (ne_of_gt hu.1) h₀.1
    · exact (ne_of_lt hu.2) h₁.1
  have hcl (i : Fin 3) : w ∉ closure (V i) :=
    fun hi => hfront i ⟨hi, fun h => hout i (interior_subset h)⟩
  change w ∈ interior (core A b e (halfWidth R))
  rw [hcore, interior_compl, iUnion_three, closure_union (s := V 0) (t := V 1 ∪ V 2),
    closure_union (s := V 1) (t := V 2)]
  rintro (h | h | h)
  · exact hcl 0 h
  · exact hcl 1 h
  · exact hcl 2 h

def chartSeam (H : PlanarCuffRegions T R hR e f) (S : Fin 3 → SeamLift A b z)
    (i : Fin 3) (he : IsEmbedding (projectedSegment (S i))) :
    Seam (interior (core A b e (halfWidth R)))
      (cutToComplex T R hR e (outgoing S i)) (cutToComplex T R hR e (incoming S (i + 1))) := by
  let F := cutToComplex T R hR e
  have hF : IsEmbedding F := cutChart_embedding T R hR e
  let p : Path (F (outgoing S i)) (F (incoming S (i + 1))) :=
    ⟨⟨F ∘ projectedSegment (S i), hF.continuous.comp he.continuous⟩, rfl,
      by simp only [Function.comp_apply, incoming, add_sub_cancel_right]⟩
  refine ⟨p, hF.injective.comp he.injective, ?_⟩
  rintro _ ⟨⟨u, rfl⟩, h⟩
  rcases parameter_cases u with rfl | rfl | hu
  · exact (h (Or.inl p.source)).elim
  · exact (h (Or.inr p.target)).elim
  · exact open_seam_mem_core T R hR e H (S i) hu

theorem chartSeam_range (H : PlanarCuffRegions T R hR e f) (S : Fin 3 → SeamLift A b z) (i : Fin 3)
    (he : IsEmbedding (projectedSegment (S i))) :
    range (chartSeam T R hR e H S i he).path =
      range (cutToComplex T R hR e ∘ projectedSegment (S i)) := rfl

theorem chartSeams_disjoint (S : Fin 3 → SeamLift A b z)
    (hd : Pairwise (fun i j => Disjoint (range (projectedSegment (S i)))
      (range (projectedSegment (S j))))) :
    Pairwise (fun i j => Disjoint (range (cutToComplex T R hR e ∘ projectedSegment (S i)))
      (range (cutToComplex T R hR e ∘ projectedSegment (S j)))) := by
  have hF : Function.Injective (cutToComplex T R hR e) := (cutChart_embedding T R hR e).injective
  intro i j hij
  apply disjoint_left.mpr
  rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
  exact disjoint_left.mp (hd hij) (mem_range_self u) ⟨v, hF hv⟩

theorem chartFeet_ne (S : Fin 3 → SeamLift A b z)
    (hd : Pairwise (fun i j => Disjoint (range (projectedSegment (S i)))
      (range (projectedSegment (S j))))) (i : Fin 3) :
    cutToComplex T R hR e (incoming S i) ≠ cutToComplex T R hR e (outgoing S i) := by
  intro h
  exact disjoint_left.mp (chartSeams_disjoint T R hR e S hd (prev_ne i))
    (mem_range_self 1) ⟨0, h.symm⟩

end Bolza.PaperSkeleton.MetricPants.ActualPlanarSeamsGeometry
