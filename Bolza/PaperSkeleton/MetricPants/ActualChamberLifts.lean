/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.ActualChamberLiftsComplement
public import Bolza.PaperSkeleton.MetricPants.ActualChamberLiftsDisk
public import Bolza.PaperSkeleton.MetricPants.ActualChamberLiftsComponents
public import Bolza.PaperSkeleton.MetricPants.ActualChamberLiftsTopology

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.ActualChamberLifts

open Set Metric Topology Model Theta TauCeti
open MetricPants.ActualCollars MetricPants.EndComparison MetricPants.CutCollarLift
open MetricPants.CollarCompressionMap MetricPants.SeamLiftData MetricPants.ProjectedSeamDisjoint
open MetricPants.LabelledSeamWalk MetricPants.CompressedJordanWalks
open MetricPants.SignedCuffPeriodCut MetricPants.SignedCuffWalkArc
open MetricPants.PlanarCuffsChart MetricPants.PlanarCuffs MetricPants.PlanarCrosscutExhaustion.Domain
open MetricPants.LiftedSides MetricPants.CutPieceCover MetricPants.ActualLiftedSeamChambers
open MetricPants.SeamComplementCover MetricPants.SeamChamberOrbits
open MetricPants.ActualChamberLiftsComplement MetricPants.ActualChamberLiftsDisk
open MetricPants.ActualChamberLiftsComponents MetricPants.ActualChamberLiftsTopology
open scoped UpperHalfPlane

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {A : Collars D} {b : Bool} {z : ℍ}
variable {hz : X.val.projection z ∈ D.side b}

/-- The actual cut has two projected seam chambers. Every lift of either
chamber has injective closure projection. Both projections are realized. -/
theorem actual_chamber_lifts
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
    let P := piece X.val (D.side b) z
    ∃ a₀ a₁ : Bool,
      let J₀ := L ∪ (E 0 false ∪ (E 1 (!a₀) ∪ E 2 (!a₁)))
      let J₁ := L ∪ (E 0 true ∪ (E 1 a₀ ∪ E 2 a₁))
      let U₀ := inside J₀
      let U₁ := inside J₁
      let V₀ := F ⁻¹' U₀
      let V₁ := F ⁻¹' U₁
      IsJordanCurve J₀ ∧ IsJordanCurve J₁ ∧
      frontier U₀ = J₀ ∧ frontier U₁ = J₁ ∧
      Disjoint U₀ U₁ ∧ U₀ ∪ U₁ = W ∧
      (∀ w ∈ U₀, connectedComponentIn W w = U₀) ∧
      (∀ w ∈ U₁, connectedComponentIn W w = U₁) ∧
      closure U₀ ∩ closure U₁ = L ∧
      closure V₀ = F ⁻¹' closure U₀ ∧ closure V₁ = F ⁻¹' closure U₁ ∧
      Nonempty (closure V₀ ≃ₜ closedBall (0 : ℂ) 1) ∧
      Nonempty (closure V₁ ≃ₜ closedBall (0 : ℂ) 1) ∧
      Disjoint V₀ V₁ ∧
      (∃ u : closure P, u.val ∈ liftedCutDomain S ∧ projects D b z (chamber S u.val) = V₀) ∧
      (∃ u : closure P, u.val ∈ liftedCutDomain S ∧ projects D b z (chamber S u.val) = V₁) ∧
      (∀ (u : closure P), u.val ∈ liftedCutDomain S →
        (projects D b z (chamber S u.val) = V₀ ∨ projects D b z (chamber S u.val) = V₁) ∧
        IsCompact (closure (projects D b z (chamber S u.val))) ∧
        SimplyConnectedSpace (closure (projects D b z (chamber S u.val))) ∧
        LocallyPathConnectedSpace (closure (projects D b z (chamber S u.val))) ∧
        InjOn (cutProject X.val P) (Subtype.val ⁻¹' closure (chamber S u.val))) ∧
      (∀ v w : ℍ, v ∈ liftedCutDomain S →
        projects D b z (chamber S v) = projects D b z (chamber S w) →
        ∃ g : PieceStabilizer D b z, (g.val : ℍ ≃ᵢ ℍ) '' chamber S v = chamber S w) := by
  let F := cutToComplex T R hR e
  let W := interior (core A b e (halfWidth R)) \ ⋃ i, range (F ∘ projectedSegment (S i))
  have hF : IsEmbedding F := cutChart_embedding T R hR e
  have hW : F '' seamComplement S = W := chart_seamComplement T R hR e H S
  obtain ⟨a₀, a₁, hj₀, hj₁, hf₀, hf₁, hdisj, hUnion, hComp₀, hComp₁, hInter,
    hEq₀, hEq₁, hDisk₀, hDisk₁⟩ :=
    closure_chart_chamber q T R hR e S s t hst hts hStart hEnd hs ht he hd f H
  change _ = W at hUnion
  have hNon₀ := hj₀.isConnected_filledHull_sdiff.nonempty
  have hNon₁ := hj₁.isConnected_filledHull_sdiff.nonempty
  have hLift₀ := exists_projected_chart_chamber hF hW hNon₀
    (subset_union_left.trans hUnion.subset) hComp₀
  have hLift₁ := exists_projected_chart_chamber hF hW hNon₁
    (subset_union_right.trans hUnion.subset) hComp₁
  refine ⟨a₀, a₁, hj₀, hj₁, hf₀, hf₁, hdisj, hUnion, hComp₀, hComp₁, hInter,
    hEq₀, hEq₁, hDisk₀, hDisk₁, hdisj.preimage F, hLift₀, hLift₁, ?_, ?_⟩
  · intro u hu
    have hp : cutProject X.val _ u ∈ seamComplement S :=
      (cutProject_mem_seamComplement_iff S u).mpr hu
    have hpW : F (cutProject X.val _ u) ∈ W := hW ▸ mem_image_of_mem F hp
    rw [← hUnion] at hpW
    rcases hpW with hp₀ | hp₁
    · have hproj := projected_chamber_eq_chart_preimage hF hW u hu (hComp₀ _ hp₀)
      have hdisk : Nonempty (closure (projects D b z (chamber S u.val)) ≃ₜ closedBall (0 : ℂ) 1) := by
        rw [hproj]
        exact hDisk₀
      exact ⟨Or.inl hproj, lift_of_closedDisk S u hu hdisk.some⟩
    · have hproj := projected_chamber_eq_chart_preimage hF hW u hu (hComp₁ _ hp₁)
      have hdisk : Nonempty (closure (projects D b z (chamber S u.val)) ≃ₜ closedBall (0 : ℂ) 1) := by
        rw [hproj]
        exact hDisk₁
      exact ⟨Or.inr hproj, lift_of_closedDisk S u hu hdisk.some⟩
  · intro v w hv h
    exact chamber_orbit_of_equal_projection hv h

end Bolza.PaperSkeleton.MetricPants.ActualChamberLifts
