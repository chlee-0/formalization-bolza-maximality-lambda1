/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.ActualChamberLiftsRange
public import Bolza.PaperSkeleton.MetricPants.ActualPlanarSeams
import TauCeti.Analysis.Complex.Conformal.Jordan.Approach

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.ActualChamberLiftsDisk

open Set Metric Topology Model Theta TauCeti
open MetricPants.ActualCollars MetricPants.EndComparison MetricPants.CutCollarLift
open MetricPants.CollarCompressionMap MetricPants.SeamLiftData MetricPants.ProjectedSeamDisjoint
open MetricPants.LabelledSeamWalk MetricPants.CompressedJordanWalks
open MetricPants.SignedCuffPeriodCut MetricPants.SignedCuffWalkArc
open MetricPants.PlanarCuffsChart MetricPants.PlanarCuffs
open MetricPants.PlanarCrosscutExhaustion.Domain
open MetricPants.ActualChamberLiftsRange
open scoped UpperHalfPlane

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {A : Collars D} {b : Bool} {z : ℍ}
variable {hz : X.val.projection z ∈ D.side b}

private theorem closure_preimage_and_disk
    (T : ∀ c : Adjacent A b, InwardLift hz c) (R : Width) (hR : R.val < A.width)
    (e : D.side b ≃ₜ interior pantsRegion) {J : Set ℂ} (hJ : IsJordanCurve J)
    (hU : inside J ⊆ interior (core A b e (halfWidth R)))
    (hf : frontier (inside J) = J) :
    let F := cutToComplex T R hR e
    closure (F ⁻¹' inside J) = F ⁻¹' closure (inside J) ∧
      Nonempty (closure (F ⁻¹' inside J) ≃ₜ closedBall (0 : ℂ) 1) := by
  let F := cutToComplex T R hR e
  have hF : IsEmbedding F := cutChart_embedding T R hR e
  have hC : closure (inside J) ⊆ range F := by
    rw [range_cutToComplex T R hR e]
    exact closure_minimal (hU.trans interior_subset) (isClosed_chart_core T R hR e)
  have hEq : closure (F ⁻¹' inside J) = F ⁻¹' closure (inside J) := by
    rw [hF.closure_eq_preimage_closure_image, image_preimage_eq_of_subset (subset_closure.trans hC)]
  have hJ' : IsJordanCurve (frontier (inside J)) := hf.symm ▸ hJ
  obtain ⟨_, _, _, _, disk, _⟩ :=
    TauCeti.exists_homeomorph_closedBall_closure_of_isJordanCurve_frontier
      (inside_open hJ) hJ.isConnected_filledHull_sdiff (inside_bounded hJ) hJ'
  exact ⟨hEq, ⟨(Homeomorph.setCongr hEq).trans
    ((hF.homeomorphOfSubsetRange hC).trans disk.symm)⟩⟩

/-- The two closures selected by planar exhaustion pull back to closed
Jordan disks of the actual cut. -/
theorem closure_chart_chamber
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
      Nonempty (closure V₁ ≃ₜ closedBall (0 : ℂ) 1) := by
  obtain ⟨a₀, a₁, hj₀, hj₁, hf₀, hf₁, hdisj, hUnion, hComp₀, hComp₁, hInter⟩ :=
    ActualPlanarSeams.actual_two_chambers q T R hR e S s t hst hts hStart hEnd hs ht he hd f H
  have hSub := hUnion.subset.trans (sdiff_subset : _ ⊆ interior (core A b e (halfWidth R)))
  obtain ⟨hEq₀, hDisk₀⟩ :=
    closure_preimage_and_disk T R hR e hj₀ (subset_union_left.trans hSub) hf₀
  obtain ⟨hEq₁, hDisk₁⟩ :=
    closure_preimage_and_disk T R hR e hj₁ (subset_union_right.trans hSub) hf₁
  exact ⟨a₀, a₁, hj₀, hj₁, hf₀, hf₁, hdisj, hUnion, hComp₀, hComp₁, hInter,
    hEq₀, hEq₁, hDisk₀, hDisk₁⟩

end Bolza.PaperSkeleton.MetricPants.ActualChamberLiftsDisk
