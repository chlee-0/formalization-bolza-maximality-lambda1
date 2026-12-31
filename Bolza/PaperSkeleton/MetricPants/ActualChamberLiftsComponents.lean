/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.SeamChamberOrbits
public import Mathlib.Analysis.Complex.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.ActualChamberLiftsComponents

open Set Topology Model Theta
open MetricPants.ActualCollars MetricPants.LiftedSides MetricPants.CutPieceCover
open MetricPants.SeamLiftData MetricPants.ActualLiftedSeamChambers
open MetricPants.SeamComplementCover MetricPants.SeamChamberOrbits
open scoped UpperHalfPlane

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {A : Collars D} {b : Bool} {z : ℍ}
variable {S : Fin 3 → SeamLift A b z} {F : BaseCut D b z → ℂ} {U W : Set ℂ}

theorem projected_chamber_eq_chart_preimage (hF : IsEmbedding F) (hW : F '' seamComplement S = W)
    (u : closure (piece X.val (D.side b) z)) (hu : u.val ∈ liftedCutDomain S)
    (hU : connectedComponentIn W (F (cutProject X.val _ u)) = U) :
    projects D b z (chamber S u.val) = F ⁻¹' U := by
  let p := cutProject X.val (piece X.val (D.side b) z) u
  have hp : p ∈ seamComplement S := (cutProject_mem_seamComplement_iff S u).mpr hu
  have hpre : F ⁻¹' W = seamComplement S := by
    rw [← hW, preimage_image_eq _ hF.injective]
  have hUW : U ⊆ W := by
    rw [← hU]
    exact connectedComponentIn_subset W (F p)
  have hWr : W ⊆ range F := by
    rw [← hW]
    exact image_subset_range _ _
  rw [projected_chamber_eq_component S u hu]
  change connectedComponentIn (seamComplement S) p = F ⁻¹' U
  refine Subset.antisymm ?_ ?_
  · have himage : F '' connectedComponentIn (seamComplement S) p ⊆ U := by
      rw [← hU, ← hW]
      exact hF.continuous.continuousOn.image_connectedComponentIn_subset hp
    exact image_subset_iff.mp himage
  · have hconn : IsPreconnected (F ⁻¹' U) := by
      apply hF.isInducing.isPreconnected_image.mp
      rw [image_preimage_eq_of_subset (hUW.trans hWr), ← hU]
      exact isPreconnected_connectedComponentIn
    have hmem : p ∈ F ⁻¹' U := by
      change F p ∈ U
      rw [← hU]
      exact mem_connectedComponentIn (hW ▸ mem_image_of_mem F hp)
    refine hconn.subset_connectedComponentIn hmem ?_
    rw [← hpre]
    exact preimage_mono hUW

theorem exists_projected_chart_chamber (hF : IsEmbedding F) (hW : F '' seamComplement S = W)
    (hUn : U.Nonempty) (hUW : U ⊆ W) (hU : ∀ w ∈ U, connectedComponentIn W w = U) :
    ∃ u : closure (piece X.val (D.side b) z), u.val ∈ liftedCutDomain S ∧
      projects D b z (chamber S u.val) = F ⁻¹' U := by
  obtain ⟨w, hw⟩ := hUn
  have hwW : w ∈ F '' seamComplement S := hW.symm ▸ hUW hw
  obtain ⟨p, hp, rfl⟩ := hwW
  obtain ⟨u, rfl⟩ := cutProject_surjective X.val (piece X.val (D.side b) z) p
  have hu := (cutProject_mem_seamComplement_iff S u).mp hp
  exact ⟨u, hu, projected_chamber_eq_chart_preimage hF hW u hu (hU _ hw)⟩

theorem chamber_orbit_of_equal_projection {v w : ℍ} (hv : v ∈ liftedCutDomain S)
    (h : projects D b z (chamber S v) = projects D b z (chamber S w)) :
    ∃ k : PieceStabilizer D b z, (k.val : ℍ ≃ᵢ ℍ) '' chamber S v = chamber S w := by
  let u : closure (piece X.val (D.side b) z) := ⟨v, subset_closure hv.1⟩
  have hp : cutProject X.val _ u ∈ projects D b z (chamber S v) :=
    ⟨u, mem_connectedComponentIn hv, rfl⟩
  exact chamber_orbit_of_projected_intersection S hv ⟨_, hp, h ▸ hp⟩

end Bolza.PaperSkeleton.MetricPants.ActualChamberLiftsComponents
