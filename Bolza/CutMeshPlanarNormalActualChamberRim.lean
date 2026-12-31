/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalBandWindowMatch
public import Bolza.CutMeshPlanarNormalSlotAngle
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalActualChamberRim

open Set Metric Topology Convexity
open ThinPartFermi (Plane)
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshEqualityPantsArcAttachment PaperSkeleton.BersDraft.CutMeshEqualityPantsDisk
open PaperSkeleton.BersDraft.CutMeshEqualityPantsEdgeInterval PaperSkeleton.BersDraft.CutMeshEqualityPantsForest
open PaperSkeleton.BersDraft.CutMeshEqualityPantsMarkedTransport PaperSkeleton.BersDraft.CutMeshEqualityPantsRoundRim
open PaperSkeleton.BersDraft.CutMeshEqualityPantsTreeMarks
open CutMeshPlanarNormalBandWindowMatch CutMeshPlanarNormalLevelWindow CutMeshPlanarNormalDiskChambers
open CutMeshPlanarNormalBridgeRim CutMeshPlanarNormalEndpoint CutMeshPlanarNormalForestWindows
open CutMeshPlanarNormalRim CutMeshPlanarNormalRimEndpoints CutMeshPlanarNormalMarkedCircle
open CutMeshPlanarNormalCircleChords CutMeshPlanarNormalSlotAngle

variable {Y : Type} [TopologicalSpace Y] {v e f b : ℕ}
variable {K : CWComplex (univ : Set Y)} {M : SurfaceMesh v e f b} {removed : Finset (Fin e)}

private theorem window_preimage_open (g : unitInterval ≃ₜ unitInterval)
    (h₀ : g 0 = 0) (h₁ : g 1 = 1) (s : QuarterWindow) {u : unitInterval}
    (h : g u = windowParameter s) : u ≠ 0 ∧ u ≠ 1 := by
  constructor
  · intro hu
    rw [hu, h₀] at h
    have he : (0 : ℝ) = s.val := congrArg Subtype.val h
    have hlo := s.property.1
    rw [← he] at hlo
    norm_num at hlo
  · intro hu
    rw [hu, h₁] at h
    have he : (1 : ℝ) = s.val := congrArg Subtype.val h
    have hhi := s.property.2
    rw [← he] at hhi
    norm_num at hhi

private theorem roundSlot_eq_cutSide (R : CellRealization K M) (E : TreeCut R removed ≃ₜ Disk)
    (hE : ∀ x : TreeCut R removed, (E x).val ∈ sphere (0 : Plane) 1 ↔ x ∈ retainedRim R removed)
    (p q : RetainedSlot M removed) (s t : EdgeDomain)
    (h : roundSlot R E hE p s = roundSlot R E hE q t) :
    cutSide R removed p.val s = cutSide R removed q.val t := by
  change roundPoint (rimCircle (rimSlot R E hE p s)) =
    roundPoint (rimCircle (rimSlot R E hE q t)) at h
  exact (rimSlot_eq_iff_cutSide_eq R E hE p q s t).mp
    (rimCircle.injective (roundPoint_injective h))

/-- Every round-rim point of a matched band belongs to an open original slot. -/
theorem exists_band_open_slot_parameter (R : CellRealization K M)
    (E : TreeCut R removed ≃ₜ Disk)
    (hE : ∀ x : TreeCut R removed, (E x).val ∈ sphere (0 : Plane) 1 ↔ x ∈ retainedRim R removed)
    (p q : RetainedSlot M removed) {r : ℝ} (B : BandWindowMatch R E hE p q r) {z : ℂ}
    (hz : z ∈ sphere (0 : ℂ) 1)
    (hzB : z ∈ closedBand (roundPoint (circleMidpoint R E hE p))
      (roundPoint (circleMidpoint R E hE q)) B.width) :
    ∃ (s : RetainedSlot M removed) (u : unitInterval), (s = p ∨ s = q) ∧
      u ≠ 0 ∧ u ≠ 1 ∧ roundSlot R E hE s (edgeInterval.symm u) = z := by
  have h : z ∈ range (roundSlot R E hE p ∘ edgeInterval.symm ∘ B.leftParam) ∪
      range (roundSlot R E hE q ∘ edgeInterval.symm ∘ B.rightParam) := by
    rw [B.trace_exact]
    exact ⟨hzB, hz⟩
  rcases h with ⟨t, ht⟩ | ⟨t, ht⟩
  · have hu := window_preimage_open B.leftMap B.left_zero B.left_one _ (B.left_match t)
    exact ⟨p, B.leftParam t, Or.inl rfl, hu.1, hu.2, ht⟩
  · have hu := window_preimage_open B.rightMap B.right_zero B.right_one _ (B.right_match t)
    exact ⟨q, B.rightParam t, Or.inr rfl, hu.1, hu.2, ht⟩

/-- Each genuine cut-rim junction lies outside every matched band. -/
theorem round_rimEnd_outside_bands (R : CellRealization K M)
    (E : TreeCut R removed ≃ₜ Disk)
    (hE : ∀ x : TreeCut R removed, (E x).val ∈ sphere (0 : Plane) 1 ↔ x ∈ retainedRim R removed)
    {ι : Type*} (p q : ι → RetainedSlot M removed) (r : ι → ℝ)
    (B : ∀ i, BandWindowMatch R E hE (p i) (q i) (r i)) (x : RimEnd M removed) :
    let m := roundPoint ∘ circleMidpoint R E hE
    roundSlot R E hE x.1 (StdSimplex.single x.2) ∈ closedBall (0 : ℂ) 1 \
      ⋃ i, closedBand (m (p i)) (m (q i)) (B i).width := by
  have hs := roundSlot_mem_sphere R E hE x.1 (StdSimplex.single x.2)
  refine ⟨sphere_subset_closedBall hs, fun h => ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.mp h
  obtain ⟨s, u, _, h₀, h₁, hu⟩ := exists_band_open_slot_parameter R E hE (p i) (q i) (B i) hs hi
  have he := roundSlot_eq_cutSide R E hE s x.1 _ _ hu
  obtain ⟨j, hj⟩ := slot_meeting_rim_end R x s (edgeInterval.symm u) he
  have huu := congrArg edgeInterval hj
  rw [edgeInterval.apply_symm_apply] at huu
  fin_cases j
  · exact h₀ (huu.trans edgeInterval_single_zero)
  · exact h₁ (huu.trans edgeInterval_single_one)

/-- A closed cuff slot lies wholly in one strict chamber, including its
two original endpoint occurrences. -/
theorem cuff_slot_in_one_chamber (R : CellRealization K M)
    (E : TreeCut R removed ≃ₜ Disk)
    (hE : ∀ x : TreeCut R removed, (E x).val ∈ sphere (0 : Plane) 1 ↔ x ∈ retainedRim R removed)
    {ι : Type*} (p q : ι → RetainedSlot M removed) (r : ι → ℝ)
    (B : ∀ i, BandWindowMatch R E hE (p i) (q i) (r i))
    (hp : ∀ i, slotLabel (p i) ∈ forestEdges M removed)
    (hq : ∀ i, slotLabel (q i) ∈ forestEdges M removed)
    (s : RetainedSlot M removed) (hs : slotLabel s ∈ M.boundaryEdges) :
    let m := roundPoint ∘ circleMidpoint R E hE
    ∃ c : ι → Bool, range (roundSlot R E hE s) ⊆
      strictChamber (m ∘ p) (m ∘ q) (fun i => (B i).width) c := by
  let m := roundPoint ∘ circleMidpoint R E hE
  let A := closedBall (0 : ℂ) 1 \ ⋃ i, closedBand (m (p i)) (m (q i)) (B i).width
  have hsub : range (roundSlot R E hE s) ⊆ A := by
    rintro z ⟨t, rfl⟩
    have h := roundSlot_mem_sphere R E hE s t
    refine ⟨sphere_subset_closedBall h, fun hz => ?_⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hz
    obtain ⟨w, u, hw, h₀, h₁, hu⟩ := exists_band_open_slot_parameter R E hE (p i) (q i) (B i) h hi
    have hEq := roundSlot_eq_cutSide R E hE w s (edgeInterval.symm u) t hu
    have he : w = s := Subtype.ext (cutSide_open_disjoint R w.property h₀ h₁ t hEq)
    have hforest : slotLabel w ∈ forestEdges M removed := by
      rcases hw with hwp | hwq
      · rw [hwp]
        exact hp i
      · rw [hwq]
        exact hq i
    rw [he] at hforest
    exact (mem_forestEdges.mp hforest).2 hs
  let F := roundSlot R E hE s ∘ edgeInterval.symm
  have hF : range F = range (roundSlot R E hE s) := by
    dsimp only [F]
    rw [range_comp, edgeInterval.symm.surjective.range_eq, image_univ]
  let w := F 0
  have hw : w ∈ range (roundSlot R E hE s) := by rw [← hF]; exact mem_range_self 0
  obtain ⟨c, hc⟩ := connectedComponentIn_eq_strictChamber (m ∘ p) (m ∘ q)
    (fun i => (B i).width) (fun i => (B i).positive) (hsub hw)
  refine ⟨c, ?_⟩
  rw [← hc]
  apply IsPreconnected.subset_connectedComponentIn _ hw hsub
  rw [← hF]
  exact isPreconnected_range ((roundSlot_continuous R E hE s).comp edgeInterval.symm.continuous)

end Bolza.CutMeshPlanarNormalActualChamberRim
