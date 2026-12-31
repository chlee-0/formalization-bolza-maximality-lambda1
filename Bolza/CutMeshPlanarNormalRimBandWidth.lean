/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalOpenSlots

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalRimBandWidth

open Set Metric Topology
open ThinPartFermi (Plane)
open CutMeshPlanarNormalChordLine CutMeshPlanarNormalCircleChords
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshDualTree PaperSkeleton.BersDraft.CutMeshEqualityPantsDisk
open PaperSkeleton.BersDraft.CutMeshEqualityPantsArcAttachment
open PaperSkeleton.BersDraft.CutMeshEqualityPantsRoundRim
open CutMeshPlanarNormalRim CutMeshPlanarNormalBridgeRim CutMeshPlanarNormalBridgeParameters
open CutMeshPlanarNormalRimEndpoints CutMeshPlanarNormalMarkedCircle CutMeshPlanarNormalOpenSlots
open CutMeshPlanarNormalRoundPartition

/-- The entire circular trace of a sufficiently thin band lies in any
open rim neighborhood of its two chord endpoints. -/
theorem exists_band_rim_width {p q : UnitAddCircle} (hpq : p ≠ q)
    {U : Set UnitAddCircle} (hU : IsOpen U) (hp : p ∈ U) (hq : q ∈ U) {r : ℝ} (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ r ∧ ∀ z : UnitAddCircle,
      |chordSide (roundPoint p) (roundPoint q) (roundPoint z)| ≤ δ → z ∈ U := by
  letI positiveCirclePeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let f := chordSide (roundPoint p) (roundPoint q) ∘ roundPoint
  have hf : Continuous f := (chordSide_continuous _ _).comp roundPoint_continuous
  have hC : IsCompact (Uᶜ) := hU.isClosed_compl.isCompact
  by_cases hne : (Uᶜ).Nonempty
  · obtain ⟨x, hx, hm⟩ := hC.exists_isMinOn hne (f := fun z => |f z|) hf.abs.continuousOn
    have hpos : 0 < |f x| := by
      apply abs_pos.mpr
      intro hzero
      have hpq' : roundPoint p ≠ roundPoint q := fun h => hpq (roundPoint_injective h)
      rcases (chordSide_zero_iff (roundPoint_norm p) (roundPoint_norm q) (roundPoint_norm x) hpq').mp hzero with h | h
      · exact hx (by rw [roundPoint_injective h]; exact hp)
      · exact hx (by rw [roundPoint_injective h]; exact hq)
    refine ⟨min r (|f x| / 2), lt_min hr (half_pos hpos), min_le_left _ _, ?_⟩
    intro z hz
    by_contra h
    have hle : |f x| ≤ |f z| := (isMinOn_iff.mp hm) z h
    change |f z| ≤ min r (|f x| / 2) at hz
    exact (half_lt_self hpos).not_ge (hle.trans (hz.trans (min_le_right _ _)))
  · exact ⟨r, hr, le_rfl, fun z _ => by
      by_contra hz
      exact hne ⟨z, hz⟩⟩

variable {Y : Type} [TopologicalSpace Y] {v e f b : ℕ}
variable {K : CWComplex (univ : Set Y)} {M : SurfaceMesh v e f b} {removed : Finset (Fin e)}

/-- A band about two actual slot midpoints can be narrowed so that its
whole circular trace stays inside the union of the two open slots. -/
theorem exists_actual_band_rim_width (R : CellRealization K M) (D : DualTree M Finset.univ removed)
    (E : TreeCut R removed ≃ₜ Disk)
    (hE : ∀ x : TreeCut R removed, (E x).val ∈ sphere (0 : Plane) 1 ↔ x ∈ retainedRim R removed)
    (p q : RetainedSlot M removed) (hpq : p ≠ q) {r : ℝ} (hr : 0 < r) :
    let m := circleMidpoint R E hE
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ r ∧ ∀ z : UnitAddCircle,
      |chordSide (roundPoint (m p)) (roundPoint (m q)) (roundPoint z)| ≤ δ →
      rimCircle.symm z ∈ openRimSlot R E hE p ∪ openRimSlot R E hE q := by
  let m := circleMidpoint R E hE
  let U := rimCircle.symm ⁻¹' (openRimSlot R E hE p ∪ openRimSlot R E hE q)
  have hU : IsOpen U := ((isOpen_openRimSlot R D E hE p).union
    (isOpen_openRimSlot R D E hE q)).preimage rimCircle.symm.continuous
  have hm (s : RetainedSlot M removed) : rimCircle.symm (m s) =
      rimSlot R E hE s CutMeshPlanarNormalBridgeParameters.midpoint := rimCircle.symm_apply_apply _
  have hp : m p ∈ U := by
    change rimCircle.symm (m p) ∈ openRimSlot R E hE p ∪ openRimSlot R E hE q
    rw [hm]
    exact Or.inl (midpoint_mem_openRimSlot R D E hE p)
  have hq : m q ∈ U := by
    change rimCircle.symm (m q) ∈ openRimSlot R E hE p ∪ openRimSlot R E hE q
    rw [hm]
    exact Or.inr (midpoint_mem_openRimSlot R D E hE q)
  exact exists_band_rim_width (fun h => hpq (circle_midpoint_injective R E hE h)) hU hp hq hr

end Bolza.CutMeshPlanarNormalRimBandWidth
