/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalLevelWindow
public import Bolza.HyperbolicPants.BoundaryDiskTransport
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsArcAttachment
public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientSphereTwoCells
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalAttachmentDiskCoordinates

open Set Metric
open ThinPartFermi (Plane)
open PaperSkeleton.BersDraft.CutMeshEqualityPantsArcAttachment
open CutMeshPlanarNormalLevelWindow

/-- The affine unit interval parameter on a closed band level interval. -/
theorem exists_band_level_chart {r : ℝ} (hr : 0 < r) :
    ∃ e : unitInterval ≃ₜ LevelInterval r,
      (e 0).val = -r ∧ (e 1).val = r := by
  let p := Path.segment (-r) r
  have hlt : -r < r := (neg_lt_zero.mpr hr).trans hr
  have hp : range p = Icc (-r) r := by
    rw [show range p = segment ℝ (-r) r from Path.range_segment _ _, segment_eq_Icc hlt.le]
  let f (t : unitInterval) : LevelInterval r := ⟨p t, hp ▸ mem_range_self t⟩
  have hi : Function.Injective f := fun _ _ h =>
    Path.segment_injective_of_ne hlt.ne (congrArg (fun x : LevelInterval r => x.val) h)
  have hs : Function.Surjective f := by
    intro x
    have hx : x.val ∈ range p := hp.symm ▸ x.property
    obtain ⟨t, ht⟩ := hx
    exact ⟨t, Subtype.ext ht⟩
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hi, hs⟩)
    (p.continuous.subtype_mk _), ?_, ?_⟩
  · exact p.source
  · exact p.target

/-- A bounded convex planar body with interior gives a disk chart
that records its full frontier. -/
theorem exists_convex_attachment_disk (S : Set Plane)
    (hc : IsCompact S) (hv : Convex ℝ S) (hn : (interior S).Nonempty) :
    ∃ H : S ≃ₜ Disk, ∀ x, (H x).val ∈ sphere (0 : Plane) 1 ↔ x.val ∈ frontier S := by
  obtain ⟨e, _, hS, hF⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hv hn hc.isBounded
  rw [hc.isClosed.closure_eq] at hS
  let H := (e.image S).trans (Homeomorph.setCongr hS)
  refine ⟨H, fun x => ?_⟩
  change e x.val ∈ sphere (0 : Plane) 1 ↔ x.val ∈ frontier S
  rw [← hF]
  exact e.injective.mem_set_image

/-- Change the round complex disk to the fixed planar disk
while preserving its rim. -/
theorem exists_round_attachment_disk :
    ∃ H : PaperSkeleton.BersDraft.HyperellipticQuotientSphereTwoCells.Disk ≃ₜ Disk,
      ∀ x, (H x).val ∈ sphere (0 : Plane) 1 ↔ x.val ∈ sphere (0 : ℂ) 1 := by
  let e := Complex.equivRealProdCLM.toHomeomorph
  let S := e '' closedBall (0 : ℂ) 1
  have hc : IsCompact S := (isCompact_closedBall _ _).image e.continuous
  have hv : Convex ℝ S :=
    (convex_closedBall (0 : ℂ) 1).linear_image Complex.equivRealProdCLM.toContinuousLinearMap.toLinearMap
  have hn : (interior S).Nonempty := by
    change (interior (e '' closedBall (0 : ℂ) 1)).Nonempty
    rw [← e.image_interior, interior_closedBall _ one_ne_zero]
    exact ⟨e 0, 0, mem_ball_self zero_lt_one, rfl⟩
  obtain ⟨G, hG⟩ := exists_convex_attachment_disk S hc hv hn
  refine ⟨(e.image _).trans G, fun x => (hG ((e.image _) x)).trans ?_⟩
  change e x.val ∈ frontier (e '' closedBall (0 : ℂ) 1) ↔ _
  rw [← e.image_frontier, frontier_closedBall _ one_ne_zero]
  exact e.injective.mem_set_image

/-- The half-band parameter rectangle has one fixed disk chart with
all four sides, including its outside and middle sides, on the rim. -/
theorem exists_band_rectangle_disk {r : ℝ} (hr : 0 < r) :
    ∃ H : (LevelInterval r × unitInterval) ≃ₜ Disk, ∀ x,
      (H x).val ∈ sphere (0 : Plane) 1 ↔
        x.1.val = -r ∨ x.1.val = r ∨ x.2 = 0 ∨ x.2 = 1 := by
  let S : Set Plane := Icc (-r) r ×ˢ Icc 0 1
  have hc : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hv : Convex ℝ S := (convex_Icc _ _).prod (convex_Icc _ _)
  have hn : (interior S).Nonempty := by
    change (interior (Icc (-r) r ×ˢ Icc (0 : ℝ) 1)).Nonempty
    rw [interior_prod_eq, interior_Icc, interior_Icc]
    exact ⟨(0, 1 / 2), ⟨neg_lt_zero.mpr hr, hr⟩, by constructor <;> norm_num⟩
  obtain ⟨G, hG⟩ := exists_convex_attachment_disk S hc hv hn
  let F : (LevelInterval r × unitInterval) ≃ₜ S := (Homeomorph.Set.prod _ _).symm
  refine ⟨F.trans G, fun x => (hG (F x)).trans ?_⟩
  change (x.1.val, x.2.val) ∈ frontier (Icc (-r) r ×ˢ Icc (0 : ℝ) 1) ↔ _
  rw [frontier_prod_eq, frontier_Icc (by linarith : -r ≤ r),
    frontier_Icc zero_le_one, isClosed_Icc.closure_eq, isClosed_Icc.closure_eq]
  constructor
  · rintro (⟨_, h⟩ | ⟨h, _⟩)
    · rcases mem_insert_iff.mp h with h0 | h1
      · exact Or.inr (Or.inr (Or.inl (Subtype.ext h0)))
      · exact Or.inr (Or.inr (Or.inr (Subtype.ext (mem_singleton_iff.mp h1))))
    · rcases mem_insert_iff.mp h with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (Or.inl (mem_singleton_iff.mp h1))
  · rintro (hl | hu | hd | hd)
    · exact Or.inr ⟨mem_insert_iff.mpr (Or.inl hl), x.2.property⟩
    · exact Or.inr ⟨mem_insert_iff.mpr (Or.inr (mem_singleton_iff.mpr hu)), x.2.property⟩
    · exact Or.inl ⟨x.1.property, mem_insert_iff.mpr (Or.inl (congrArg Subtype.val hd))⟩
    · exact Or.inl ⟨x.1.property, mem_insert_iff.mpr (Or.inr
        (mem_singleton_iff.mpr (congrArg Subtype.val hd)))⟩

end Bolza.CutMeshPlanarNormalAttachmentDiskCoordinates
