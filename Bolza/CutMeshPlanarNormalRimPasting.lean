/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalSlotAngle
import all Bolza.ThetaFamily.DoubleAtlasClosedSewing

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalRimPasting

open Set Metric Topology
open ThinPartFermi (Plane)
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshDualTree PaperSkeleton.BersDraft.CutMeshEqualityPantsDisk
open PaperSkeleton.BersDraft.CutMeshEqualityPantsArcAttachment
open PaperSkeleton.BersDraft.CutMeshEqualityPantsEdgeInterval
open PaperSkeleton.BersDraft.CutMeshEqualityPantsMarkedTransport
open PaperSkeleton.BersDraft.CutMeshEqualityPantsTreeMarks
open CutMeshPlanarNormalRim CutMeshPlanarNormalBridgeRim CutMeshPlanarNormalRimEndpoints
open CutMeshPlanarNormalSlotAngle

variable {Y : Type} [TopologicalSpace Y] {v e f b : ℕ}
variable {K : CWComplex (univ : Set Y)} {M : SurfaceMesh v e f b} {removed : Finset (Fin e)}

private theorem rimSlot_cover (R : CellRealization K M) (E : TreeCut R removed ≃ₜ Disk)
    (hE : ∀ x : TreeCut R removed, (E x).val ∈ sphere (0 : Plane) 1 ↔ x ∈ retainedRim R removed)
    (z : Rim) : ∃ p : RetainedSlot M removed, ∃ t : unitInterval,
      rimSlot R E hE p (edgeInterval.symm t) = z := by
  let x := E.symm (rimPoint z)
  have hx : E x = rimPoint z := E.apply_symm_apply _
  have hr : x ∈ retainedRim R removed := (hE x).mp (by rw [hx]; exact z.property)
  obtain ⟨p, hp, t, ht⟩ := hr
  refine ⟨⟨p, hp⟩, edgeInterval t, Subtype.ext ?_⟩
  change (E (cutSide R removed p (edgeInterval.symm (edgeInterval t)))).val = z.val
  rw [edgeInterval.symm_apply_apply, ht, hx] <;> rfl

private theorem rimSlot_overlap_first_endpoint (R : CellRealization K M) (E : TreeCut R removed ≃ₜ Disk)
    (hE : ∀ x : TreeCut R removed, (E x).val ∈ sphere (0 : Plane) 1 ↔ x ∈ retainedRim R removed)
    {p q : RetainedSlot M removed} (hpq : p ≠ q) {s t : unitInterval}
    (h : rimSlot R E hE p (edgeInterval.symm s) = rimSlot R E hE q (edgeInterval.symm t)) :
    s = 0 ∨ s = 1 := by
  by_contra! hs
  have he := (rimSlot_eq_iff_cutSide_eq R E hE p q (edgeInterval.symm s) (edgeInterval.symm t)).mp h
  exact hpq (Subtype.ext (cutSide_open_disjoint R p.property hs.1 hs.2 (edgeInterval.symm t) he))

private theorem reparametrized_rimSlot_fibres (R : CellRealization K M)
    (D : DualTree M Finset.univ removed) (E : TreeCut R removed ≃ₜ Disk)
    (hE : ∀ x : TreeCut R removed, (E x).val ∈ sphere (0 : Plane) 1 ↔ x ∈ retainedRim R removed)
    (g : RetainedSlot M removed → unitInterval ≃ₜ unitInterval)
    (h₀ : ∀ p, g p 0 = 0) (h₁ : ∀ p, g p 1 = 1) (p q : RetainedSlot M removed) (s t : unitInterval) :
    rimSlot R E hE p (edgeInterval.symm s) = rimSlot R E hE q (edgeInterval.symm t) ↔
      rimSlot R E hE p (edgeInterval.symm (g p s)) = rimSlot R E hE q (edgeInterval.symm (g q t)) := by
  by_cases hpq : p = q
  · subst q
    have hi := (rimSlot_injective R D E hE p).comp edgeInterval.symm.injective
    constructor
    · intro h
      have he : s = t := hi h
      rw [he]
    · intro h
      have he : s = t := (g p).injective (hi h)
      rw [he]
  · have hqp : q ≠ p := fun h => hpq h.symm
    have hfix (p : RetainedSlot M removed) (u : unitInterval) (hu : u = 0 ∨ u = 1) : g p u = u := by
      rcases hu with rfl | rfl
      · exact h₀ p
      · exact h₁ p
    constructor
    · intro h
      have hs := rimSlot_overlap_first_endpoint R E hE hpq h
      have ht := rimSlot_overlap_first_endpoint R E hE hqp h.symm
      rwa [hfix p s hs, hfix q t ht]
    · intro h
      have hs := rimSlot_overlap_first_endpoint R E hE hpq h
      have ht := rimSlot_overlap_first_endpoint R E hE hqp h.symm
      have hs' : g p s = s := (g p).injective (hfix p (g p s) hs)
      have ht' : g q t = t := (g q).injective (hfix q (g q t) ht)
      rwa [hs', ht'] at h

/-- Endpoint-fixing changes of the original slot parameters give a single
homeomorphism of the actual marked rim. All endpoint incidences are kept. -/
theorem exists_rim_homeomorph_of_slot_reparametrizations (R : CellRealization K M)
    (D : DualTree M Finset.univ removed) (E : TreeCut R removed ≃ₜ Disk)
    (hE : ∀ x : TreeCut R removed, (E x).val ∈ sphere (0 : Plane) 1 ↔ x ∈ retainedRim R removed)
    (g : RetainedSlot M removed → unitInterval ≃ₜ unitInterval)
    (h₀ : ∀ p, g p 0 = 0) (h₁ : ∀ p, g p 1 = 1) :
    ∃ G : Rim ≃ₜ Rim, ∀ p t, G (rimSlot R E hE p (edgeInterval.symm t)) =
      rimSlot R E hE p (edgeInterval.symm (g p t)) := by
  let S := Σ _ : RetainedSlot M removed, unitInterval
  let a (x : S) := rimSlot R E hE x.1 (edgeInterval.symm x.2)
  let b (x : S) := rimSlot R E hE x.1 (edgeInterval.symm (g x.1 x.2))
  letI slotSumCompact : CompactSpace S := by dsimp [S]; infer_instance
  have ha : Continuous a := continuous_sigma_iff.mpr (fun p =>
    (rimSlot_continuous R E hE p).comp edgeInterval.symm.continuous)
  have hb : Continuous b := continuous_sigma_iff.mpr (fun p =>
    (rimSlot_continuous R E hE p).comp (edgeInterval.symm.continuous.comp (g p).continuous))
  have hsa : Function.Surjective a := by
    intro z
    obtain ⟨p, t, ht⟩ := rimSlot_cover R E hE z
    exact ⟨⟨p, t⟩, ht⟩
  have hsb : Function.Surjective b := by
    intro z
    obtain ⟨p, t, ht⟩ := rimSlot_cover R E hE z
    obtain ⟨s, hs⟩ := (g p).surjective t
    refine ⟨⟨p, s⟩, ?_⟩
    change rimSlot R E hE p (edgeInterval.symm (g p s)) = z
    rwa [hs]
  have hker (x y : S) : a x = a y ↔ b x = b y :=
    reparametrized_rimSlot_fibres R D E hE g h₀ h₁ x.1 y.1 x.2 y.2
  obtain ⟨G, hG⟩ := ThetaFamily.DoubleAtlasClosedSewing.compare_maps
    (ha.isClosedMap.isQuotientMap ha hsa) (hb.isClosedMap.isQuotientMap hb hsb) hker
  exact ⟨G, fun p t => hG ⟨p, t⟩⟩

end Bolza.CutMeshPlanarNormalRimPasting
