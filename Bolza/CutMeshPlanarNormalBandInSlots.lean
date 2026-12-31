/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalBandRimArcs
public import Bolza.CutMeshPlanarNormalRimBandWidth

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalBandInSlots

open Set Metric Topology
open ThinPartFermi (Plane)
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshDualTree PaperSkeleton.BersDraft.CutMeshEqualityPantsDisk
open PaperSkeleton.BersDraft.CutMeshEqualityPantsArcAttachment
open PaperSkeleton.BersDraft.CutMeshEqualityPantsMarkedTransport
open PaperSkeleton.BersDraft.CutMeshEqualityPantsRoundRim
open CutMeshPlanarNormalRim CutMeshPlanarNormalBridgeRim CutMeshPlanarNormalRimEndpoints
open CutMeshPlanarNormalMarkedCircle CutMeshPlanarNormalOpenSlots CutMeshPlanarNormalRimBandWidth
open CutMeshPlanarNormalRoundPartition CutMeshPlanarNormalCircleChords CutMeshPlanarNormalChordLine
open CutMeshPlanarNormalDiskChambers CutMeshPlanarNormalBandRimArcs

local notation "edgeMidpoint" => CutMeshPlanarNormalBridgeParameters.midpoint

private theorem lift_rim_arc {I : Type*} [TopologicalSpace I] [CompactSpace I]
    (a : I → ℂ) (ha : IsClosedEmbedding a) (hs : ∀ t, a t ∈ sphere (0 : ℂ) 1) :
    ∃ A : I → Rim, IsClosedEmbedding A ∧ ∀ t, roundPoint (rimCircle (A t)) = a t := by
  let C := rimCircle.trans (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0))
  let A (t : I) := C.symm (⟨a t, hs t⟩ : Circle)
  have hc : Continuous A := C.symm.continuous.comp (ha.continuous.subtype_mk _)
  have hp (t : I) : roundPoint (rimCircle (A t)) = a t :=
    congrArg (fun z : Circle => z.val) (C.apply_symm_apply _)
  have hi : Function.Injective A := by
    intro s t h
    exact ha.injective ((hp s).symm.trans ((congrArg (roundPoint ∘ rimCircle) h).trans (hp t)))
  exact ⟨A, hc.isClosedEmbedding hi, hp⟩

variable {Y : Type} [TopologicalSpace Y] {v e f b : ℕ}
variable {K : CWComplex (univ : Set Y)} {M : SurfaceMesh v e f b} {removed : Finset (Fin e)}

/-- After narrowing one band, its two entire circular sides lie in the
individual open slots indicated by their marked chord endpoints. -/
theorem exists_band_sides_in_actual_slots (R : CellRealization K M) (D : DualTree M Finset.univ removed)
    (E : TreeCut R removed ≃ₜ Disk)
    (hE : ∀ x : TreeCut R removed, (E x).val ∈ sphere (0 : Plane) 1 ↔ x ∈ retainedRim R removed)
    (p q : RetainedSlot M removed) (hpq : p ≠ q) {r : ℝ} (hr : 0 < r)
    (hsecant : ∀ t ∈ Icc (-r) r, ∃ z ∈ ball (0 : ℂ) 1,
      chordSide (roundPoint (circleMidpoint R E hE p)) (roundPoint (circleMidpoint R E hE q)) z = t) :
    let P := roundPoint (circleMidpoint R E hE p)
    let Q := roundPoint (circleMidpoint R E hE q)
    ∃ δ : ℝ, ∃ hδ : 0 < δ, δ ≤ r ∧
      let I := ↥(Icc (-δ) δ)
      let t₀ : I := ⟨0, neg_nonpos.mpr hδ.le, hδ.le⟩
      ∃ A B : I → Rim, IsClosedEmbedding A ∧ IsClosedEmbedding B ∧
        range A ⊆ openRimSlot R E hE p ∧ range B ⊆ openRimSlot R E hE q ∧
        A t₀ = rimSlot R E hE p edgeMidpoint ∧ B t₀ = rimSlot R E hE q edgeMidpoint ∧
        range (roundPoint ∘ rimCircle ∘ A) ∪ range (roundPoint ∘ rimCircle ∘ B) =
          closedBand P Q δ ∩ sphere 0 1 ∧
        ∀ t, chordSide P Q (roundPoint (rimCircle (A t))) = t.val ∧
          chordSide P Q (roundPoint (rimCircle (B t))) = t.val := by
  let P := roundPoint (circleMidpoint R E hE p)
  let Q := roundPoint (circleMidpoint R E hE q)
  have hp : P ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.mpr (roundPoint_norm _)
  have hq : Q ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.mpr (roundPoint_norm _)
  have hPQ : P ≠ Q := fun h => hpq (circle_midpoint_injective R E hE (roundPoint_injective h))
  obtain ⟨δ, hδ, hδr, hfit⟩ := exists_actual_band_rim_width R D E hE p q hpq hr
  have hsec (t : ℝ) (ht : t ∈ Icc (-δ) δ) : ∃ z ∈ ball (0 : ℂ) 1, chordSide P Q z = t :=
    hsecant t ⟨(neg_le_neg hδr).trans ht.1, ht.2.trans hδr⟩
  obtain ⟨a, b, ha, hb, _, htrace, hp₀, hq₀, hlevels⟩ :=
    exists_centered_band_rim_arcs hp hq hPQ δ hδ hsec
  let I := ↥(Icc (-δ) δ)
  let t₀ : I := ⟨0, neg_nonpos.mpr hδ.le, hδ.le⟩
  letI intervalCompact : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  letI intervalConnected : PreconnectedSpace I :=
    isPreconnected_iff_preconnectedSpace.mp ((convex_Icc (-δ) δ).isPreconnected)
  have haSphere (t : I) : a t ∈ sphere (0 : ℂ) 1 := by
    have h : a t ∈ range a ∪ range b := Or.inl (mem_range_self t)
    rw [htrace] at h
    exact h.2
  have hbSphere (t : I) : b t ∈ sphere (0 : ℂ) 1 := by
    have h : b t ∈ range a ∪ range b := Or.inr (mem_range_self t)
    rw [htrace] at h
    exact h.2
  obtain ⟨A, hA, hAeq⟩ := lift_rim_arc a ha haSphere
  obtain ⟨B, hB, hBeq⟩ := lift_rim_arc b hb hbSphere
  have hi : Function.Injective (roundPoint ∘ rimCircle) := roundPoint_injective.comp rimCircle.injective
  have hA₀ : A t₀ = rimSlot R E hE p edgeMidpoint := hi ((hAeq t₀).trans hp₀)
  have hB₀ : B t₀ = rimSlot R E hE q edgeMidpoint := hi ((hBeq t₀).trans hq₀)
  let U := openRimSlot R E hE p
  let V := openRimSlot R E hE q
  have hU : IsOpen U := isOpen_openRimSlot R D E hE p
  have hV : IsOpen V := isOpen_openRimSlot R D E hE q
  have hd : Disjoint U V := openRimSlot_pairwise_disjoint R E hE hpq
  have hfit' (z : Rim) (t : I) (ht : chordSide P Q (roundPoint (rimCircle z)) = t.val) : z ∈ U ∪ V := by
    have hz : |chordSide P Q (roundPoint (rimCircle z))| ≤ δ := by rw [ht]; exact abs_le.mpr t.property
    have h := hfit (rimCircle z) hz
    rwa [rimCircle.symm_apply_apply] at h
  have hsubA : range A ⊆ U ∪ V := by
    rintro z ⟨t, rfl⟩
    exact hfit' (A t) t ((congrArg (chordSide P Q) (hAeq t)).trans (hlevels t).1)
  have hsubB : range B ⊆ V ∪ U := by
    rintro z ⟨t, rfl⟩
    rw [union_comm]
    exact hfit' (B t) t ((congrArg (chordSide P Q) (hBeq t)).trans (hlevels t).2)
  have hAmark : A t₀ ∈ U := by rw [hA₀]; exact midpoint_mem_openRimSlot R D E hE p
  have hBmark : B t₀ ∈ V := by rw [hB₀]; exact midpoint_mem_openRimSlot R D E hE q
  have hAin := (isPreconnected_range hA.continuous).subset_left_of_subset_union
    hU hV hd hsubA ⟨A t₀, mem_range_self _, hAmark⟩
  have hBin := (isPreconnected_range hB.continuous).subset_left_of_subset_union
    hV hU hd.symm hsubB ⟨B t₀, mem_range_self _, hBmark⟩
  refine ⟨δ, hδ, hδr, A, B, hA, hB, hAin, hBin, hA₀, hB₀, ?_, ?_⟩
  · rw [show roundPoint ∘ rimCircle ∘ A = a from funext hAeq,
        show roundPoint ∘ rimCircle ∘ B = b from funext hBeq]
    exact htrace
  · intro t
    rw [hAeq, hBeq]
    exact hlevels t

end Bolza.CutMeshPlanarNormalBandInSlots
