/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsMarkedRimComparison
import Bolza.HyperbolicPants.DiskExtension

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsMarkedDiskComparison

open Set Metric Topology Function Convexity
open ThinPartFermi (Plane)
open CutMeshBase CutMeshCellRealization CutMeshDualTree
open CutMeshEqualityPantsDisk CutMeshEqualityPantsArcAttachment
open CutMeshEqualityPantsEdgeInterval CutMeshEqualityPantsMarkedTransport
open CutMeshEqualityPantsMarkedRimComparison
open CutMeshPlanarNormalRim CutMeshPlanarNormalBridgeRim
open CutMeshPlanarNormalEndpoint CutMeshPlanarNormalRimEndpoints

variable {Y S : Type} [TopologicalSpace Y] [TopologicalSpace S] {v e f b : ℕ}
variable {K : CWComplex (univ : Set Y)} {M : SurfaceMesh v e f b} {removed : Finset (Fin e)}

private theorem disk_map_rim_iff (B : Rim ≃ₜ Rim) (U : Disk ≃ₜ Disk)
    (hU : ∀ z : Rim, U (rimPoint z) = rimPoint (B z)) (x : Disk) :
    (U x).val ∈ sphere (0 : Plane) 1 ↔ x.val ∈ sphere (0 : Plane) 1 := by
  constructor
  · intro hx
    let z : Rim := ⟨(U x).val, hx⟩
    have he : U (rimPoint (B.symm z)) = U x :=
      (hU (B.symm z)).trans (by rw [B.apply_symm_apply]; exact Subtype.ext rfl)
    rw [← U.injective he]
    exact (B.symm z).property
  · intro hx
    let z : Rim := ⟨x.val, hx⟩
    have he : x = rimPoint z := Subtype.ext rfl
    rw [he, hU]
    exact (B z).property

/-- The inverse of the synchronizing disk map keeps the marking by
the retained rim. -/
theorem synchronized_disk_rim (R : CellRealization K M) (E : TreeCut R removed ≃ₜ Disk)
    (hE : ∀ x : TreeCut R removed, (E x).val ∈ sphere (0 : Plane) 1 ↔ x ∈ retainedRim R removed)
    (B : Rim ≃ₜ Rim) (U : Disk ≃ₜ Disk) (hU : ∀ z : Rim, U (rimPoint z) = rimPoint (B z))
    (x : TreeCut R removed) :
    ((E.trans U.symm) x).val ∈ sphere (0 : Plane) 1 ↔ x ∈ retainedRim R removed := by
  change (U.symm (E x)).val ∈ sphere (0 : Plane) 1 ↔ x ∈ retainedRim R removed
  have h := (disk_map_rim_iff B U hU (U.symm (E x))).symm
  rw [U.apply_symm_apply] at h
  exact h.trans (hE x)

/-- Identify the synchronized disk with the assembled disk so that each
retained slot has its prescribed parameter, including its endpoints. -/
theorem exists_marked_disk_comparison (R : CellRealization K M)
    (D : DualTree M Finset.univ removed) (E : TreeCut R removed ≃ₜ Disk)
    (hE : ∀ x : TreeCut R removed, (E x).val ∈ sphere (0 : Plane) 1 ↔ x ∈ retainedRim R removed)
    (d : S ≃ₜ Disk) (a : RetainedSlot M removed → unitInterval → S)
    (hrim : ∀ p t, (d (a p t)).val ∈ sphere (0 : Plane) 1)
    (hc : ∀ p, Continuous (a p)) (ha : ∀ p, Injective (a p))
    (hsep : ∀ p q, p ≠ q → ∀ s t, s ≠ 0 → s ≠ 1 → a p s ≠ a q t)
    (hend : ∀ (p q : RetainedSlot M removed) (i j : Fin 2),
      endPoint R (p, i) = endPoint R (q, j) ↔
        a p (edgeInterval (StdSimplex.single i)) = a q (edgeInterval (StdSimplex.single j))) :
    ∃ J : Disk ≃ₜ S, (∀ x : Disk, (d (J x)).val ∈ sphere (0 : Plane) 1 ↔
      x.val ∈ sphere (0 : Plane) 1) ∧ ∀ p t,
        J (E (cutSide R removed p.val (edgeInterval.symm t))) = a p t := by
  let c (p : RetainedSlot M removed) (t : unitInterval) : Rim :=
    ⟨(d (a p t)).val, hrim p t⟩
  have hcont (p : RetainedSlot M removed) : Continuous (c p) :=
    (continuous_subtypeVal.comp (d.continuous.comp (hc p))).subtype_mk _
  have hcontact (p q : RetainedSlot M removed) (s t : unitInterval) :
      c p s = c q t ↔ a p s = a q t :=
    ⟨fun h => d.injective (Subtype.ext (congrArg (fun z : Rim => z.val) h)),
      fun h => Subtype.ext (congrArg (fun z : S => (d z).val) h)⟩
  obtain ⟨B, hB⟩ := exists_marked_rim_comparison R D E hE c hcont
    (fun p s t h => ha p ((hcontact p p s t).mp h))
    (fun p q hpq s t h₀ h₁ h => hsep p q hpq s t h₀ h₁ ((hcontact p q s t).mp h))
    (fun p q i j => (hend p q i j).trans (hcontact p q _ _).symm)
  let U := HyperbolicPants.DiskExtension.extend B
  have hU (z : Rim) : U (rimPoint z) = rimPoint (B z) :=
    Subtype.ext (HyperbolicPants.DiskExtension.extend_boundary B z)
  refine ⟨U.trans d.symm, ?_, ?_⟩
  · intro x
    change (d (d.symm (U x))).val ∈ sphere (0 : Plane) 1 ↔ x.val ∈ sphere (0 : Plane) 1
    rw [d.apply_symm_apply]
    exact disk_map_rim_iff B U hU x
  · intro p t
    let z := rimSlot R E hE p (edgeInterval.symm t)
    have hz : E (cutSide R removed p.val (edgeInterval.symm t)) = rimPoint z := Subtype.ext rfl
    have hw : rimPoint (c p t) = d (a p t) := Subtype.ext rfl
    change d.symm (U (E (cutSide R removed p.val (edgeInterval.symm t)))) = _
    have hmatch : B z = c p t := hB p t
    rw [hz, hU z, hmatch, hw, d.symm_apply_apply]

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsMarkedDiskComparison
