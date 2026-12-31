/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsMarkedSlotFibres
import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsCircleImage
import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsRoundRim
import Mathlib.Topology.Homeomorph.Lemmas

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsMarkedRimComparison

open Set Metric Topology Function Convexity
open ThinPartFermi (Plane)
open CutMeshBase CutMeshCellRealization CutMeshDualTree
open CutMeshEqualityPantsDisk CutMeshEqualityPantsArcAttachment
open CutMeshEqualityPantsEdgeInterval CutMeshEqualityPantsMarkedTransport
open CutMeshEqualityPantsCircleImage CutMeshEqualityPantsRoundRim
open CutMeshEqualityPantsMarkedSlotFibres
open CutMeshPlanarNormalRim CutMeshPlanarNormalBridgeRim
open CutMeshPlanarNormalEndpoint CutMeshPlanarNormalRimEndpoints

variable {Y : Type} [TopologicalSpace Y] {v e f b : ℕ}
variable {K : CWComplex (univ : Set Y)} {M : SurfaceMesh v e f b} {removed : Finset (Fin e)}

private theorem compare_rim_presentations {Z : Type} [TopologicalSpace Z]
    {p q : Z → Rim} (hp : IsQuotientMap p) (hq : Continuous q)
    (hfib : ∀ x y, p x = p y ↔ q x = q y) :
    ∃ B : Rim ≃ₜ Rim, ∀ z, B (p z) = q z := by
  let g := q ∘ surjInv hp.surjective
  have hg (z : Z) : g (p z) = q z :=
    (hfib _ _).mp (rightInverse_surjInv hp.surjective (p z))
  have hgc : Continuous g := hp.continuous_iff.mpr (by
    rw [show g ∘ p = q from funext hg]
    exact hq)
  have hgi : Injective g := by
    intro x y h
    obtain ⟨z, rfl⟩ := hp.surjective x
    obtain ⟨w, rfl⟩ := hp.surjective y
    exact (hfib z w).mpr ((hg z).symm.trans (h.trans (hg w)))
  have hgs : Surjective g := by
    let f := rimCircle ∘ g ∘ rimCircle.symm
    have hf := unitAddCircle_surjective_of_injective f
      (rimCircle.continuous.comp (hgc.comp rimCircle.symm.continuous))
      (rimCircle.injective.comp (hgi.comp rimCircle.symm.injective))
    intro y
    obtain ⟨z, hz⟩ := hf (rimCircle y)
    exact ⟨rimCircle.symm z, rimCircle.injective hz⟩
  let B := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g ⟨hgi, hgs⟩) hgc
  exact ⟨B, hg⟩

/-- Continuous slot arcs with the cut endpoint matches and separated
open arcs determine a homeomorphism of the whole rim. -/
theorem exists_marked_rim_comparison (R : CellRealization K M)
    (D : DualTree M Finset.univ removed) (E : TreeCut R removed ≃ₜ Disk)
    (hE : ∀ x : TreeCut R removed, (E x).val ∈ sphere (0 : Plane) 1 ↔ x ∈ retainedRim R removed)
    (a : RetainedSlot M removed → unitInterval → Rim)
    (hc : ∀ p, Continuous (a p)) (ha : ∀ p, Injective (a p))
    (hsep : ∀ p q, p ≠ q → ∀ s t, s ≠ 0 → s ≠ 1 → a p s ≠ a q t)
    (hend : ∀ (p q : RetainedSlot M removed) (i j : Fin 2),
      endPoint R (p, i) = endPoint R (q, j) ↔
        a p (edgeInterval (StdSimplex.single i)) = a q (edgeInterval (StdSimplex.single j))) :
    ∃ B : Rim ≃ₜ Rim, ∀ p t, B (rimSlot R E hE p (edgeInterval.symm t)) = a p t := by
  let Z := Σ _ : RetainedSlot M removed, unitInterval
  let p (z : Z) := rimSlot R E hE z.1 (edgeInterval.symm z.2)
  let q (z : Z) := a z.1 z.2
  letI slotSumCompact : CompactSpace Z := by dsimp [Z]; infer_instance
  have hp : Continuous p := continuous_sigma_iff.mpr (fun s =>
    (rimSlot_continuous R E hE s).comp edgeInterval.symm.continuous)
  have hq : Continuous q := continuous_sigma_iff.mpr hc
  have hps : Surjective p := by
    intro z
    let x := E.symm (rimPoint z)
    have hx : E x = rimPoint z := E.apply_symm_apply _
    have hr : x ∈ retainedRim R removed := (hE x).mp (by rw [hx]; exact z.property)
    obtain ⟨s, hs, t, ht⟩ := hr
    refine ⟨⟨⟨s, hs⟩, edgeInterval t⟩, Subtype.ext ?_⟩
    change (E (cutSide R removed s (edgeInterval.symm (edgeInterval t)))).val = z.val
    rw [edgeInterval.symm_apply_apply, ht, hx] <;> rfl
  have hker (x y : Z) : p x = p y ↔ q x = q y := by
    have he : p x = p y ↔ cutSide R removed x.1.val (edgeInterval.symm x.2) =
        cutSide R removed y.1.val (edgeInterval.symm y.2) := by
      constructor
      · intro h
        exact E.injective (Subtype.ext (congrArg (fun z : Rim => z.val) h))
      · intro h
        exact Subtype.ext (congrArg (fun z : TreeCut R removed => (E z).val) h)
    exact he.trans (cutSide_fibres_of_marked_slots R D a ha hsep hend x.1 y.1 x.2 y.2)
  obtain ⟨B, hB⟩ := compare_rim_presentations (hp.isClosedMap.isQuotientMap hp hps) hq hker
  exact ⟨B, fun s t => hB ⟨s, t⟩⟩

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsMarkedRimComparison
