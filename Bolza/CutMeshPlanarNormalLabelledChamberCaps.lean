/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalWholeCuffChambers
import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalLabelledChamberCaps

open Set Metric Topology
open ThinPartFermi (Plane)
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshDualTree PaperSkeleton.BersDraft.CutMeshEqualityPantsForest
open PaperSkeleton.BersDraft.CutMeshEqualityPantsArcAttachment (Disk)
open PaperSkeleton.BersDraft.CutMeshEqualityPantsDisk
open CutMeshPlanarNormalRim CutMeshPlanarNormalBridgeRim CutMeshPlanarNormalMarkedCircle
open CutMeshPlanarNormalCircleChords CutMeshPlanarNormalBandWindowMatch CutMeshPlanarNormalDiskChambers
open CutMeshPlanarNormalWholeCuffChambers

private def halfToward (z : ℂ) : ℂ ≃ₜ ℂ :=
  (Homeomorph.smulOfNeZero (1 / 2 : ℝ) (by norm_num)).trans (Homeomorph.addLeft ((1 / 2 : ℝ) • z))

private theorem halfToward_convex {S : Set ℂ} (hS : Convex ℝ S) (z : ℂ) :
    Convex ℝ (halfToward z '' S) := by
  let A : ℂ →ᵃ[ℝ] ℂ := (AffineEquiv.constVAdd ℝ ℂ ((1 / 2 : ℝ) • z)).toAffineMap.comp
    (((1 / 2 : ℝ) • (LinearMap.id : ℂ →ₗ[ℝ] ℂ)).toAffineMap)
  change Convex ℝ (A '' S)
  exact hS.affine_image A

private theorem halfToward_image_interior {S : Set ℂ} (hS : Convex ℝ S) {z : ℂ} (hz : z ∈ interior S) :
    halfToward z '' S ⊆ interior S := by
  rintro _ ⟨x, hx, rfl⟩
  change (1 / 2 : ℝ) • z + (1 / 2 : ℝ) • x ∈ interior S
  exact hS.combo_interior_self_mem_interior hz hx (by norm_num) (by norm_num) (by norm_num)

variable {Y : Type} [TopologicalSpace Y] {v e f b : ℕ}
variable {K : CWComplex (univ : Set Y)} {M : SurfaceMesh v e f b} {removed : Finset (Fin e)}

/-- Choose a compact convex cap in each whole-cuff chamber. The chamber
frontiers transport to the cap frontiers under the chosen shrink maps. -/
theorem exists_labelled_caps_inside_chambers (R : CellRealization K M)
    (D : DualTree M Finset.univ removed) (hχ : (v : ℤ) - (e : ℤ) + (f : ℤ) + (b : ℤ) = 2)
    (E : TreeCut R removed ≃ₜ Disk)
    (hE : ∀ z : TreeCut R removed, (E z).val ∈ sphere (0 : Plane) 1 ↔ z ∈ retainedRim R removed)
    (p q : {a : Fin e // a ∈ forestEdges M removed} → RetainedSlot M removed)
    (hpq : ∀ i, p i ≠ q i ∧ slotLabel (p i) = i.val ∧ slotLabel (q i) = i.val)
    (r : {a : Fin e // a ∈ forestEdges M removed} → ℝ)
    (B : ∀ i, BandWindowMatch R E hE (p i) (q i) (r i)) :
    let J := {a : Fin e // a ∈ forestEdges M removed}
    let m := roundPoint ∘ circleMidpoint R E hE
    let P := m ∘ p
    let Q := m ∘ q
    let w := fun i => (B i).width
    ∃ (L : Fin b ↪ (J → Bool)) (F : Fin b → ℂ ≃ₜ ℂ) (cap : Fin b → Set ℂ),
      Pairwise (fun i j => Disjoint (cap i) (cap j)) ∧
      ∀ i, let S := closure (strictChamber P Q w (L i))
        IsCompact (cap i) ∧ Convex ℝ (cap i) ∧ (interior (cap i)).Nonempty ∧
        cap i ⊆ interior S ∧ F i '' S = cap i ∧ F i '' frontier S = frontier (cap i) ∧
        F i '' roundCuff R E hE i ⊆ frontier (cap i) := by
  classical
  obtain ⟨L, hL⟩ := whole_cuffs_in_distinct_chambers R D hχ E hE p q hpq r B
  let m := roundPoint ∘ circleMidpoint R E hE
  let P := m ∘ p
  let Q := m ∘ q
  let J := {a : Fin e // a ∈ forestEdges M removed}
  let w (i : J) := (B i).width
  let S (i : Fin b) := closure (strictChamber P Q w (L i))
  have hn (i : Fin b) : (strictChamber P Q w (L i)).Nonempty :=
    (hL i).1.mono ((hL i).2.trans inter_subset_left)
  have hS (i : Fin b) : IsCompact (S i) ∧ Convex ℝ (S i) :=
    strictChamber_closure_compact_convex P Q w (L i)
  have hc (i : Fin b) : (interior (S i)).Nonempty :=
    strictChamber_closure_interior_nonempty P Q w (L i) (hn i)
  let z (i : Fin b) : ℂ := Classical.choose (hc i)
  let F (i : Fin b) := halfToward (z i)
  let cap (i : Fin b) := F i '' S i
  have hsub (i : Fin b) : cap i ⊆ interior (S i) :=
    halfToward_image_interior (hS i).2 (Classical.choose_spec (hc i))
  refine ⟨L, F, cap, fun i j hij => ?_, fun i => ?_⟩
  · have hd := strictChamber_closure_disjoint P Q w (fun i => (B i).positive)
      (fun h => hij (L.injective h))
    exact hd.mono ((hsub i).trans interior_subset) ((hsub j).trans interior_subset)
  · have hf : F i '' frontier (S i) = frontier (cap i) := (F i).image_frontier _
    have hi : (interior (cap i)).Nonempty := by
      change (interior (F i '' S i)).Nonempty
      rw [← (F i).image_interior]
      exact Set.Nonempty.image (F i) (hc i)
    refine ⟨(hS i).1.image (F i).continuous, halfToward_convex (hS i).2 (z i), hi,
      hsub i, rfl, hf, ?_⟩
    change F i '' roundCuff R E hE i ⊆ frontier (cap i)
    rw [← hf]
    exact image_mono ((hL i).2.trans inter_subset_right)

end Bolza.CutMeshPlanarNormalLabelledChamberCaps
