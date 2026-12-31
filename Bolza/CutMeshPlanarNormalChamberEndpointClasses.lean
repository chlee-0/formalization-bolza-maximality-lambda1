/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalEndpointColors
public import Bolza.CutMeshPlanarNormalBridgeColors
public import Bolza.CutMeshPlanarNormalCuffVertexClasses
public import Bolza.CutMeshPlanarNormalDiskChambers

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalChamberEndpointClasses

open Set Metric Topology Convexity
open ThinPartFermi (Plane)
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshDualTree PaperSkeleton.BersDraft.CutMeshEqualityPantsForest
open PaperSkeleton.BersDraft.CutMeshEqualityPantsArcAttachment (Disk)
open PaperSkeleton.BersDraft.CutMeshEqualityPantsDisk
open CutMeshPlanarNormalRim CutMeshPlanarNormalBridgeRim CutMeshPlanarNormalEndpoint
open CutMeshPlanarNormalMarkedCircle CutMeshPlanarNormalForestWindows CutMeshPlanarNormalCircleChords
open CutMeshPlanarNormalEndpointColors CutMeshPlanarNormalBridgeColors CutMeshPlanarNormalCuffVertexClasses
open CutMeshPlanarNormalChordLine CutMeshPlanarNormalDiskChambers

variable {Y : Type} [TopologicalSpace Y] {v e f b : ℕ}
variable {K : CWComplex (univ : Set Y)} {M : SurfaceMesh v e f b} {removed : Finset (Fin e)}

/-- The vector of signs of the specified secants at a point. -/
def chamberSigns {ι : Type*} (p q : ι → ℂ) (z : ℂ) : ι → Bool := by
  classical
  exact fun i => if 0 ≤ chordSide (p i) (q i) z then true else false

theorem chamberSigns_eq_iff {ι : Type*} (p q : ι → ℂ) (x y : ℂ) :
    chamberSigns p q x = chamberSigns p q y ↔
      ∀ i, (0 ≤ chordSide (p i) (q i) x) ↔ (0 ≤ chordSide (p i) (q i) y) := by
  classical
  have hi (i : ι) : chamberSigns p q x i = chamberSigns p q y i ↔
      ((0 ≤ chordSide (p i) (q i) x) ↔ (0 ≤ chordSide (p i) (q i) y)) := by
    by_cases hx : 0 ≤ chordSide (p i) (q i) x <;> by_cases hy : 0 ≤ chordSide (p i) (q i) y <;>
      simp [chamberSigns, hx, hy]
  exact ⟨fun h i => (hi i).mp (congrFun h i), fun h => funext fun i => (hi i).mpr (h i)⟩

theorem signs_of_mem_strictChamber {ι : Type*} (p q : ι → ℂ) (r : ι → ℝ)
    (hr : ∀ i, 0 < r i) {s : ι → Bool} {z : ℂ} (hz : z ∈ strictChamber p q r s) :
    chamberSigns p q z = s := by
  classical
  funext i
  have h : r i < signedSide (p i) (q i) (s i) z := hz.2 i
  cases hs : s i with
  | false =>
    have hn : r i < -chordSide (p i) (q i) z := by
      simpa [hs, signedSide] using h
    have ht : ¬ 0 ≤ chordSide (p i) (q i) z := fun he =>
      (hn.trans_le (neg_nonpos.mpr he)).not_ge (hr i).le
    simp [chamberSigns, ht]
  | true =>
    have hn : r i < chordSide (p i) (q i) z := by
      simpa [hs, signedSide] using h
    simp [chamberSigns, ((hr i).trans hn).le]

theorem mem_chamber_of_signs {ι : Type*} (p q : ι → ℂ) (r : ι → ℝ)
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1 \ ⋃ i, closedBand (p i) (q i) (r i)) :
    z ∈ strictChamber p q r (chamberSigns p q z) := by
  classical
  refine ⟨hz.1, fun i => ?_⟩
  have ha : r i < |chordSide (p i) (q i) z| :=
    lt_of_not_ge (fun h => hz.2 (mem_iUnion.mpr ⟨i, hz.1, h⟩))
  change r i < signedSide (p i) (q i) (chamberSigns p q z i) z
  by_cases h : 0 ≤ chordSide (p i) (q i) z
  · simpa [chamberSigns, h, signedSide, abs_of_nonneg h] using ha
  · simpa [chamberSigns, h, signedSide, abs_of_neg (lt_of_not_ge h)] using ha

/-- Two original rim endpoints lie on the same sides of all actual
forest secants exactly when they have the same vertex, or when both
vertices belong to one labelled cuff. -/
theorem endpoint_signs_iff_cuff_vertex_class (R : CellRealization K M)
    (D : DualTree M Finset.univ removed) (hχ : (v : ℤ) - (e : ℤ) + (f : ℤ) + (b : ℤ) = 2)
    (E : TreeCut R removed ≃ₜ Disk)
    (hE : ∀ x : TreeCut R removed, (E x).val ∈ sphere (0 : Plane) 1 ↔ x ∈ retainedRim R removed)
    (p q : {a : Fin e // a ∈ forestEdges M removed} → RetainedSlot M removed)
    (hpq : ∀ i, p i ≠ q i ∧ slotLabel (p i) = i.val ∧ slotLabel (q i) = i.val)
    (x y : RimEnd M removed) :
    let m := roundPoint ∘ circleMidpoint R E hE
    let z := fun a : RimEnd M removed => roundSlot R E hE a.1 (StdSimplex.single a.2)
    chamberSigns (m ∘ p) (m ∘ q) (z x) = chamberSigns (m ∘ p) (m ∘ q) (z y) ↔
      CuffVertexClass M (endVertex R x) (endVertex R y) := by
  let m := roundPoint ∘ circleMidpoint R E hE
  let z (a : RimEnd M removed) := roundSlot R E hE a.1 (StdSimplex.single a.2)
  let J := {a : Fin e // a ∈ forestEdges M removed}
  have hcol (i : J) :
      ((0 ≤ chordSide (m (p i)) (m (q i)) (z x)) ↔ (0 ≤ chordSide (m (p i)) (m (q i)) (z y))) ↔
        (bridgeColor M removed i.val (R.edgeCorner i.val 0) (endVertex R x) ↔
          bridgeColor M removed i.val (R.edgeCorner i.val 0) (endVertex R y)) := by
    let c := bridgeColor M removed i.val (R.edgeCorner i.val 0)
    have hp := (hpq i).2.1
    have hzero : c (R.edgeCorner (slotLabel (p i)) 0) := by
      rw [hp]
      exact SimpleGraph.Reachable.refl _
    have hone : ¬ c (R.edgeCorner (slotLabel (p i)) 1) := by
      rw [hp]
      exact PaperSkeleton.BersDraft.CutMeshEqualityBridges.nonboundary_edge_no_detour
        D hχ (mem_forestEdges.mp i.property).1 (mem_forestEdges.mp i.property).2 (R.edgeEnds i.val)
    have hs (d : RetainedSlot M removed) : slotLabel d = slotLabel (p i) ∨
        (c (R.edgeCorner (slotLabel d) 0) ↔ c (R.edgeCorner (slotLabel d) 1)) := by
      by_cases hd : slotLabel d = i.val
      · exact Or.inl (hd.trans hp.symm)
      · exact Or.inr (bridgeColor_along_label (Finset.mem_erase.mpr
          ⟨hd, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, d.property⟩⟩) (R.edgeEnds (slotLabel d)))
    have ha : slotLabel (p i) ∈ forestEdges M removed := by rw [hp]; exact i.property
    exact secant_sign_iff_endpoint_color R E hE (p i) (q i) (hpq i).1
      (hp.trans (hpq i).2.2.symm) ha c hzero hone hs x y
  have hsign := chamberSigns_eq_iff (m ∘ p) (m ∘ q) (z x) (z y)
  have hbridge := same_bridge_colors_iff_boundary_reachable D hχ R.edgeCorner R.edgeEnds
    (endVertex R x) (endVertex R y)
  have hind :
      (∀ i : J, (0 ≤ chordSide (m (p i)) (m (q i)) (z x)) ↔ (0 ≤ chordSide (m (p i)) (m (q i)) (z y))) ↔
      (∀ a ∈ forestEdges M removed,
        bridgeColor M removed a (R.edgeCorner a 0) (endVertex R x) ↔
          bridgeColor M removed a (R.edgeCorner a 0) (endVertex R y)) :=
    ⟨fun h a ha => (hcol ⟨a, ha⟩).mp (h ⟨a, ha⟩), fun h i => (hcol i).mpr (h i.val i.property)⟩
  exact hsign.trans (hind.trans (hbridge.trans (boundary_reachable_iff_cuff_vertex_class _ _ _)))

end Bolza.CutMeshPlanarNormalChamberEndpointClasses
