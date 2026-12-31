/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalForestWindows
public import Bolza.CutMeshPlanarNormalStripHull
public import Mathlib.Analysis.Convex.Topology

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalForestStrips

open Set Metric Topology
open ThinPartFermi (Plane)
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshDualTree PaperSkeleton.BersDraft.CutMeshEqualityPantsForest
open PaperSkeleton.BersDraft.CutMeshEqualityPantsDisk
open PaperSkeleton.BersDraft.CutMeshEqualityPantsArcAttachment
open PaperSkeleton.BersDraft.CutMeshEqualityPantsEdgeInterval
open CutMeshPlanarNormalBridgeParameters CutMeshPlanarNormalBridgeRim
open CutMeshPlanarNormalRim CutMeshPlanarNormalForestWindows CutMeshPlanarNormalStripHull

local notation "edgeMidpoint" => CutMeshPlanarNormalBridgeParameters.midpoint

variable {Y : Type} [TopologicalSpace Y] {v e f b : ℕ}
variable {K : CWComplex (univ : Set Y)} {M : SurfaceMesh v e f b} {removed : Finset (Fin e)}

private theorem parameter_window_compact (δ : ℝ) :
    IsCompact {u : EdgeDomain | |(edgeInterval u).val - 1 / 2| ≤ δ} := by
  have h : Continuous (fun u : EdgeDomain => (edgeInterval u).val) :=
    continuous_subtypeVal.comp edgeInterval.continuous
  exact (isClosed_le (h.sub continuous_const).abs continuous_const).isCompact

/-- Place compact convex strips in the second disk. Their circular traces
are precisely the two closed windows in the original common edge parameter. -/
theorem exists_trimmed_strips (R : CellRealization K M) (D : DualTree M Finset.univ removed)
    (hχ : (v : ℤ) - (e : ℤ) + (f : ℤ) + (b : ℤ) = 2)
    (E : TreeCut R removed ≃ₜ Disk)
    (hE : ∀ x : TreeCut R removed, (E x).val ∈ sphere (0 : Plane) 1 ↔ x ∈ retainedRim R removed)
    (p q : {a : Fin e // a ∈ forestEdges M removed} → RetainedSlot M removed)
    (hpair : ∀ i, p i ≠ q i ∧ slotLabel (p i) = i.val ∧ slotLabel (q i) = i.val) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧
      let I := {u : EdgeDomain | |(edgeInterval u).val - 1 / 2| ≤ δ}
      ∃ (S : {a : Fin e // a ∈ forestEdges M removed} → Set ℂ),
        Pairwise (fun i j => Disjoint (S i) (S j)) ∧
        ∀ i, IsCompact (S i) ∧ Convex ℝ (S i) ∧ S i ⊆ closedBall (0 : ℂ) 1 ∧
          S i ∩ sphere (0 : ℂ) 1 = roundSlot R E hE (p i) '' I ∪ roundSlot R E hE (q i) '' I := by
  obtain ⟨ε, δ, _, hδ, hsmall, hdis, hwin⟩ := exists_forest_chord_windows_closed R D hχ E hE p q hpair
  let I := {u : EdgeDomain | |(edgeInterval u).val - 1 / 2| ≤ δ}
  let m := roundSlot R E hE
  let J := {a : Fin e // a ∈ forestEdges M removed}
  let windows (i : J) : Set ℂ := m (p i) '' I ∪ m (q i) '' I
  let S (i : J) : Set ℂ := closedConvexHull ℝ (windows i)
  have hS (i : J) : S i ⊆ cthickening ε (segment ℝ (m (p i) edgeMidpoint) (m (q i) edgeMidpoint)) :=
    closedConvexHull_min ((hwin i).trans (thickening_subset_cthickening ε _))
      ((convex_segment (𝕜 := ℝ) _ _).cthickening ε) isClosed_cthickening
  have hrim (i : J) : windows i ⊆ sphere (0 : ℂ) 1 := by
    rintro _ (⟨u, _, rfl⟩ | ⟨u, _, rfl⟩)
    · exact roundSlot_mem_sphere R E hE (p i) u
    · exact roundSlot_mem_sphere R E hE (q i) u
  have hc (i : J) : IsCompact (windows i) :=
    ((parameter_window_compact δ).image (roundSlot_continuous R E hE (p i))).union
      ((parameter_window_compact δ).image (roundSlot_continuous R E hE (q i)))
  refine ⟨δ, hδ, hsmall, S, ?_, ?_⟩
  · intro i j hij
    exact (hdis hij).mono (hS i) (hS j)
  · intro i
    exact ⟨compact_closed_hull_of_rim (hrim i), convex_closedConvexHull, closed_hull_in_disk (hrim i),
      closed_hull_rim_trace (hc i) (hrim i)⟩

end Bolza.CutMeshPlanarNormalForestStrips
