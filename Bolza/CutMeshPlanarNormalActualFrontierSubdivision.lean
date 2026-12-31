/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalFrontierSubdivision
public import Bolza.CutMeshPlanarNormalBandHalfPatches
public import Bolza.CutMeshPlanarNormalActualChamberRim
public import Bolza.CutMeshPlanarNormalEndpoint
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsForest
import Mathlib.Data.Fin.VecNotation

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalActualFrontierSubdivision

open Set Metric Topology Convexity
open ThinPartFermi (Plane)
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshEqualityPantsArcAttachment (Disk)
open PaperSkeleton.BersDraft.CutMeshEqualityPantsDisk PaperSkeleton.BersDraft.CutMeshEqualityPantsForest
open CutMeshPlanarNormalRim CutMeshPlanarNormalBridgeRim CutMeshPlanarNormalEndpoint
open CutMeshPlanarNormalMarkedCircle CutMeshPlanarNormalForestWindows CutMeshPlanarNormalCircleChords
open CutMeshPlanarNormalBandWindowMatch CutMeshPlanarNormalDiskChambers CutMeshPlanarNormalLevelWindow
open CutMeshPlanarNormalBandHalfPatches CutMeshPlanarNormalFrontierSubdivision

/-- The two ends and the middle of each transverse band level. -/
def transverseMarks : Fin 3 → unitInterval := ![0, bandMiddle, 1]

variable {Y : Type} [TopologicalSpace Y] {v e f b : ℕ}
variable {K : CWComplex (univ : Set Y)} {M : SurfaceMesh v e f b} {removed : Finset (Fin e)}

/-- Order the prescribed marks on every actual chamber. Each original
rim junction and each point where a band end meets the rim or middle seam
is included in the subdivision of the frontier it belongs to. -/
theorem exists_actual_frontier_subdivision (R : CellRealization K M)
    (E : TreeCut R removed ≃ₜ Disk)
    (hE : ∀ z : TreeCut R removed, (E z).val ∈ sphere (0 : Plane) 1 ↔ z ∈ retainedRim R removed)
    (p q : {a : Fin e // a ∈ forestEdges M removed} → RetainedSlot M removed)
    (r : {a : Fin e // a ∈ forestEdges M removed} → ℝ)
    (B : ∀ i, BandWindowMatch R E hE (p i) (q i) (r i)) :
    let J := {a : Fin e // a ∈ forestEdges M removed}
    let m := roundPoint ∘ circleMidpoint R E hE
    let P := m ∘ p
    let Q := m ∘ q
    let w := fun i => (B i).width
    ∀ (F : ∀ i : J, (LevelInterval (w i) × unitInterval) ≃ₜ ↥(closedBand (P i) (Q i) (w i)))
      (s : J → Bool), (strictChamber P Q w s).Nonempty →
      let S := closure (strictChamber P Q w s)
      let marks := range (fun x : RimEnd M removed => roundSlot R E hE x.1 (StdSimplex.single x.2)) ∪
        range (fun z : J × Bool × Fin 3 =>
          (F z.1 (extremeLevel (B z.1).positive z.2.1, transverseMarks z.2.2)).val)
      ∃ A : FrontierSubdivision S, marks ∩ frontier S ⊆ range A.mark := by
  intro J m P Q w F s hs
  let S := closure (strictChamber P Q w s)
  let j (x : RimEnd M removed) := roundSlot R E hE x.1 (StdSimplex.single x.2)
  let d (z : J × Bool × Fin 3) :=
    (F z.1 (extremeLevel (B z.1).positive z.2.1, transverseMarks z.2.2)).val
  change ∃ A : FrontierSubdivision S, (range j ∪ range d) ∩ frontier S ⊆ range A.mark
  obtain ⟨hc, hv⟩ := strictChamber_closure_compact_convex P Q w s
  exact exists_frontier_subdivision hc hv
    (strictChamber_closure_interior_nonempty P Q w s hs) inter_subset_right
    (((finite_range j).union (finite_range d)).subset inter_subset_left)

end Bolza.CutMeshPlanarNormalActualFrontierSubdivision
