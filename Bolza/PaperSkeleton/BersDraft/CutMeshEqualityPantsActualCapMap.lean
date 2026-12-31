/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsActualRimComparison
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsMarkedCuffRange
import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsActualCapPlacement
import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsChamberTargetRange
import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsExactPastedFibre
import Bolza.CutMeshPlanarNormalRoundPartition

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsActualCapMap

open Set Model Geodesics
open CutTopologyCuffCylinder CutTopologyCutCore CutTopologyCWInputs
open CutMeshSideData CutMeshDualTree CutMeshEqualityPantsDisk CutMeshEqualityPantsEdgeInterval
open CutMeshEqualityPantsActualSource CutMeshEqualityPantsActualRimFamily CutMeshEqualityPantsRetainedSlots
open CutMeshEqualityPantsActualCapPlacement CutMeshEqualityPantsActualRimComparison
open CutMeshEqualityPantsCappedSectorFibresWave44 (cappedSectorAngle)
open CutMeshEqualityPantsChamberTargets CutMeshEqualityPantsChamberTargetRange
open CutMeshEqualityPantsExactPastedFibre CutMeshEqualityPantsLabelledTargetCaps
open CutMeshEqualityPantsMarkedCuffRange CutMeshEqualityPantsZip
open CutMeshPlanarNormalAllChamberArcs CutMeshPlanarNormalBandWindowMatch
open CutMeshPlanarNormalChamberSourceDisk CutMeshPlanarNormalCircleChords
open CutMeshPlanarNormalBridgeRim CutMeshPlanarNormalCuffTrace CutMeshPlanarNormalDiskChambers
open CutMeshPlanarNormalNormalizedChamberDisk CutMeshPlanarNormalRoundPartition
open CutMeshPlanarNormalSphereCapInversion G4AnnulusSectorTurn G4AnnulusTreeCutEndpointEquivalence

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X} {A : CuffCollars c}
variable {C : CutCore A} {k : Fin C.count} {K : PieceCW C k}
variable {T : SideMeshData C k K} {removed : Finset (Fin T.e)}
variable {B : ActualBandCharts T removed}
variable {orders : ChamberOrders B.rect (fun i => (B.window i).positive)}
variable {capped : ActualChamber B → Bool} {S : ChamberSourceDisk B.rect_rim orders capped}
variable {g : ChamberSector orders → unitInterval → unitInterval} {hm : ∀ j, Monotone (g j)}
variable {N : NormalizedChamberDisk S g hm}
variable {label : Fin (C.boundaryCount k) ↪ ActualChamber B}

/-- Transfer all fibres, the cap complement and each labelled cuff
image from the pasted disk to the original tree cut. -/
theorem exists_actual_complex_cap_map (D : DualTree T.mesh Finset.univ removed)
    (hb : C.boundaryCount k = 3) (W : ActualRimFamily N label)
    (hg : ∀ j, Continuous (g j)) (hcap : ∀ s, capped s = true ↔ s ∈ range label)
    (hEndpoint : TreeCutEndpointEquivalence T.cells (retainedArc D W)) :
    ∃ (cap : Fin 3 → Set ℂ) (F : TreeCut T.cells removed → OnePoint ℂ),
      Continuous F ∧ Pairwise (fun i j => Disjoint (cap i) (cap j)) ∧
      (∀ i, IsCompact (cap i) ∧ Convex ℝ (cap i) ∧ (interior (cap i)).Nonempty) ∧
      (∀ x y, F x = F y ↔ Quot.mk (forestIdentification T.cells removed) x =
        Quot.mk (forestIdentification T.cells removed) y) ∧
      range F = (⋃ i, includeComplex '' interior (cap i))ᶜ ∧
      ∀ i, F '' cutCuff T removed i = includeComplex '' frontier (cap (finCongr hb i)) := by
  classical
  let b := finCongr hb
  let L : Fin 3 ↪ ActualChamber B := b.symm.toEmbedding.trans label
  have hL : ∀ s, capped s = true ↔ s ∈ range L := by
    intro s
    rw [hcap]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨b i, congrArg label (b.symm_apply_apply i)⟩
    · rintro ⟨i, rfl⟩
      exact mem_range_self (b.symm i)
  have hc (i : Fin (C.boundaryCount k)) : capped (label i) = true := (hcap _).mpr (mem_range_self i)
  obtain ⟨J, hJ⟩ := exists_actual_rim_comparison D W hc hEndpoint
  let marks := actualMarkedForestArcs D W J hJ
  have hpq (i : MeshBand T removed) : bandStart B i ≠ bandEnd B i := fun he =>
    (B.pairs i).1 (circle_midpoint_injective T.cells B.disk B.rim (roundPoint_injective he))
  obtain ⟨cap, hdis, hK, hsub⟩ := exists_caps_in_labelled_chambers (fun i => (B.window i).positive) L
  have hangle (i : Fin 3) :
      ∃ (n : ℕ) (a d : Fin (n + 1) → unitInterval) (had : ∀ l, a l < d l),
        ∀ j, g ⟨L i, j⟩ = cappedSectorAngle a d had (orders (L i)).marks j (S.angleChart ⟨L i, j⟩) := by
    let V := W.cuff (b.symm i)
    refine ⟨(T.mesh.cycle (b.symm i)).length, V.left, V.right, V.lt, fun j => (V.compression j).trans ?_⟩
    funext t
    apply Subtype.ext
    rfl
  obtain ⟨U, P, hP, hbase, hpatch, hrange, _⟩ := exists_pasted_three_cap_map N hpq hg L hL cap hK hsub hangle
  have hcompression (s : ActualChamber B) (hs : capped s = true) :
      ∃ (n : ℕ) (a d : Fin (n + 1) → unitInterval) (had : ∀ i, a i < d i),
        ∀ j, g ⟨s, j⟩ = cappedSectorAngle a d had (orders s).marks j (S.angleChart ⟨s, j⟩) := by
    obtain ⟨i, rfl⟩ := (hL s).mp hs
    exact hangle i
  have hpair (i : MeshBand T removed) :
      marks.slot i false ≠ marks.slot i true ∧ slotLabel (marks.slot i false) = i.val ∧
        slotLabel (marks.slot i true) = i.val := actualForestSlot_pair B i
  refine ⟨cap, P ∘ J, hP.comp J.continuous, hdis, hK,
    exact_pasted_fibre T.cells J marks hpair B.level B.disjoint hpq _ U hcompression hg P hbase hpatch,
    ?_, ?_⟩
  · rw [range_comp, J.surjective.range_eq, image_univ, hrange]
  · intro i
    let V := W.cuff i
    let K' := labelledTargetCap (chamberSignLabel L) cap
    have he : L (b i) = label i := congrArg label (b.symm_apply_apply i)
    have hKi : K' (label i).val = cap (b i) := by
      rw [← he]
      exact labelledTargetCap_label (chamberSignLabel L) cap (b i)
    have hk : IsClosed (K' (label i).val) := hKi.symm ▸ (hK (b i)).1.isClosed
    have hsub' : K' (label i).val ⊆ interior (closure
        (strictChamber (bandStart B) (bandEnd B) (bandRadius B) (label i).val)) := by
      rw [hKi, ← he]
      exact hsub (b i)
    have hmark (j : Fin ((T.mesh.cycle i).length + 1)) (t : unitInterval) :
        J (cutSide T.cells removed (V.slot j).val (edgeInterval.symm t)) = cuffArc W ⟨i, j⟩ t :=
      (hJ (V.slot j) t).trans (congrFun (retainedArc_cuff D W ⟨i, j⟩) t)
    have himage := marked_cutCuff_image N T D J P i (label i) K' (U (label i))
      (hc i) hg hk hsub' (fun j x => hpatch ⟨label i, j⟩ x)
      V.left V.right V.lt (fun j => sectorTurn (orders (label i)).marks j ∘ S.angleChart ⟨label i, j⟩)
      V.compression V.slot V.slot_label V.sector V.param V.angle_range hmark
    rw [hKi] at himage
    exact himage

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsActualCapMap
