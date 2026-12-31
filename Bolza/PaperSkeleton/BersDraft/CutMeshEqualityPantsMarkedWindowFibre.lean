/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsChamberTargets
public import Bolza.G4AnnulusMarkedBandForestFibre
public import Bolza.CutMeshPlanarNormalSourceDiskForestWindow

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsMarkedWindowFibre

open Set Metric Topology
open CutMeshBase CutMeshCellRealization CutMeshDualTree
open CutMeshEqualityPantsDisk CutMeshEqualityPantsEdgeInterval CutMeshEqualityPantsForest
open CutMeshEqualityPantsZip CutMeshEqualityPantsChamberTargets
open CutMeshPlanarNormalAllChamberArcs CutMeshPlanarNormalBandAttachment
open CutMeshPlanarNormalBandAttachmentFibres
open CutMeshPlanarNormalBridgeRim CutMeshPlanarNormalChamberSourceDisk
open CutMeshPlanarNormalDiskChambers CutMeshPlanarNormalFiniteDiskAssembly
open CutMeshPlanarNormalLevelWindow CutMeshPlanarNormalNormalizedChamberDisk
open CutMeshPlanarNormalNormalizedSectorSource CutMeshPlanarNormalSourceDiskForestWindow
open CutMeshPlanarNormalSphereCapInversion
open G4AnnulusCompletedBandFibres G4AnnulusMarkedBandForestFibre

variable {Y : Type} [TopologicalSpace Y] {v e f b : ℕ}
variable {K : CWComplex (univ : Set Y)} {M : SurfaceMesh v e f b} {removed : Finset (Fin e)}
variable {ι : Type} [Finite ι] {p q : ι → ℂ} {r : ι → ℝ}
variable {F : ∀ i, (LevelInterval (r i) × unitInterval) ≃ₜ ↥(closedBand (p i) (q i) (r i))}
variable {hr : ∀ i, 0 < r i}
variable {hR : ∀ i t u, (F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1}
variable {orders : ChamberOrders F hr} {capped : ChamberIndex p q r → Bool}
variable {A : ChamberSourceDisk hR orders capped}
variable {g : ChamberSector orders → unitInterval → unitInterval} {hm : ∀ j, Monotone (g j)}

private theorem patch_image_mem_chamber (cap : (ι → Bool) → Set ℂ)
    (U : ∀ s, ChamberTarget A g hm cap s)
    (j : ChamberSector orders) (x : NormalizedSectorSource (capped j.1) (g j)) :
    (U j.1).map j.2 x ∈ closure (strictChamber p q r j.1.val) := by
  have hx : (U j.1).map j.2 x ∈ ⋃ l, range ((U j.1).map l) :=
    mem_iUnion.mpr ⟨j.2, mem_range_self x⟩
  rw [(U j.1).chamber_range] at hx
  exact hx.1

private theorem patch_outer_of_frontier (N : NormalizedChamberDisk A g hm)
    (cap : (ι → Bool) → Set ℂ) (U : ∀ s, ChamberTarget A g hm cap s)
    (hg : ∀ j, Continuous (g j))
    (j : ChamberSector orders) (x : NormalizedSectorSource (capped j.1) (g j))
    (hx : (U j.1).map j.2 x ∈ frontier (closure (strictChamber p q r j.1.val))) :
    x ∈ range (N.attach.patchArc j) := by
  obtain ⟨⟨t, u⟩, rfl⟩ := normalizedSectorParameter_surjective (g j) (hg j) (hm j) (capped j.1) x
  have ht := ((U j.1).outer_mem j.2 t u).mp hx
  subst t
  exact ⟨u, N.patchArc_eq j u⟩

/-- Every point of an original closed sewing window has exactly its
forest quotient fibre in the pasted map. The second point can belong
to any patch, including at a band-to-sector corner. -/
theorem normalized_window_forest_fibre (N : NormalizedChamberDisk A g hm)
    (R : CellRealization K M) (D : DualTree M Finset.univ removed)
    (a a' : RetainedSlot M removed) (hne : a ≠ a') (he : slotLabel a = slotLabel a')
    (hf : slotLabel a ∈ forestEdges M removed)
    (hd : Pairwise fun i j => Disjoint (closedBand (p i) (q i) (r i)) (closedBand (p j) (q j) (r j)))
    (hpq : ∀ i, p i ≠ q i)
    (cap : (ι → Bool) → Set ℂ) (U : ∀ s, ChamberTarget A g hm cap s)
    (hg : ∀ j, Continuous (g j)) (P : N.Source → OnePoint ℂ)
    (hbase : ∀ x, P (familyBasePoint N.attach x) = attachedBandMap F hR x)
    (hpatch : ∀ j x, P (familyPatchPoint N.attach j x) = includeComplex ((U j.1).map j.2 x))
    (J : TreeCut R removed ≃ₜ N.Source) (i : ι) (bit : Bool)
    (L : LevelInterval (r i) ≃ₜ QuarterWindow)
    (hmark : ∀ z, J (cutSide R removed a.val (edgeInterval.symm (windowParameter z))) =
      markedForestWindow N i bit L z)
    (hmark' : ∀ z, J (cutSide R removed a'.val (edgeInterval.symm (windowParameter z))) =
      markedForestWindow N i (!bit) L z)
    (t : LevelInterval (r i)) (y : TreeCut R removed) :
    P (J (cutSide R removed a.val (edgeInterval.symm (windowParameter (L t))))) = P (J y) ↔
      Quot.mk (forestIdentification R removed)
        (cutSide R removed a.val (edgeInterval.symm (windowParameter (L t)))) =
      Quot.mk (forestIdentification R removed) y := by
  have hl (b : Bool) : markedForestWindow N i b L (L t) =
      familyBasePoint N.attach (CutMeshPlanarNormalBandAttachmentFibres.bandMiddleSource F i b t) := by
    simp only [markedForestWindow, Homeomorph.symm_apply_apply]
  exact marked_window_forest_fibre F hR R D a a' hne he hf hd hpq N.attach
    (fun j => j.1.val) (fun j => (U j.1).map j.2) P
    (patch_image_mem_chamber cap U) (patch_outer_of_frontier N cap U hg) hbase hpatch
    J i bit L t ((hmark (L t)).trans (hl bit)) ((hmark' (L t)).trans (hl (!bit))) y

/-- Any collision involving the band source identifies original forest
classes. A nondiagonal collision must be on a matched middle window. -/
theorem forest_class_of_base_collision (N : NormalizedChamberDisk A g hm)
    (R : CellRealization K M)
    (hd : Pairwise fun i j => Disjoint (closedBand (p i) (q i) (r i)) (closedBand (p j) (q j) (r j)))
    (hpq : ∀ i, p i ≠ q i)
    (cap : (ι → Bool) → Set ℂ) (U : ∀ s, ChamberTarget A g hm cap s)
    (hg : ∀ j, Continuous (g j)) (P : N.Source → OnePoint ℂ)
    (hbase : ∀ x, P (familyBasePoint N.attach x) = attachedBandMap F hR x)
    (hpatch : ∀ j x, P (familyPatchPoint N.attach j x) = includeComplex ((U j.1).map j.2 x))
    (J : TreeCut R removed ≃ₜ N.Source)
    (slot : ι → Bool → RetainedSlot M removed)
    (hf : ∀ i b, slotLabel (slot i b) ∈ forestEdges M removed)
    (he : ∀ i b, slotLabel (slot i b) = slotLabel (slot i (!b)))
    (L : ∀ i, LevelInterval (r i) ≃ₜ QuarterWindow)
    (hmark : ∀ i b z, J (cutSide R removed (slot i b).val (edgeInterval.symm (windowParameter z))) =
      markedForestWindow N i b (L i) z)
    (x : BandAttachment F) (y : TreeCut R removed)
    (h : P (familyBasePoint N.attach x) = P (J y)) :
    Quot.mk (forestIdentification R removed) (J.symm (familyBasePoint N.attach x)) =
      Quot.mk (forestIdentification R removed) y := by
  have hfib := completed_band_fibre F hR hd hpq N.attach (fun j => j.1.val)
    (fun j => (U j.1).map j.2) P (patch_image_mem_chamber cap U)
    (patch_outer_of_frontier N cap U hg) hbase hpatch x (J y)
  rcases hfib.mp h with hdiag | ⟨i, t, b, hx, hy⟩
  · rw [← hdiag, J.symm_apply_apply]
  · have hw (z : Bool) :
        J (cutSide R removed (slot i z).val (edgeInterval.symm (windowParameter (L i t)))) =
          familyBasePoint N.attach (bandMiddleSource F i z t) :=
      (hmark i z (L i t)).trans (by simp only [markedForestWindow, Homeomorph.symm_apply_apply])
    have hx' : J.symm (familyBasePoint N.attach x) =
        cutSide R removed (slot i b).val (edgeInterval.symm (windowParameter (L i t))) := by
      apply J.injective
      rw [J.apply_symm_apply, hx, hw]
    have hy' : y = cutSide R removed (slot i (!b)).val (edgeInterval.symm (windowParameter (L i t))) :=
      J.injective (hy.trans (hw (!b)).symm)
    rw [hx', hy']
    exact Quot.sound ⟨(slot i b).val, (slot i (!b)).val, _, hf i b, he i b, rfl, rfl⟩

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsMarkedWindowFibre
