/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4AnnulusCompletedBandFibres
public import Bolza.CutMeshPlanarNormalActualBandFibre
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AnnulusMarkedBandForestFibre

open Set Metric Topology
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshDualTree PaperSkeleton.BersDraft.CutMeshEqualityPantsForest
open PaperSkeleton.BersDraft.CutMeshEqualityPantsDisk PaperSkeleton.BersDraft.CutMeshEqualityPantsZip
open PaperSkeleton.BersDraft.CutMeshEqualityPantsArcAttachment (Disk)
open PaperSkeleton.BersDraft.CutMeshEqualityPantsEdgeInterval
open CutMeshPlanarNormalBandAttachment CutMeshPlanarNormalBandAttachmentFibres
open CutMeshPlanarNormalDiskChambers CutMeshPlanarNormalLevelWindow CutMeshPlanarNormalBridgeRim
open CutMeshPlanarNormalOpenSewingFibres CutMeshPlanarNormalSphereCapInversion
open CutMeshPlanarNormalFiniteDiskAssembly CutMeshPlanarNormalFiniteDiskCharts
open G4AnnulusCompletedBandFibres

variable {ι J : Type} [Finite ι] {p q : ι → ℂ} {r : ι → ℝ}
variable {X : J → Type} [∀ j, TopologicalSpace (X j)]

variable (F : ∀ i, (LevelInterval (r i) × unitInterval) ≃ₜ ↥(closedBand (p i) (q i) (r i)))
variable (hR : ∀ i t u, (F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1)
variable {D : BandAttachment F ≃ₜ Disk} {C : ∀ j, X j ≃ₜ Disk}

private theorem middle_other_copy {i j : ι} {t : LevelInterval (r i)} {u : LevelInterval (r j)}
    {b c : Bool} (h : bandMiddleSource F i b t = bandMiddleSource F j c u) :
    bandMiddleSource F i (!b) t = bandMiddleSource F j (!c) u := by
  have hn : (1 : unitInterval) ≠ 0 := fun he =>
    one_ne_zero (congrArg (fun z : unitInterval => z.val) he)
  have he := bandAttachment_off_outer_injective F
    (⟨i, b, t, 1⟩ : BandPatches r) (⟨j, c, u, 1⟩ : BandPatches r) hn hn h
  have hij : i = j := congrArg (fun z : BandPatches r => z.1) he
  subst j
  have hv : (b, t, (1 : unitInterval)) = (c, u, (1 : unitInterval)) :=
    eq_of_heq (Sigma.mk.inj_iff.mp he).2
  have hbc : b = c := congrArg Prod.fst hv
  have htu : t = u := congrArg (fun z : Bool × (LevelInterval (r i) × unitInterval) => z.2.1) hv
  rw [hbc, htu]

variable {Y : Type} [TopologicalSpace Y] {v e f b : ℕ}
variable {K : CWComplex (univ : Set Y)} {M : SurfaceMesh v e f b} {removed : Finset (Fin e)}

/-- Through the marked comparison, the fibre over any point of the
closed middle window is exactly the original forest quotient fibre,
even when the other point is represented by a sector patch. -/
theorem marked_window_forest_fibre
    (R : CellRealization K M) (T : DualTree M Finset.univ removed)
    (a a' : RetainedSlot M removed) (hne : a ≠ a') (he : slotLabel a = slotLabel a')
    (hf : slotLabel a ∈ forestEdges M removed)
    (hd : Pairwise fun i j => Disjoint (closedBand (p i) (q i) (r i)) (closedBand (p j) (q j) (r j)))
    (hpq : ∀ i, p i ≠ q i) (A : DiskAttachingFamily D C) (s : J → ι → Bool)
    (G : ∀ j, X j → ℂ) (Gdisk : FamilyAttachment A → OnePoint ℂ)
    (hG : ∀ j y, G j y ∈ closure (strictChamber p q r (s j)))
    (houter : ∀ j y, G j y ∈ frontier (closure (strictChamber p q r (s j))) →
      y ∈ range (A.patchArc j))
    (hbase : ∀ x, Gdisk (familyBasePoint A x) = attachedBandMap F hR x)
    (hpatch : ∀ j y, Gdisk (familyPatchPoint A j y) = includeComplex (G j y))
    (E : TreeCut R removed ≃ₜ FamilyAttachment A) (i : ι) (bit : Bool)
    (L : LevelInterval (r i) ≃ₜ QuarterWindow) (t : LevelInterval (r i))
    (hmark : E (cutSide R removed a.val (edgeInterval.symm (windowParameter (L t)))) =
      familyBasePoint A (bandMiddleSource F i bit t))
    (hmark' : E (cutSide R removed a'.val (edgeInterval.symm (windowParameter (L t)))) =
      familyBasePoint A (bandMiddleSource F i (!bit) t))
    (y : TreeCut R removed) :
    Gdisk (E (cutSide R removed a.val (edgeInterval.symm (windowParameter (L t))))) = Gdisk (E y) ↔
      Quot.mk (forestIdentification R removed)
        (cutSide R removed a.val (edgeInterval.symm (windowParameter (L t)))) =
      Quot.mk (forestIdentification R removed) y := by
  let u := windowParameter (L t)
  have hu₀ : u ≠ 0 := by
    intro h
    have hv : (L t).val = 0 := congrArg (fun z : unitInterval => z.val) h
    have hb := (L t).property.1
    norm_num [hv] at hb
  have hu₁ : u ≠ 1 := by
    intro h
    have hv : (L t).val = 1 := congrArg (fun z : unitInterval => z.val) h
    have hb := (L t).property.2
    norm_num [hv] at hb
  rw [hmark, paired_open_fibre_iff R T a a' hne he hf hu₀ hu₁]
  rw [completed_band_fibre F hR hd hpq A s G Gdisk hG houter hbase hpatch]
  constructor
  · rintro (h | ⟨j, v, c, hj, h⟩)
    · exact Or.inl (E.injective (h.trans hmark.symm))
    · have hmate := congrArg (familyBasePoint A) (middle_other_copy F hj)
      exact Or.inr (E.injective (h.trans (hmate.symm.trans hmark'.symm)))
  · rintro (rfl | rfl)
    · exact Or.inl hmark
    · exact Or.inr ⟨i, t, bit, rfl, hmark'⟩

end Bolza.G4AnnulusMarkedBandForestFibre
