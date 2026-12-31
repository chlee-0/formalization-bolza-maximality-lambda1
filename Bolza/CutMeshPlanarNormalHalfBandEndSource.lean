/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalBandAttachmentFibres
public import Bolza.CutMeshPlanarNormalChamberPatchPieces
import all Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsRimGerms

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalHalfBandEndSource

open Set Metric Topology Function
open PaperSkeleton.BersDraft.CutMeshEqualityPantsArcAttachment (rightPoint)
open PaperSkeleton.BersDraft.CutMeshEqualityPantsRimGerms
open CutMeshPlanarNormalBandAttachment CutMeshPlanarNormalBandAttachmentFibres
open CutMeshPlanarNormalBandDepth CutMeshPlanarNormalBandHalfPatches
open CutMeshPlanarNormalChamberEnds CutMeshPlanarNormalChamberPatchPieces CutMeshPlanarNormalChordLine
open CutMeshPlanarNormalDiskChambers CutMeshPlanarNormalLevelWindow
open CutMeshPlanarNormalSphereCapInversion

variable {ι : Type} {p q : ι → ℂ} {r : ι → ℝ}
variable (F : ∀ i, (LevelInterval (r i) × unitInterval) ≃ₜ ↥(closedBand (p i) (q i) (r i)))

/-- Traverse one transverse half-end outward from the middle seam. -/
def halfBandEndPath (i : ι) (l : LevelInterval (r i)) (b : Bool) :
    Path (F i (l, bandMiddle)).val (F i (l, bandDepth b 0)).val where
  toFun t := (F i (l, bandDepth b (unitInterval.symm t))).val
  continuous_toFun := continuous_subtypeVal.comp ((F i).continuous.comp
    (continuous_const.prodMk ((bandDepth_continuous b).comp unitInterval.continuous_symm)))
  source' := by
    change (F i (l, bandDepth b (unitInterval.symm 0))).val = _
    rw [unitInterval.symm_zero, bandDepth_one]
  target' := by
    change (F i (l, bandDepth b (unitInterval.symm 1))).val = _
    rw [unitInterval.symm_one]

theorem halfBandEndPath_injective (i : ι) (l : LevelInterval (r i)) (b : Bool) :
    Injective (halfBandEndPath F i l b) := by
  intro t u h
  have hh : (F i (l, bandDepth b (unitInterval.symm t))).val =
      (F i (l, bandDepth b (unitInterval.symm u))).val := h
  have hv := (F i).injective (Subtype.ext hh)
  have he : bandDepth b (unitInterval.symm t) = bandDepth b (unitInterval.symm u) :=
    congrArg (fun x : LevelInterval (r i) × unitInterval => x.2) hv
  exact unitInterval.symm_involutive.injective
    (((bandDepth_fibre b b _ _).mp he).elim And.right (fun h => h.1.trans h.2.symm))

theorem halfBandEndPath_range
    (hF : ∀ i t u, chordSide (p i) (q i) (F i (t, u)).val = t.val)
    (hr : ∀ i, 0 < r i) (s : ι → Bool) (i : ι) (b : Bool) :
    range (halfBandEndPath F i (extremeLevel (hr i) (s i)) b) = frontierPiece F s (some (i, b)) := by
  let l := extremeLevel (hr i) (s i)
  change range (halfBandEndPath F i l b) = halfBand (F i) b ∩ bandEnd (p i) (q i) (r i) (s i)
  rw [halfBand_inter_end (hr i) (F i) (hF i), ← bandDepth_range b]
  ext z
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨bandDepth b (unitInterval.symm t), mem_range_self _, rfl⟩
  · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
    refine ⟨unitInterval.symm v, ?_⟩
    change (F i (l, bandDepth b (unitInterval.symm (unitInterval.symm v)))).val = _
    rw [unitInterval.symm_involutive v]

/-- The same parametrization in the designated source half-band. -/
def halfBandEndSource (i : ι) (l : LevelInterval (r i)) (b : Bool)
    (t : unitInterval) : BandAttachment F :=
  rightPoint _ _ ⟨i, b, l, unitInterval.symm t⟩

theorem halfBandEndSource_continuous (i : ι) (l : LevelInterval (r i)) (b : Bool) :
    Continuous (halfBandEndSource F i l b) :=
  continuous_quot_mk.comp (continuous_inr.comp
    (continuous_sigmaMk.comp (continuous_const.prodMk
      (continuous_const.prodMk unitInterval.continuous_symm))))

theorem halfBandEndSource_middle (i : ι) (l : LevelInterval (r i)) (b : Bool) :
    halfBandEndSource F i l b 0 = bandMiddleSource F i b l := by
  change rightPoint _ _ ⟨i, b, l, unitInterval.symm 0⟩ = bandMiddleSource F i b l
  rw [unitInterval.symm_zero] <;> rfl

theorem halfBandEndSource_image
    (hR : ∀ i t u, (F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1)
    (i : ι) (l : LevelInterval (r i)) (b : Bool) (t : unitInterval) :
    attachedBandMap F hR (halfBandEndSource F i l b t) = includeComplex (halfBandEndPath F i l b t) :=
  rfl

/-- A path along a transverse half-end lifts into its labelled copy.
At the middle point the lift has precisely that copy's depth-one label. -/
theorem exists_labelled_halfBand_end_lift
    (hF : ∀ i t u, chordSide (p i) (q i) (F i (t, u)).val = t.val)
    (hR : ∀ i t u, (F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1)
    (hr : ∀ i, 0 < r i) (s : ι → Bool) (i : ι) (b : Bool)
    {x y : ℂ} (a : Path x y) (ha : range a ⊆ frontierPiece F s (some (i, b))) :
    ∃ f : unitInterval → BandAttachment F, Continuous f ∧
      (∀ u, attachedBandMap F hR (f u) = includeComplex (a u)) ∧
      ∀ u, a u = (F i (extremeLevel (hr i) (s i), bandMiddle)).val →
        f u = bandMiddleSource F i b (extremeLevel (hr i) (s i)) := by
  let l := extremeLevel (hr i) (s i)
  let H := halfBandEndPath F i l b
  let E := pathCoordinate H (halfBandEndPath_injective F i l b)
  have hH : range H = frontierPiece F s (some (i, b)) := halfBandEndPath_range F hF hr s i b
  let z (u : unitInterval) : range H := ⟨a u, by rw [hH]; exact ha (mem_range_self u)⟩
  have hz : Continuous z := a.continuous.subtype_mk _
  let f := halfBandEndSource F i l b ∘ E.symm ∘ z
  have he (u : unitInterval) : H (E.symm (z u)) = a u :=
    (pathCoordinate_val H (halfBandEndPath_injective F i l b) (E.symm (z u))).symm.trans
      (congrArg (fun w : range H => w.val) (E.apply_symm_apply (z u)))
  refine ⟨f, (halfBandEndSource_continuous F i l b).comp (E.symm.continuous.comp hz), ?_, ?_⟩
  · intro u
    exact (halfBandEndSource_image F hR i l b (E.symm (z u))).trans (congrArg includeComplex (he u))
  · intro u hu
    have ht : E.symm (z u) = 0 := halfBandEndPath_injective F i l b
      ((he u).trans (hu.trans H.source.symm))
    change halfBandEndSource F i l b (E.symm (z u)) = _
    rw [ht, halfBandEndSource_middle]

end Bolza.CutMeshPlanarNormalHalfBandEndSource
