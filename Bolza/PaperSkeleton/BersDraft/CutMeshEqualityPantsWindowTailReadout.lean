/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4AnnulusForestSlotCoordinates
public import Bolza.G4AnnulusSlotIncidence
public import Bolza.G4AnnulusWindowExtremeLevels
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsWindowTailReadout

open Set Metric Function
open CutMeshPlanarNormalAllChamberArcs CutMeshPlanarNormalBandAttachmentFibres
open CutMeshPlanarNormalBandHalfPatches (extremeLevel)
open CutMeshPlanarNormalChamberSourceDisk CutMeshPlanarNormalDiskChambers
open CutMeshPlanarNormalFiniteDiskAssembly CutMeshPlanarNormalFiniteDiskCharts
open CutMeshPlanarNormalLevelWindow CutMeshPlanarNormalNormalizedChamberDisk
open CutMeshPlanarNormalNormalizedSectorSource CutMeshPlanarNormalSourceDiskForestWindow
open G4AnnulusForestSlotCoordinates G4AnnulusMarkedWindowPasting
open G4AnnulusNormalizedRadialSide G4AnnulusRadialTailParameters G4AnnulusSlotIncidence
open G4AnnulusWindowExtremeLevels

variable {ι : Type} [Finite ι] {p q : ι → ℂ} {r : ι → ℝ}
variable {F : ∀ i, (LevelInterval (r i) × unitInterval) ≃ₜ ↥(closedBand (p i) (q i) (r i))}
variable {hr : ∀ i, 0 < r i}
variable {hR : ∀ i t u, (F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1}
variable {orders : ChamberOrders F hr} {capped : ChamberIndex p q r → Bool}
variable {A : ChamberSourceDisk hR orders capped}
variable {g : ChamberSector orders → unitInterval → unitInterval} {hm : ∀ j, Monotone (g j)}

private theorem tailRadius_surjective (side : Bool) : Surjective (tailRadius side) := by
  intro t
  cases side
  · let u : unitInterval := ⟨t.val / 4, by linarith only [t.property.1], by linarith only [t.property.2]⟩
    have hu : u ≤ quarterLeft := by
      change t.val / 4 ≤ 1 / 4
      linarith only [t.property.2]
    refine ⟨⟨u, hu⟩, Subtype.ext ?_⟩
    change 4 * (t.val / 4) = t.val
    linarith
  · let u : unitInterval := ⟨1 - t.val / 4, by linarith only [t.property.2], by linarith only [t.property.1]⟩
    have hu : quarterRight ≤ u := by
      change 3 / 4 ≤ 1 - t.val / 4
      linarith only [t.property.2]
    refine ⟨⟨u, hu⟩, Subtype.ext ?_⟩
    change 4 * (1 - (1 - t.val / 4)) = t.val
    linarith

private theorem radial_outer (N : NormalizedChamberDisk A g hm)
    (j : ChamberSector orders) (u : unitInterval) :
    radialSide N j u 1 = familyBasePoint N.attach (N.attach.baseArc j u) := by
  change familyPatchPoint N.attach j (normalizedSectorOuter (g j) (hm j) (capped j.1) u) = _
  rw [← N.patchArc_eq]
  symm
  exact Quot.sound ⟨(j, u), rfl, rfl⟩

private theorem radial_eq_of_same_source_outer (N : NormalizedChamberDisk A g hm)
    {j k : ChamberSector orders} {u v : unitInterval}
    (h : radialSide N j u 1 = radialSide N k v 1) (t : unitInterval) :
    radialSide N j u t = radialSide N k v t := by
  have hj := radialSide_contact_sector N h
  subst k
  rcases ((radialSide_contact_same N j 1 u 1 v).mp h).2 with ⟨hz, _⟩ | ⟨_, hv⟩
  · exact (one_ne_zero hz).elim
  · rw [hv]

private theorem extremeLevel_eq_tailCorner {i : ι} (L : LevelInterval (r i) ≃ₜ QuarterWindow)
    (side : Bool) : ∃ a, L.symm (tailCorner a) = extremeLevel (hr i) side := by
  obtain ⟨b, hl, hu⟩ := window_endpoints_are_extreme_levels (hr i) L
  cases b <;> cases side
  · exact ⟨false, hl⟩
  · exact ⟨true, hu⟩
  · exact ⟨true, hu⟩
  · exact ⟨false, hl⟩

/-- Same-level opposite window ends are the two original forest arcs
at the same tail parameter, including both its inner and outer limits. -/
theorem paired_radials_on_original_tails (N : NormalizedChamberDisk A g hm)
    (i : ι) (L : LevelInterval (r i) ≃ₜ QuarterWindow) (W : ∀ b, ForestSlot N i b L)
    (side bit : Bool) (j k : ChamberSector orders) (u v t : unitInterval)
    (hj : N.attach.baseArc j u = bandMiddleSource F i bit (extremeLevel (hr i) side))
    (hk : N.attach.baseArc k v = bandMiddleSource F i (!bit) (extremeLevel (hr i) side)) :
    ∃ w : unitInterval, radialSide N j u t = (W bit).arc w ∧
      radialSide N k v t = (W (!bit)).arc w := by
  obtain ⟨a, ha⟩ := extremeLevel_eq_tailCorner L side
  obtain ⟨z, hz⟩ := tailRadius_surjective a t
  have houter (b : Bool) (l : ChamberSector orders) (x : unitInterval)
      (he : N.attach.baseArc l x = bandMiddleSource F i b (extremeLevel (hr i) side)) :
      radialSide N l x 1 = radialSide N ((W b).sector a) ((W b).angle a) 1 := by
    rw [radial_outer N l x, he, (W b).corner a, markedForestWindow, ha]
  refine ⟨z.val, ?_, ?_⟩
  · rw [(W bit).tail a z, hz]
    exact radial_eq_of_same_source_outer N (houter bit j u hj) t
  · rw [(W (!bit)).tail a z, hz]
    exact radial_eq_of_same_source_outer N (houter (!bit) k v hk) t

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsWindowTailReadout
