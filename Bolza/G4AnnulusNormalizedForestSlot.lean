/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4AnnulusNormalizedTailJoins
public import Bolza.G4AnnulusRadialTailParameters
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AnnulusNormalizedForestSlot

open Set Metric
open ThinPartFermi (Plane)
open CutMeshPlanarNormalAllChamberArcs CutMeshPlanarNormalChamberSourceDisk
open CutMeshPlanarNormalChordLine CutMeshPlanarNormalDiskChambers
open CutMeshPlanarNormalLevelWindow CutMeshPlanarNormalNormalizedChamberDisk
open CutMeshPlanarNormalSourceDiskForestWindow
open G4AnnulusMarkedWindowPasting G4AnnulusRadialTailParameters
open G4AnnulusNormalizedRadialSide G4AnnulusNormalizedTailJoins

variable {ι : Type} [Finite ι] {p q : ι → ℂ} {r : ι → ℝ}
variable {F : ∀ i, (LevelInterval (r i) × unitInterval) ≃ₜ ↥(closedBand (p i) (q i) (r i))}
variable {hr : ∀ i, 0 < r i}
variable {hR : ∀ i t u, (F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1}
variable {orders : ChamberOrders F hr} {capped : ChamberIndex p q r → Bool}
variable {A : ChamberSourceDisk hR orders capped}
variable {g : ChamberSector orders → unitInterval → unitInterval} {hm : ∀ j, Monotone (g j)}

/-- Paste the two actual radial sides to the marked forest window
in the normalized disk, preserving the closed slot parameter. -/
theorem exists_normalized_forest_slot (N : NormalizedChamberDisk A g hm)
    (hlevel : ∀ i t u, chordSide (p i) (q i) (F i (t, u)).val = t.val)
    (hd : Pairwise fun i j => Disjoint (closedBand (p i) (q i) (r i)) (closedBand (p j) (q j) (r j)))
    (hpq : ∀ i, p i ≠ q i) (hg : ∀ j, Continuous (g j))
    (i : ι) (bit : Bool) (L : LevelInterval (r i) ≃ₜ QuarterWindow) :
    ∃ (j k : ChamberSector orders) (u v : unitInterval) (a : unitInterval → N.Source),
      j.1 ≠ k.1 ∧ (u = 0 ∨ u = 1) ∧ (v = 0 ∨ v = 1) ∧ Continuous a ∧
      (∀ t, (N.disk (a t)).val ∈ sphere (0 : Plane) 1) ∧
      (∀ t : Iic quarterLeft, a t.val = radialSide N j u (lowerTailRadius t)) ∧
      (∀ t : QuarterWindow, a (windowParameter t) = markedForestWindow N i bit L t) ∧
      (∀ t : Ici quarterRight, a t.val = radialSide N k v (upperTailRadius t)) ∧
      a 0 = radialSide N j u 0 ∧ a 1 = radialSide N k v 0 := by
  obtain ⟨j, k, u, v, hjk, hu, hv, hcl, hcr, hrl, hrr, hjl, hjr⟩ :=
    exists_normalized_window_tail_joins N hlevel hd hpq hg i bit L
  obtain ⟨hmiddle, hmidRim⟩ := markedForestWindow_on_rim N hd i bit L
  let left : Iic quarterLeft → N.Source := radialSide N j u ∘ lowerTailRadius
  let right : Ici quarterRight → N.Source := radialSide N k v ∘ upperTailRadius
  have hleft :
      left ⟨quarterLeft, le_rfl⟩ = markedForestWindow N i bit L ⟨1 / 4, le_rfl, by norm_num⟩ := by
    simpa only [left, Function.comp_apply, lowerTailRadius_properties.2.2.2] using hjl
  have hright :
      right ⟨quarterRight, le_rfl⟩ = markedForestWindow N i bit L ⟨3 / 4, by norm_num, le_rfl⟩ := by
    simpa only [right, Function.comp_apply, upperTailRadius_properties.2.2.1] using hjr
  obtain ⟨a, ha, haL, haM, haR⟩ := exists_paste_marked_window left (markedForestWindow N i bit L) right
    (hcl.comp lowerTailRadius_properties.1) hmiddle.isEmbedding.continuous
    (hcr.comp upperTailRadius_properties.1) hleft hright
  refine ⟨j, k, u, v, a, hjk, hu, hv, ha, ?_, haL, haM, haR, ?_, ?_⟩
  · intro t
    rcases le_or_gt t quarterLeft with ht | ht
    · rw [haL ⟨t, ht⟩]
      exact hrl _
    rcases le_or_gt quarterRight t with ht' | ht'
    · rw [haR ⟨t, ht'⟩]
      exact hrr _
    · let s : QuarterWindow := ⟨t.val, ht.le, ht'.le⟩
      have hs : windowParameter s = t := Subtype.ext rfl
      rw [← hs, haM s]
      exact hmidRim s
  · simpa only [left, Function.comp_apply, lowerTailRadius_properties.2.2.1]
      using haL ⟨0, quarterLeft.property.1⟩
  · simpa only [right, Function.comp_apply, upperTailRadius_properties.2.2.2]
      using haR ⟨1, quarterRight.property.2⟩

end Bolza.G4AnnulusNormalizedForestSlot
