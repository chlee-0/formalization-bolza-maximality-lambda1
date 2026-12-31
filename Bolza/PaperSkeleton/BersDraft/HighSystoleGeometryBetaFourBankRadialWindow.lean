/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankActualDisk
public import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankSourceMarks
public import Bolza.G4AnnulusForestSlotSeparation
public import Bolza.G4AnnulusWindowExtremeLevels
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankRadialWindow

open Metric Model Geodesics
open TorusTwoHoledCutMeshCore
open CutMeshPlanarNormalBandAttachmentFibres
open CutMeshPlanarNormalBandHalfPatches (extremeLevel)
open CutMeshPlanarNormalBandWindowMatch CutMeshPlanarNormalChamberSourceDisk
open CutMeshPlanarNormalFiniteDiskAssembly CutMeshPlanarNormalLevelWindow
open CutMeshPlanarNormalNormalizedChamberDisk CutMeshPlanarNormalNormalizedSectorSource
open CutMeshPlanarNormalSourceDiskForestWindow
open G4AnnulusForestSlotCoordinates G4AnnulusMarkedWindowPasting G4AnnulusNormalizedRadialSide
open G4AnnulusRadialTailParameters G4AnnulusSlotIncidence G4AnnulusWindowExtremeLevels
open HighSystoleGeometryBetaFourBankActualDisk HighSystoleGeometryBetaFourBankChambers

variable {S : GenusTwo} {c₀ α : SimpleGeodesic S.val} {D : Pieces c₀ α} {k : Fin D.count}
variable {T : PieceMesh D k} {removed : Finset (Fin T.e)}
variable {B : FourBankChambers T removed} {F : FourBankRectangles B}
variable {hR : ∀ i t u, (F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1}
variable {orders : FourBankChamberOrders B F} {capped : FourBankChamberIndex B → Bool}
variable {A : ChamberSourceDisk hR orders capped}
variable {g : ChamberSector orders → unitInterval → unitInterval} {hm : ∀ j, Monotone (g j)}

private theorem tail_radius_surjective (b : Bool) : Function.Surjective (tailRadius b) := by
  intro t
  cases b
  · let u : unitInterval := ⟨t.val / 4, by linarith only [t.property.1], by linarith only [t.property.2]⟩
    have hu : u ≤ quarterLeft := by
      change t.val / 4 ≤ (1 / 4 : ℝ)
      linarith only [t.property.2]
    refine ⟨⟨u, hu⟩, Subtype.ext ?_⟩
    change 4 * (t.val / 4) = t.val
    linarith
  · let u : unitInterval := ⟨1 - t.val / 4, by linarith only [t.property.2], by linarith only [t.property.1]⟩
    have hu : quarterRight ≤ u := by
      change (3 / 4 : ℝ) ≤ 1 - t.val / 4
      linarith only [t.property.2]
    refine ⟨⟨u, hu⟩, Subtype.ext ?_⟩
    change 4 * (1 - (1 - t.val / 4)) = t.val
    linarith

private theorem corner_of_extreme {r : ℝ} (hr : 0 < r) (L : LevelInterval r ≃ₜ QuarterWindow)
    (c : Bool) : ∃ a : Bool, L.symm (tailCorner a) = extremeLevel hr c := by
  obtain ⟨b, h₀, h₁⟩ := window_endpoints_are_extreme_levels hr L
  cases b <;> cases c
  · exact ⟨false, h₀⟩
  · exact ⟨true, h₁⟩
  · exact ⟨true, h₁⟩
  · exact ⟨false, h₀⟩

private theorem radial_outer_eq_window (N : NormalizedChamberDisk A g hm)
    (j : ChamberSector orders) (u : unitInterval) (i : ForestLabel T removed) (b : Bool)
    (L : LevelInterval (B.window i).width ≃ₜ QuarterWindow) (z : QuarterWindow)
    (h : N.attach.baseArc j u = bandMiddleSource F i b (L.symm z)) :
    radialSide N j u 1 = markedForestWindow N i b L z := by
  change familyPatchPoint N.attach j (normalizedSectorOuter (g j) (hm j) (capped j.1) u) =
    familyBasePoint N.attach (bandMiddleSource F i b (L.symm z))
  rw [← N.patchArc_eq j u, ← h]
  symm
  exact Quot.sound ⟨(j, u), rfl, rfl⟩

private theorem radial_eq_of_same_outer_source (N : NormalizedChamberDisk A g hm)
    (j k : ChamberSector orders) (u v t : unitInterval)
    (h : radialSide N j u 1 = radialSide N k v 1) :
    radialSide N j u t = radialSide N k v t := by
  have hj := radialSide_contact_sector N h
  subst k
  rcases ((radialSide_contact_same N j 1 u 1 v).mp h).2 with hz | hu
  · exact (one_ne_zero hz.1).elim
  · rw [hu.2]

/-- Two rays attached to opposite copies of the same window end
are the two marked forest tails at one common slot parameter. -/
theorem four_bank_radial_window_pair (N : NormalizedChamberDisk A g hm)
    (i : ForestLabel T removed) (b c : Bool) (L : LevelInterval (B.window i).width ≃ₜ QuarterWindow)
    (W : ∀ bit, ForestSlot N i bit L) (j k : ChamberSector orders) (u v t : unitInterval)
    (h₁ : N.attach.baseArc j u = bandMiddleSource F i b (extremeLevel (B.window i).positive c))
    (h₂ : N.attach.baseArc k v = bandMiddleSource F i (!b) (extremeLevel (B.window i).positive c)) :
    ∃ x : unitInterval, radialSide N j u t = (W b).arc x ∧ radialSide N k v t = (W (!b)).arc x := by
  obtain ⟨a, ha⟩ := corner_of_extreme (B.window i).positive L c
  obtain ⟨x, hx⟩ := tail_radius_surjective a t
  have h₁' := radial_outer_eq_window N j u i b L (tailCorner a) (by rw [ha]; exact h₁)
  have h₂' := radial_outer_eq_window N k v i (!b) L (tailCorner a) (by rw [ha]; exact h₂)
  have hr₁ := radial_eq_of_same_outer_source N j ((W b).sector a) u ((W b).angle a) t
    (h₁'.trans ((W b).corner a).symm)
  have hr₂ := radial_eq_of_same_outer_source N k ((W (!b)).sector a) v ((W (!b)).angle a) t
    (h₂'.trans ((W (!b)).corner a).symm)
  exact ⟨x.val, hr₁.trans (hx ▸ ((W b).tail a x).symm), hr₂.trans (hx ▸ ((W (!b)).tail a x).symm)⟩

end Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankRadialWindow
