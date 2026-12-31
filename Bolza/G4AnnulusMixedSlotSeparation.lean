/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4AnnulusForestSlotSeparation
public import Bolza.G4AnnulusCuffOpenCompression

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AnnulusMixedSlotSeparation

open Set Metric Function
open CutMeshPlanarNormalAllChamberArcs CutMeshPlanarNormalChamberSourceDisk
open CutMeshPlanarNormalDiskChambers CutMeshPlanarNormalLevelWindow
open CutMeshPlanarNormalNormalizedChamberDisk
open G4AnnulusCuffOpenCompression G4AnnulusForestSlotCoordinates G4AnnulusForestSlotSeparation
open G4AnnulusNormalizedRadialSide G4AnnulusSlotIncidence

variable {ι : Type} [Finite ι] {p q : ι → ℂ} {r : ι → ℝ}
variable {F : ∀ i, (LevelInterval (r i) × unitInterval) ≃ₜ ↥(closedBand (p i) (q i) (r i))}
variable {hr : ∀ i, 0 < r i}
variable {hR : ∀ i t u, (F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1}
variable {orders : ChamberOrders F hr} {capped : ChamberIndex p q r → Bool}
variable {A : ChamberSourceDisk hR orders capped}
variable {g : ChamberSector orders → unitInterval → unitInterval} {hm : ∀ j, Monotone (g j)}
variable {N : NormalizedChamberDisk A g hm}

/-- An open cuff slot misses the entire forest slot, including both of
its endpoints. Only the original endpoint flags can meet. -/
theorem open_cuffSlot_ne_forestSlot {i : ι} {bit : Bool} {L : LevelInterval (r i) ≃ₜ QuarterWindow}
    (S : ForestSlot N i bit L) (j : ChamberSector orders) (hj : capped j.1 = true)
    (u : unitInterval → unitInterval) (hc : Continuous (g j ∘ u)) (hi : Injective (g j ∘ u))
    {s t : unitInterval} (h₀ : s ≠ 0) (h₁ : s ≠ 1) :
    radialSide N j (u s) 0 ≠ S.arc t := by
  intro he
  have hspan : g j (u s) ∈ Ioo (g j 0) (g j 1) := open_value_between hc hi
    (fun v => ⟨hm j (show (0 : unitInterval) ≤ u v from (u v).property.1),
      hm j (show u v ≤ (1 : unitInterval) from (u v).property.2)⟩) h₀ h₁
  have hend := forestSlot_inner_contact S j (u s) he.symm
  have ht : ∃ b : Bool, t = (if b then 1 else 0) :=
    hend.elim (fun h => ⟨false, h⟩) (fun h => ⟨true, h⟩)
  obtain ⟨b, rfl⟩ := ht
  rw [S.endpoints b] at he
  have hk := radialSide_contact_sector N he
  have he' := he.trans (congrArg (fun k => radialSide N k (S.angle b) 0) hk.symm)
  rcases ((radialSide_contact_same N j _ _ _ _).mp he').2 with ⟨_, hfalse | hang⟩ | ⟨hne, _⟩
  · rw [hj] at hfalse
    cases hfalse
  · rcases S.angle_end b with h | h
    · rw [h] at hang
      exact hspan.1.ne hang.symm
    · rw [h] at hang
      exact hspan.2.ne hang
  · exact hne rfl

end Bolza.G4AnnulusMixedSlotSeparation
