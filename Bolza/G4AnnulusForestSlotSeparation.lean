/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4AnnulusForestSlotCoordinates
public import Bolza.G4AnnulusSlotIncidence

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AnnulusForestSlotSeparation

open Metric Function
open CutMeshPlanarNormalAllChamberArcs CutMeshPlanarNormalChamberSourceDisk
open CutMeshPlanarNormalDiskChambers CutMeshPlanarNormalLevelWindow
open CutMeshPlanarNormalNormalizedChamberDisk
open G4AnnulusForestSlotCoordinates G4AnnulusSlotIncidence G4AnnulusNormalizedRadialSide

variable {ι : Type} [Finite ι] {p q : ι → ℂ} {r : ι → ℝ}
variable {F : ∀ i, (LevelInterval (r i) × unitInterval) ≃ₜ ↥(closedBand (p i) (q i) (r i))}
variable {hr : ∀ i, 0 < r i}
variable {hR : ∀ i t u, (F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1}
variable {orders : ChamberOrders F hr} {capped : ChamberIndex p q r → Bool}
variable {A : ChamberSourceDisk hR orders capped}
variable {g : ChamberSector orders → unitInterval → unitInterval} {hm : ∀ j, Monotone (g j)}
variable {N : NormalizedChamberDisk A g hm}

theorem forestSlot_injective {i : ι} {bit : Bool} {L : LevelInterval (r i) ≃ₜ QuarterWindow}
    (S : ForestSlot N i bit L) : Injective S.arc := by
  intro s t he
  rcases forestSlot_parameter_cases s with ⟨z, rfl⟩ | ⟨a, x, rfl, hx⟩ <;>
    rcases forestSlot_parameter_cases t with ⟨w, rfl⟩ | ⟨b, y, rfl, hy⟩
  · rw [S.middle z, S.middle w] at he
    have hzw := (markedForestWindow_contact N he).2.2
    exact congrArg windowParameter (L.symm.injective (Subtype.ext hzw))
  · rw [S.middle z, S.tail b y] at he
    exact (markedForestWindow_ne_radialSide N _ _ _ _ _ _ hy he).elim
  · rw [S.tail a x, S.middle w] at he
    exact (markedForestWindow_ne_radialSide N _ _ _ _ _ _ hx he.symm).elim
  · rw [S.tail a x, S.tail b y] at he
    have hab := S.sector_injective (radialSide_contact_sector N he)
    subst b
    have hxy := (radialSide_contact_same N (S.sector a) _ _ _ _).mp he
    exact congrArg Subtype.val (tailRadius_injective a hxy.1)

/-- Away from the endpoints, a forest arc can only meet the forest arc
with the same band and the same half. The statement includes the two corners. -/
theorem forestSlot_contact_of_open {i k : ι} {bit bit' : Bool}
    {L : LevelInterval (r i) ≃ₜ QuarterWindow} {L' : LevelInterval (r k) ≃ₜ QuarterWindow}
    (S : ForestSlot N i bit L) (T : ForestSlot N k bit' L')
    {s t : unitInterval} (h₀ : s ≠ 0) (h₁ : s ≠ 1) (he : S.arc s = T.arc t) :
    i = k ∧ bit = bit' := by
  rcases forestSlot_parameter_cases s with ⟨z, rfl⟩ | ⟨a, x, rfl, hx⟩ <;>
    rcases forestSlot_parameter_cases t with ⟨w, rfl⟩ | ⟨b, y, rfl, hy⟩
  · rw [S.middle z, T.middle w] at he
    have h := markedForestWindow_contact N he
    exact ⟨h.1, h.2.1⟩
  · rw [S.middle z, T.tail b y] at he
    exact (markedForestWindow_ne_radialSide N _ _ _ _ _ _ hy he).elim
  · rw [S.tail a x, T.middle w] at he
    exact (markedForestWindow_ne_radialSide N _ _ _ _ _ _ hx he.symm).elim
  · rw [S.tail a x, T.tail b y] at he
    have hsector := radialSide_contact_sector N he
    have he' : radialSide N (S.sector a) (S.angle a) (tailRadius a x) =
        radialSide N (S.sector a) (T.angle b) (tailRadius b y) := by
      exact he.trans (congrArg (fun j => radialSide N j (T.angle b) (tailRadius b y)) hsector.symm)
    have hxy := ((radialSide_contact_same N (S.sector a) _ _ _ _).mp he').2
    have hangle : S.angle a = T.angle b := by
      rcases hxy with ⟨hz, _⟩ | ⟨_, h⟩
      · exact ((tailRadius_zero_endpoint hz).elim h₀ h₁).elim
      · exact h
    have hjoin : radialSide N (S.sector a) (S.angle a) 1 =
        radialSide N (T.sector b) (T.angle b) 1 :=
      congrArg₂ (fun j u => radialSide N j u 1) hsector hangle
    rw [S.corner a, T.corner b] at hjoin
    have h := markedForestWindow_contact N hjoin
    exact ⟨h.1, h.2.1⟩

/-- The only contact between a forest arc and an inner sector side is at
an original forest endpoint. This applies in particular to every cuff slot. -/
theorem forestSlot_inner_contact {i : ι} {bit : Bool} {L : LevelInterval (r i) ≃ₜ QuarterWindow}
    (S : ForestSlot N i bit L) (j : ChamberSector orders) (u : unitInterval) {t : unitInterval}
    (he : S.arc t = radialSide N j u 0) : t = 0 ∨ t = 1 := by
  rcases forestSlot_parameter_cases t with ⟨z, rfl⟩ | ⟨a, x, rfl, _⟩
  · rw [S.middle z] at he
    exact (markedForestWindow_ne_radialSide N _ _ _ _ _ _ zero_ne_one he).elim
  · rw [S.tail a x] at he
    have hj := radialSide_contact_sector N he
    have he' := he.trans (congrArg (fun k => radialSide N k u 0) hj.symm)
    exact tailRadius_zero_endpoint ((radialSide_contact_same N (S.sector a) _ _ _ _).mp he').1

end Bolza.G4AnnulusForestSlotSeparation
