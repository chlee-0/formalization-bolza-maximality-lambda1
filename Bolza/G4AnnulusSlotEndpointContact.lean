/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4AnnulusForestSlotCoordinates
public import Bolza.G4AnnulusSlotIncidence
public import Bolza.CutMeshPlanarNormalCuffAngularLength

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AnnulusSlotEndpointContact

open Set Metric
open CutMeshPlanarNormalAllChamberArcs CutMeshPlanarNormalChamberSourceDisk
open CutMeshPlanarNormalCuffAngularLength CutMeshPlanarNormalDiskChambers
open CutMeshPlanarNormalLevelWindow CutMeshPlanarNormalNormalizedChamberDisk
open G4AnnulusForestSlotCoordinates G4AnnulusNormalizedRadialSide G4AnnulusSlotIncidence

variable {ι : Type} [Finite ι] {p q : ι → ℂ} {r : ι → ℝ}
variable {F : ∀ i, (LevelInterval (r i) × unitInterval) ≃ₜ ↥(closedBand (p i) (q i) (r i))}
variable {hr : ∀ i, 0 < r i}
variable {hR : ∀ i t u, (F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1}
variable {orders : ChamberOrders F hr} {capped : ChamberIndex p q r → Bool}
variable {A : ChamberSourceDisk hR orders capped}
variable {g : ChamberSector orders → unitInterval → unitInterval} {hm : ∀ j, Monotone (g j)}
variable {N : NormalizedChamberDisk A g hm}

/-- Endpoint contact stays in one sector. Its inner side is either a
filled tip or compared by the same compressed cuff coordinate. -/
theorem innerSlot_contact_iff (N : NormalizedChamberDisk A g hm)
    (j k : ChamberSector orders) (u v : unitInterval) :
    radialSide N j u 0 = radialSide N k v 0 ↔
      j = k ∧ (capped j.1 = false ∨ g j u = g j v) := by
  constructor
  · intro h
    have hj := radialSide_contact_sector N h
    subst k
    rcases ((radialSide_contact_same N j _ _ _ _).mp h).2 with h | h
    · exact ⟨rfl, h.2⟩
    · exact (h.1 rfl).elim
  · rintro ⟨rfl, h⟩
    exact (radialSide_contact_same N j _ _ _ _).mpr ⟨rfl, Or.inl ⟨rfl, h⟩⟩

theorem forestSlot_endpoints_contact_iff {i k : ι} {bit bit' : Bool}
    {L : LevelInterval (r i) ≃ₜ QuarterWindow} {L' : LevelInterval (r k) ≃ₜ QuarterWindow}
    (S : ForestSlot N i bit L) (T : ForestSlot N k bit' L') (a b : Bool) :
    S.arc (if a then 1 else 0) = T.arc (if b then 1 else 0) ↔
      S.sector a = T.sector b ∧
        (capped (S.sector a).1 = false ∨ g (S.sector a) (S.angle a) = g (S.sector a) (T.angle b)) := by
  rw [S.endpoints a, T.endpoints b, innerSlot_contact_iff]

/-- In a capped sector, two ordered inner marks meet precisely when
their intervening angular interval crosses no open cuff interval. -/
theorem capped_innerSlot_contact_iff {I : Type} [Fintype I] [Nonempty I]
    (N : NormalizedChamberDisk A g hm) (j : ChamberSector orders) (hj : capped j.1 = true)
    (a d : I → unitInterval) (had : ∀ i, a i < d i) (θ : unitInterval → unitInterval)
    (hg : g j = cuffAngle a d had ∘ θ) (u v : unitInterval) (huv : θ u < θ v) :
    radialSide N j u 0 = radialSide N j v 0 ↔ ∀ i, d i ≤ θ u ∨ θ v ≤ a i := by
  have h : radialSide N j u 0 = radialSide N j v 0 ↔ g j u = g j v := by
    rw [innerSlot_contact_iff, hj]
    simp
  rw [h, hg]
  exact cuffAngle_eq_iff a d had huv

end Bolza.G4AnnulusSlotEndpointContact
