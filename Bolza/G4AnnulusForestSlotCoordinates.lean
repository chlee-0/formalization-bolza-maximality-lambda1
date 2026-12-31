/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4AnnulusNormalizedForestSlot
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AnnulusForestSlotCoordinates

open Set Metric Function
open ThinPartFermi (Plane)
open CutMeshPlanarNormalAllChamberArcs CutMeshPlanarNormalChamberSourceDisk
open CutMeshPlanarNormalChordLine CutMeshPlanarNormalDiskChambers
open CutMeshPlanarNormalLevelWindow CutMeshPlanarNormalNormalizedChamberDisk
open CutMeshPlanarNormalSourceDiskForestWindow
open G4AnnulusMarkedWindowPasting G4AnnulusNormalizedRadialSide
open G4AnnulusNormalizedForestSlot G4AnnulusRadialTailParameters

variable {ι : Type} {p q : ι → ℂ} {r : ι → ℝ}
variable {F : ∀ i, (LevelInterval (r i) × unitInterval) ≃ₜ ↥(closedBand (p i) (q i) (r i))}
variable {hr : ∀ i, 0 < r i}
variable {hR : ∀ i t u, (F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1}
variable {orders : ChamberOrders F hr} {capped : ChamberIndex p q r → Bool}
variable {A : ChamberSourceDisk hR orders capped}
variable {g : ChamberSector orders → unitInterval → unitInterval} {hm : ∀ j, Monotone (g j)}

def TailDomain : Bool → Set unitInterval
  | false => Iic quarterLeft
  | true => Ici quarterRight

def tailRadius : (b : Bool) → TailDomain b → unitInterval
  | false => lowerTailRadius
  | true => upperTailRadius

def tailCorner : Bool → QuarterWindow
  | false => ⟨1 / 4, le_rfl, by norm_num⟩
  | true => ⟨3 / 4, by norm_num, le_rfl⟩

private def cornerTail : (b : Bool) → TailDomain b
  | false => ⟨quarterLeft, le_rfl⟩
  | true => ⟨quarterRight, le_rfl⟩

theorem tailRadius_injective (b : Bool) : Injective (tailRadius b) := by
  cases b
  · exact lowerTailRadius_properties.2.1
  · exact upperTailRadius_properties.2.1

private theorem corner_radius (b : Bool) : tailRadius b (cornerTail b) = 1 := by
  cases b
  · exact lowerTailRadius_properties.2.2.2
  · exact upperTailRadius_properties.2.2.1

theorem tailRadius_zero_endpoint {b : Bool} {s : TailDomain b} (hs : tailRadius b s = 0) :
    s.val = 0 ∨ s.val = 1 := by
  cases b
  · exact Or.inl (congrArg Subtype.val
      (tailRadius_injective false (hs.trans lowerTailRadius_properties.2.2.1.symm)))
  · exact Or.inr (congrArg Subtype.val
      (tailRadius_injective true (hs.trans upperTailRadius_properties.2.2.2.symm)))

/-- Coordinates of a full forest arc, with its two corner identifications. -/
structure ForestSlot (N : NormalizedChamberDisk A g hm)
    (i : ι) (bit : Bool) (L : LevelInterval (r i) ≃ₜ QuarterWindow) where
  arc : unitInterval → N.Source
  sector : Bool → ChamberSector orders
  angle : Bool → unitInterval
  distinct : (sector false).1 ≠ (sector true).1
  angle_end : ∀ b, angle b = 0 ∨ angle b = 1
  continuous : Continuous arc
  rim : ∀ t, (N.disk (arc t)).val ∈ sphere (0 : Plane) 1
  middle : ∀ z, arc (windowParameter z) = markedForestWindow N i bit L z
  tail : ∀ b (t : TailDomain b), arc t.val = radialSide N (sector b) (angle b) (tailRadius b t)

theorem ForestSlot.corner {N : NormalizedChamberDisk A g hm}
    {i : ι} {bit : Bool} {L : LevelInterval (r i) ≃ₜ QuarterWindow} (S : ForestSlot N i bit L)
    (b : Bool) : radialSide N (S.sector b) (S.angle b) 1 = markedForestWindow N i bit L (tailCorner b) := by
  have ht : (cornerTail b).val = windowParameter (tailCorner b) := by cases b <;> rfl
  have h := S.tail b (cornerTail b)
  rw [corner_radius b, ht, S.middle (tailCorner b)] at h
  exact h.symm

/-- The native forest endpoints are the inner ends of the two radial sides. -/
theorem ForestSlot.endpoints {N : NormalizedChamberDisk A g hm}
    {i : ι} {bit : Bool} {L : LevelInterval (r i) ≃ₜ QuarterWindow} (S : ForestSlot N i bit L)
    (b : Bool) :
    S.arc (if b then 1 else 0) = radialSide N (S.sector b) (S.angle b) 0 := by
  cases b
  · have h := S.tail false ⟨0, quarterLeft.property.1⟩
    exact h.trans (congrArg (radialSide N (S.sector false) (S.angle false))
      lowerTailRadius_properties.2.2.1)
  · have h := S.tail true ⟨1, quarterRight.property.2⟩
    exact h.trans (congrArg (radialSide N (S.sector true) (S.angle true))
      upperTailRadius_properties.2.2.2)

theorem ForestSlot.sector_injective {N : NormalizedChamberDisk A g hm}
    {i : ι} {bit : Bool} {L : LevelInterval (r i) ≃ₜ QuarterWindow} (S : ForestSlot N i bit L) :
    Injective S.sector := by
  intro a b h
  cases a <;> cases b
  · rfl
  · exact (S.distinct (congrArg (fun j : ChamberSector orders => j.1) h)).elim
  · exact (S.distinct (congrArg (fun j : ChamberSector orders => j.1) h.symm)).elim
  · rfl

/-- Assign the corners to the closed middle piece. Both remaining tails have radius below one. -/
theorem forestSlot_parameter_cases (x : unitInterval) :
    (∃ z : QuarterWindow, windowParameter z = x) ∨
      ∃ (b : Bool) (t : TailDomain b), t.val = x ∧ tailRadius b t ≠ 1 := by
  have strictTail (b : Bool) (t : TailDomain b) (ht : t.val ≠ (cornerTail b).val) :
      tailRadius b t ≠ 1 := fun h =>
    ht (congrArg Subtype.val (tailRadius_injective b (h.trans (corner_radius b).symm)))
  rcases lt_or_ge x quarterLeft with hl | hl
  · exact Or.inr ⟨false, ⟨x, hl.le⟩, rfl, strictTail false ⟨x, hl.le⟩ hl.ne⟩
  rcases lt_or_ge quarterRight x with hu | hu
  · exact Or.inr ⟨true, ⟨x, hu.le⟩, rfl, strictTail true ⟨x, hu.le⟩ hu.ne'⟩
  exact Or.inl ⟨⟨x.val, hl, hu⟩, Subtype.ext rfl⟩

theorem exists_forestSlot [Finite ι] (N : NormalizedChamberDisk A g hm)
    (hlevel : ∀ i t u, chordSide (p i) (q i) (F i (t, u)).val = t.val)
    (hd : Pairwise fun i j => Disjoint (closedBand (p i) (q i) (r i)) (closedBand (p j) (q j) (r j)))
    (hpq : ∀ i, p i ≠ q i) (hg : ∀ j, Continuous (g j))
    (i : ι) (bit : Bool) (L : LevelInterval (r i) ≃ₜ QuarterWindow) :
    Nonempty (ForestSlot N i bit L) := by
  obtain ⟨j, k, u, v, a, hjk, hu, hv, hc, hRim, hL, hM, hU, _, _⟩ :=
    exists_normalized_forest_slot N hlevel hd hpq hg i bit L
  let sector : Bool → ChamberSector orders | false => j | true => k
  let angle : Bool → unitInterval | false => u | true => v
  refine ⟨⟨a, sector, angle, hjk, ?_, hc, hRim, hM, ?_⟩⟩
  · intro b
    cases b
    · exact hu
    · exact hv
  · intro b t
    cases b
    · exact hL t
    · exact hU t

end Bolza.G4AnnulusForestSlotCoordinates
