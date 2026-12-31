/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4AnnulusSlotIncidence
public import Bolza.G4AnnulusCuffOpenCompression
public import Bolza.G4AnnulusSectorTurn
public import Bolza.CutMeshPlanarNormalSlotAngle
public import Bolza.CutMeshPlanarNormalRimEndpoints

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AnnulusCuffSlotSeparation

open Set Metric Function Topology
open ThinPartFermi (Plane)
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshEqualityPantsArcAttachment (Disk)
open PaperSkeleton.BersDraft.CutMeshEqualityPantsDisk PaperSkeleton.BersDraft.CutMeshEqualityPantsEdgeInterval
open PaperSkeleton.BersDraft.CutMeshEqualityPantsCircleInterval
open PaperSkeleton.BersDraft.CutMeshEqualityPantsTreeMarks
open CutMeshPlanarNormalAllChamberArcs CutMeshPlanarNormalChamberSourceDisk
open CutMeshPlanarNormalChamberRunPasting CutMeshPlanarNormalChamberSectorOrder
open CutMeshPlanarNormalCircleChords CutMeshPlanarNormalCuffAngularLength
open CutMeshPlanarNormalDiskChambers CutMeshPlanarNormalForestWindows CutMeshPlanarNormalLevelWindow
open CutMeshPlanarNormalBridgeRim CutMeshPlanarNormalRim CutMeshPlanarNormalSlotAngle
open CutMeshPlanarNormalMarkedCircle
open CutMeshPlanarNormalNormalizedChamberDisk
open G4AnnulusCuffOpenCompression G4AnnulusNormalizedRadialSide G4AnnulusSectorTurn
open G4AnnulusSlotIncidence

variable {Y : Type} [TopologicalSpace Y] {v e f b : ℕ}
variable {K : CWComplex (univ : Set Y)} {M : SurfaceMesh v e f b} {removed : Finset (Fin e)}
variable {ι : Type} [Finite ι] {p q : ι → ℂ} {r : ι → ℝ}
variable {F : ∀ i, (LevelInterval (r i) × unitInterval) ≃ₜ ↥(closedBand (p i) (q i) (r i))}
variable {hr : ∀ i, 0 < r i}
variable {hR : ∀ i t u, (F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1}
variable {orders : ChamberOrders F hr} {capped : ChamberIndex p q r → Bool}
variable {A : ChamberSourceDisk hR orders capped}
variable {g : ChamberSector orders → unitInterval → unitInterval} {hm : ∀ j, Monotone (g j)}
variable {I : Type} [Fintype I] [Nonempty I]

private theorem open_cuff_contact_angle (N : NormalizedChamberDisk A g hm)
    (j : ChamberSector orders) (hj : capped j.1 = true)
    (a d : I → unitInterval) (had : ∀ i, a i < d i) (i : I)
    (θ u : unitInterval → unitInterval) (hg : g j = cuffAngle a d had ∘ θ)
    (hc : Continuous (θ ∘ u)) (hi : Injective (g j ∘ u)) (hrange : range (θ ∘ u) = Icc (a i) (d i))
    {s t : unitInterval} (h₀ : s ≠ 0) (h₁ : s ≠ 1)
    (he : radialSide N j (u s) 0 = radialSide N j t 0) : θ (u s) = θ t := by
  have hI : Injective (θ ∘ u) := by
    intro x y h
    apply hi
    simpa only [hg, Function.comp_apply] using congrArg (cuffAngle a d had) h
  have hbound (x : unitInterval) : a i ≤ (θ ∘ u) x ∧ (θ ∘ u) x ≤ d i := by
    have hx := mem_range_self (f := θ ∘ u) x
    rw [hrange] at hx
    exact hx
  have hx := open_value_between hc hI hbound h₀ h₁
  rcases ((radialSide_contact_same N j _ _ _ _).mp he).2 with ⟨_, hfalse | h⟩ | ⟨hzero, _⟩
  · rw [hj] at hfalse
    cases hfalse
  · simp only [hg, Function.comp_apply] at h
    exact cuffAngle_eq_of_interior a d had i hx h
  · exact (hzero rfl).elim

/-- Distinct original cuff slots stay separated at open parameters on a
single sector. On different sectors use radialSide_contact_sector. -/
theorem open_cuffSlots_separated (N : NormalizedChamberDisk A g hm)
    (j : ChamberSector orders) (hj : capped j.1 = true)
    (a d : I → unitInterval) (had : ∀ i, a i < d i) (i : I)
    (u w : unitInterval → unitInterval)
    (R : CellRealization K M) (E : TreeCut R removed ≃ₜ Disk)
    (hE : ∀ x : TreeCut R removed, (E x).val ∈ sphere (0 : Plane) 1 ↔ x ∈ retainedRim R removed)
    (p₀ p₁ : RetainedSlot M removed) (hne : p₀ ≠ p₁)
    (hg : g j = cuffAngle a d had ∘ sectorTurn (orders j.1).marks j.2 ∘ A.angleChart j)
    (hc : Continuous u) (hi : Injective (g j ∘ u))
    (hrange : range (sectorTurn (orders j.1).marks j.2 ∘ A.angleChart j ∘ u) = Icc (a i) (d i))
    (hread₀ : ∀ t, ((orders j.1).chart (circlePoint (A.angleChart j (u t)).val)).val =
      roundSlot R E hE p₀ (edgeInterval.symm t))
    (hread₁ : ∀ t, ((orders j.1).chart (circlePoint (A.angleChart j (w t)).val)).val =
      roundSlot R E hE p₁ (edgeInterval.symm t))
    {s t : unitInterval} (h₀ : s ≠ 0) (h₁ : s ≠ 1) :
    radialSide N j (u s) 0 ≠ radialSide N j (w t) 0 := by
  intro he
  let θ := sectorTurn (orders j.1).marks j.2 ∘ A.angleChart j
  have hθ : Continuous θ :=
    (sectorTurn_continuous (orders j.1).marks j.2).comp (A.angleChart j).continuous
  have hangle := open_cuff_contact_angle N j hj a d had i θ u hg (hθ.comp hc) hi hrange h₀ h₁ he
  have hcoord : A.angleChart j (u s) = A.angleChart j (w t) :=
    (sectorTurn_strictMono (orders j.1).marks j.2).injective hangle
  have hround : roundSlot R E hE p₀ (edgeInterval.symm s) =
      roundSlot R E hE p₁ (edgeInterval.symm t) := by
    rw [← hread₀, ← hread₁, hcoord]
  rw [← roundPoint_slotAngle, ← roundPoint_slotAngle] at hround
  have hcirc := roundPoint_injective hround
  have hcut := congrArg (fromCircle R E) hcirc
  rw [fromCircle_slotAngle, fromCircle_slotAngle] at hcut
  exact hne (Subtype.ext (cutSide_open_disjoint R p₀.property h₀ h₁ _ hcut))

end Bolza.G4AnnulusCuffSlotSeparation
