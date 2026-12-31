/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsInnerForestClasses

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsSectorClassReadout

open Set Metric Topology
open CutMeshBase CutMeshCellRealization CutMeshEqualityPantsDisk
open CutMeshEqualityPantsChamberTargets CutMeshEqualityPantsInnerForestClasses
open CutMeshEqualityPantsRadialClass
open CutMeshEqualityPantsCappedSectorFibresWave44 (cappedSectorAngle)
open CutMeshPlanarNormalAllChamberArcs CutMeshPlanarNormalChamberSourceDisk
open CutMeshPlanarNormalChordLine CutMeshPlanarNormalDiskChambers CutMeshPlanarNormalFiniteDiskAssembly
open CutMeshPlanarNormalLevelWindow CutMeshPlanarNormalNormalizedChamberDisk
open CutMeshPlanarNormalNormalizedSectorSource CutMeshPlanarNormalSphereCapInversion
open G4AnnulusNormalizedRadialSide

variable {Y : Type} [TopologicalSpace Y] {v e f b : ℕ}
variable {K : CWComplex (univ : Set Y)} {M : SurfaceMesh v e f b} {removed : Finset (Fin e)}
variable {ι : Type} [Finite ι] {p q : ι → ℂ} {r : ι → ℝ}
variable {F : ∀ i, (LevelInterval (r i) × unitInterval) ≃ₜ ↥(closedBand (p i) (q i) (r i))}
variable {hr : ∀ i, 0 < r i}
variable {hR : ∀ i t u, (F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1}
variable {orders : ChamberOrders F hr} {capped : ChamberIndex p q r → Bool}
variable {A : ChamberSourceDisk hR orders capped}
variable {g : ChamberSector orders → unitInterval → unitInterval} {hm : ∀ j, Monotone (g j)}
variable {N : NormalizedChamberDisk A g hm}

private theorem sector_value_mem_chamber (cap : (ι → Bool) → Set ℂ)
    (s : ChamberIndex p q r) (U : ChamberTarget A g hm cap s)
    (j : Fin ((orders s).marks.length + 1)) (x : NormalizedSectorSource (capped s) (g ⟨s, j⟩)) :
    U.map j x ∈ closure (strictChamber p q r s.val) := by
  have hx : U.map j x ∈ ⋃ l, range (U.map l) := mem_iUnion.mpr ⟨j, mem_range_self x⟩
  rw [U.chamber_range] at hx
  exact hx.1

/-- Every collision of sector points reads as equality in the original
forest quotient. Distinct chambers, positive radii and inner faces use
the disjointness, paired radial sides and compressed-gap tests. -/
theorem forest_class_of_sector_collision
    (R : CellRealization K M) (J : TreeCut R removed ≃ₜ N.Source) (marks : MarkedForestArcs R J)
    (hlevel : ∀ i t u, chordSide (p i) (q i) (F i (t, u)).val = t.val)
    (hd : Pairwise fun i j => Disjoint (closedBand (p i) (q i) (r i)) (closedBand (p j) (q j) (r j)))
    (hpq : ∀ i, p i ≠ q i)
    (cap : (ι → Bool) → Set ℂ) (U : ∀ s, ChamberTarget A g hm cap s)
    (hcompression : ∀ s, capped s = true →
      ∃ (n : ℕ) (a d : Fin (n + 1) → unitInterval) (had : ∀ i, a i < d i),
        ∀ j, g ⟨s, j⟩ = cappedSectorAngle a d had (orders s).marks j (A.angleChart ⟨s, j⟩))
    (P : N.Source → OnePoint ℂ)
    (hpatch : ∀ j x, P (familyPatchPoint N.attach j x) = includeComplex ((U j.1).map j.2 x))
    (hg : ∀ j, Continuous (g j))
    (j k : ChamberSector orders) (x : NormalizedSectorSource (capped j.1) (g j))
    (y : NormalizedSectorSource (capped k.1) (g k))
    (he : P (familyPatchPoint N.attach j x) = P (familyPatchPoint N.attach k y)) :
    normalizedForestClass R J (familyPatchPoint N.attach j x) =
      normalizedForestClass R J (familyPatchPoint N.attach k y) := by
  rw [hpatch, hpatch] at he
  have hxy := OnePoint.coe_eq_coe.mp he
  obtain ⟨s, j⟩ := j
  obtain ⟨s', k⟩ := k
  have hs : s = s' := by
    by_contra hne
    exact disjoint_left.mp (strictChamber_closure_disjoint p q r hr (fun h => hne (Subtype.ext h)))
      (sector_value_mem_chamber cap s (U s) j x) (hxy.symm ▸ sector_value_mem_chamber cap s' (U s') k y)
  subst s'
  obtain ⟨⟨t, u⟩, rfl⟩ := normalizedSectorParameter_surjective (g ⟨s, j⟩) (hg ⟨s, j⟩)
    (hm ⟨s, j⟩) (capped s) x
  obtain ⟨⟨t', v⟩, rfl⟩ := normalizedSectorParameter_surjective (g ⟨s, k⟩) (hg ⟨s, k⟩)
    (hm ⟨s, k⟩) (capped s) y
  rcases ((U s).fibre j k t u t' v).mp hxy with ⟨rfl, ⟨rfl, h⟩ | ⟨_, h⟩⟩
  · exact inner_forest_class_eq R J marks hlevel hd hpq s cap (U s) (hcompression s) j k u v h
  · exact radial_class_eq_of_frontier_angle R J marks hlevel hd hpq s cap (U s) j k t u v h

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsSectorClassReadout
