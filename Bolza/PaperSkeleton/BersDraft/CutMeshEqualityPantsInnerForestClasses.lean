/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsRadialClass
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsSectorCircleFibre
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsCappedSectorFibresWave44

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsInnerForestClasses

open Set Metric Topology
open CutMeshBase CutMeshCellRealization CutMeshEqualityPantsDisk CutMeshEqualityPantsCircleInterval
open CutMeshEqualityPantsChamberTargets CutMeshEqualityPantsRadialClass
open CutMeshEqualityPantsSectorTurnWave44 CutMeshEqualityPantsSectorCircleFibre
open CutMeshEqualityPantsSectorGapConstancy
open CutMeshEqualityPantsCappedSectorFibresWave44 (cappedSectorAngle)
open CutMeshPlanarNormalAllChamberArcs CutMeshPlanarNormalChamberSourceDisk
open CutMeshPlanarNormalChordLine CutMeshPlanarNormalCuffAngularLength CutMeshPlanarNormalDiskChambers
open CutMeshPlanarNormalLevelWindow CutMeshPlanarNormalNormalizedChamberDisk
open G4AnnulusNormalizedRadialSide G4AnnulusSlotIncidence
open PeakMarkedChart.AnnularSlit (angle)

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

/-- The inner faces of a chamber identify original forest classes
along precisely the collapses used by the target fibre test. -/
theorem inner_forest_class_eq
    (R : CellRealization K M) (J : TreeCut R removed ≃ₜ N.Source) (marks : MarkedForestArcs R J)
    (hlevel : ∀ i t u, chordSide (p i) (q i) (F i (t, u)).val = t.val)
    (hd : Pairwise fun i j => Disjoint (closedBand (p i) (q i) (r i)) (closedBand (p j) (q j) (r j)))
    (hpq : ∀ i, p i ≠ q i)
    (s : ChamberIndex p q r) (cap : (ι → Bool) → Set ℂ) (U : ChamberTarget A g hm cap s)
    (hcompression : capped s = true →
      ∃ (n : ℕ) (a d : Fin (n + 1) → unitInterval) (had : ∀ i, a i < d i),
        ∀ j, g ⟨s, j⟩ = cappedSectorAngle a d had (orders s).marks j (A.angleChart ⟨s, j⟩))
    (j k : Fin ((orders s).marks.length + 1)) (u v : unitInterval)
    (he : capped s = false ∨ angle (g ⟨s, j⟩ u) = angle (g ⟨s, k⟩ v)) :
    normalizedForestClass R J (radialSide N ⟨s, j⟩ u 0) =
      normalizedForestClass R J (radialSide N ⟨s, k⟩ v 0) := by
  let I := Fin ((orders s).marks.length + 1)
  let θ (i : I) := sectorTurn (orders s).marks i (A.angleChart ⟨s, i⟩)
  let f (i : I) (x : unitInterval) := normalizedForestClass R J (radialSide N ⟨s, i⟩ x 0)
  have hθ (i : I) : Continuous (θ i) :=
    sectorTurn_continuous (orders s).marks i (A.angleChart ⟨s, i⟩)
  have hcover : ∀ x, ∃ (i : I) (y : unitInterval), θ i y = x :=
    sectorTurn_cover (orders s).marks (fun i => A.angleChart ⟨s, i⟩)
  have hagree (i l : I) (x y : unitInterval)
      (ha : angle (θ i x) = angle (θ l y)) : f i x = f l y := by
    have hread (i : I) (x : unitInterval) :
        circlePoint (orders s).marks.start + angle (θ i x) = circlePoint (A.angleChart ⟨s, i⟩ x).val :=
      sectorTurn_angle (orders s).marks i (A.angleChart ⟨s, i⟩) x
    exact radial_class_eq_of_frontier_angle R J marks hlevel hd hpq s cap U i l 0 x y
      ((hread i x).symm.trans ((congrArg (fun w => circlePoint (orders s).marks.start + w) ha).trans (hread l y)))
  have hlocal (i : I) (x y : unitInterval)
      (hx : capped s = false ∨ g ⟨s, i⟩ x = g ⟨s, i⟩ y) : f i x = f i y :=
    congrArg (normalizedForestClass R J)
      ((radialSide_contact_same N ⟨s, i⟩ 0 x 0 y).mpr ⟨rfl, Or.inl ⟨rfl, hx⟩⟩)
  by_cases hc : capped s = false
  · exact sector_value_fibre θ hθ f hcover
      (fun i l x y h => hagree i l x y (congrArg angle h))
      (fun _ => 0) (fun _ _ _ => le_rfl) (fun i x y _ => hlocal i x y (Or.inl hc)) j k u v rfl
  · have ht : capped s = true := by
      cases h : capped s
      · exact (hc h).elim
      · rfl
    obtain ⟨_, a, d, had, h⟩ := hcompression ht
    let φ := cuffAngle a d had
    have hφ (i : I) (x : unitInterval) : g ⟨s, i⟩ x = φ (θ i x) := congrFun (h i) x
    have he' := he.resolve_left hc
    rw [hφ j u, hφ k v] at he'
    exact sector_circle_fibre θ hθ f hcover hagree φ (cuffAngle_monotone a d had)
      (cuffAngle_zero a d had) (cuffAngle_one a d had)
      (fun i x y h => hlocal i x y (Or.inr ((hφ i x).trans (h.trans (hφ i y).symm)))) j k u v he'

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsInnerForestClasses
