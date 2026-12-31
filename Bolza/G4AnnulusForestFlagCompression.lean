/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4AnnulusForestFlagPlacement
public import Bolza.G4AnnulusSectorTurn
public import Bolza.G4AnnulusSlotEndpointContact

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AnnulusForestFlagCompression

open Set Metric Topology Convexity
open ThinPartFermi (Plane)
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshEqualityPantsArcAttachment (leftPoint rightPoint)
open PaperSkeleton.BersDraft.CutMeshEqualityPantsDisk
open CutMeshPlanarNormalAllChamberArcs CutMeshPlanarNormalBandSourceDisk
open CutMeshPlanarNormalChamberSectorOrder CutMeshPlanarNormalChamberSourceDisk CutMeshPlanarNormalChordLine
open CutMeshPlanarNormalCuffAngularLength CutMeshPlanarNormalDiskChambers CutMeshPlanarNormalEndpoint
open CutMeshPlanarNormalFiniteDiskCharts CutMeshPlanarNormalForestWindows
open CutMeshPlanarNormalLevelWindow CutMeshPlanarNormalNormalizedChamberDisk CutMeshPlanarNormalRim
open G4AnnulusForestFlagPlacement G4AnnulusForestSlotCoordinates G4AnnulusNormalizedRadialSide
open G4AnnulusSectorTreeCutRim G4AnnulusSectorTurn

local notation "RoundDisk" => PaperSkeleton.BersDraft.HyperellipticQuotientSphereTwoCells.Disk
local notation "PlanarDisk" => PaperSkeleton.BersDraft.CutMeshEqualityPantsArcAttachment.Disk

variable {Y : Type} [TopologicalSpace Y] {v e f b : ℕ}
variable {K : CWComplex (univ : Set Y)} {M : SurfaceMesh v e f b} {removed : Finset (Fin e)}
variable {R : CellRealization K M} {E : TreeCut R removed ≃ₜ PlanarDisk}
variable {ι : Type} [Finite ι] {p q : ι → ℂ} {r : ι → ℝ}
variable {F : ∀ i, (LevelInterval (r i) × unitInterval) ≃ₜ ↥(closedBand (p i) (q i) (r i))}
variable {hr : ∀ i, 0 < r i}
variable {hR : ∀ i t u, (F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1}
variable {orders : ChamberOrders F hr} {capped : ChamberIndex p q r → Bool}
variable {A : ChamberSourceDisk hR orders capped}
variable {g : ChamberSector orders → unitInterval → unitInterval} {hm : ∀ j, Monotone (g j)}
variable {N : NormalizedChamberDisk A g hm}
variable {I : Type} [Fintype I] [Nonempty I]

private theorem cuffAngle_eq_of_gap_image (a d : I → unitInterval) (had : ∀ i, a i < d i)
    (θ : unitInterval → unitInterval) (hc : Continuous θ) (hmθ : Monotone θ)
    {u v : unitInterval} (huv : u ≤ v)
    (hgap : ∀ w ∈ Icc u v, ∀ i, θ w ∉ Ioo (a i) (d i)) :
    cuffAngle a d had (θ u) = cuffAngle a d had (θ v) := by
  rcases eq_or_lt_of_le (hmθ huv) with h | h
  · exact congrArg (cuffAngle a d had) h
  apply (cuffAngle_eq_iff a d had h).mpr
  intro i
  by_cases h₀ : d i ≤ θ u
  · exact Or.inl h₀
  right
  by_contra h₁
  have hmax : max (a i).val (θ u).val < min (d i).val (θ v).val :=
    max_lt_iff.mpr ⟨lt_min_iff.mpr ⟨had i, lt_of_not_ge h₁⟩,
      lt_min_iff.mpr ⟨lt_of_not_ge h₀, h⟩⟩
  obtain ⟨z, hz₀, hz₁⟩ := exists_between hmax
  let w : unitInterval := ⟨z, ((a i).property.1.trans (le_max_left _ _)).trans hz₀.le,
    (hz₁.le.trans (min_le_left _ _)).trans (d i).property.2⟩
  have hu : θ u ∈ θ '' Icc u v := ⟨u, ⟨le_rfl, huv⟩, rfl⟩
  have hv : θ v ∈ θ '' Icc u v := ⟨v, ⟨huv, le_rfl⟩, rfl⟩
  have hp : IsPreconnected (θ '' Icc u v) := isPreconnected_Icc.image θ hc.continuousOn
  have hw := hp.ordConnected.out hu hv (show w ∈ Icc (θ u) (θ v) from
    ⟨(le_max_right _ _).trans hz₀.le, hz₁.le.trans (min_le_right _ _)⟩)
  obtain ⟨t, ht, htw⟩ := hw
  apply hgap t ht i
  rw [htw]
  exact ⟨(le_max_left _ _).trans_lt hz₀, hz₁.trans_le (min_le_left _ _)⟩

/-- Moving along the original rim tail and its transverse half-side
preserves the compressed mark when their trace avoids the open cuff
intervals. The forest flag then has its original position and image. -/
theorem forestFlag_capped_placement
    (hE : ∀ z : TreeCut R removed, (E z).val ∈ sphere (0 : Plane) 1 ↔ z ∈ retainedRim R removed)
    (hlevel : ∀ i t u, chordSide (p i) (q i) (F i (t, u)).val = t.val)
    (hd : Pairwise fun i k => Disjoint (closedBand (p i) (q i) (r i)) (closedBand (p k) (q k) (r k)))
    (hpq : ∀ i, p i ≠ q i)
    {i : ι} {bit : Bool} {L : LevelInterval (r i) ≃ₜ QuarterWindow}
    (S : ForestSlot N i bit L) (side : Bool) (flag : RimEnd M removed)
    (tail : unitInterval → RoundDisk) (hc : Continuous tail)
    (hrim : ∀ t, (tail t).val ∈ sphere (0 : ℂ) 1)
    (hfront : ∀ t, (tail t).val ∈ frontier (closure (strictChamber p q r (S.sector side).1.val)))
    (hstart : tail 0 = outerBandPoint F i bit (L.symm (tailCorner side)))
    (hend : (tail 1).val = roundSlot R E hE flag.1 (StdSimplex.single flag.2))
    (a d : I → unitInterval) (had : ∀ i, a i < d i) :
    let j := S.sector side
    let θ := sectorTurn (orders j.1).marks j.2 ∘ A.angleChart j
    g j = cuffAngle a d had ∘ θ →
    (∀ w, ((∃ t, A.attach.baseArc j w = leftPoint _ _ (tail t)) ∨
        ∃ t, A.attach.baseArc j w = rightPoint _ _ ⟨i, bit, L.symm (tailCorner side), t⟩) →
      ∀ k, θ w ∉ Ioo (a k) (d k)) →
    ∃ u, sectorTreeCutRim R E A hlevel j u = endPoint R flag ∧
      radialSide N j u 0 = S.arc (if side then 1 else 0) := by
  intro j θ hg hgap
  obtain ⟨u, hu, htrace⟩ := forestFlag_on_retracted_sector hE hlevel hd hpq S side flag tail hc hrim hfront hstart hend
  have hθ : StrictMono θ :=
    sectorTurn_affineChart_strictMono (orders j.1).marks j.2 (A.angleChart j) (A.angleChart_val j)
  have hθc : Continuous θ := (sectorTurn_continuous (orders j.1).marks j.2).comp (A.angleChart j).continuous
  have hconst : g j u = g j (S.angle side) := by
    rw [show g j = cuffAngle a d had ∘ θ from hg]
    rcases le_total (S.angle side) u with h | h
    · have hgap' (w : unitInterval) (hw : w ∈ Icc (S.angle side) u) : ∀ k, θ w ∉ Ioo (a k) (d k) := by
        have hw' : w ∈ uIcc (S.angle side) u := by rw [uIcc_of_le h]; exact hw
        exact hgap w (htrace w hw')
      exact (cuffAngle_eq_of_gap_image a d had θ hθc hθ.monotone h hgap').symm
    · have hgap' (w : unitInterval) (hw : w ∈ Icc u (S.angle side)) : ∀ k, θ w ∉ Ioo (a k) (d k) := by
        have hw' : w ∈ uIcc (S.angle side) u := by rw [uIcc_comm, uIcc_of_le h]; exact hw
        exact hgap w (htrace w hw')
      exact cuffAngle_eq_of_gap_image a d had θ hθc hθ.monotone h hgap'
  refine ⟨u, hu, ?_⟩
  rw [S.endpoints side]
  exact (G4AnnulusSlotEndpointContact.innerSlot_contact_iff N j j _ _).mpr ⟨rfl, Or.inr hconst⟩

/-- In a filled sector the original flag and the radial end give the
same tip as soon as the closed tail is read on that sector. -/
theorem forestFlag_filled_placement
    (hE : ∀ z : TreeCut R removed, (E z).val ∈ sphere (0 : Plane) 1 ↔ z ∈ retainedRim R removed)
    (hlevel : ∀ i t u, chordSide (p i) (q i) (F i (t, u)).val = t.val)
    (hd : Pairwise fun i k => Disjoint (closedBand (p i) (q i) (r i)) (closedBand (p k) (q k) (r k)))
    (hpq : ∀ i, p i ≠ q i)
    {i : ι} {bit : Bool} {L : LevelInterval (r i) ≃ₜ QuarterWindow}
    (S : ForestSlot N i bit L) (side : Bool) (flag : RimEnd M removed)
    (tail : unitInterval → RoundDisk) (hc : Continuous tail)
    (hrim : ∀ t, (tail t).val ∈ sphere (0 : ℂ) 1)
    (hfront : ∀ t, (tail t).val ∈ frontier (closure (strictChamber p q r (S.sector side).1.val)))
    (hstart : tail 0 = outerBandPoint F i bit (L.symm (tailCorner side)))
    (hend : (tail 1).val = roundSlot R E hE flag.1 (StdSimplex.single flag.2))
    (hfilled : capped (S.sector side).1 = false) :
    ∃ u, sectorTreeCutRim R E A hlevel (S.sector side) u = endPoint R flag ∧
      radialSide N (S.sector side) u 0 = S.arc (if side then 1 else 0) := by
  obtain ⟨u, hu, _⟩ := forestFlag_on_retracted_sector hE hlevel hd hpq S side flag tail hc hrim hfront hstart hend
  refine ⟨u, hu, ?_⟩
  rw [S.endpoints side]
  exact (G4AnnulusSlotEndpointContact.innerSlot_contact_iff N _ _ _ _).mpr ⟨rfl, Or.inl hfilled⟩

end Bolza.G4AnnulusForestFlagCompression
