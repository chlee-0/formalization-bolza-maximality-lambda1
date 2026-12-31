/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalActualChamberEnds
import Bolza.CutMeshPlanarNormalRoundPartition
import Mathlib.Topology.Connected.Clopen
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalChamberRimContact

open Set Metric Topology
open ThinPartFermi (Plane)
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshEqualityPantsArcAttachment (Disk)
open PaperSkeleton.BersDraft.CutMeshEqualityPantsDisk PaperSkeleton.BersDraft.CutMeshEqualityPantsEdgeInterval
open CutMeshPlanarNormalRim CutMeshPlanarNormalBridgeRim CutMeshPlanarNormalMarkedCircle
open CutMeshPlanarNormalForestWindows CutMeshPlanarNormalCircleChords CutMeshPlanarNormalChordLine
open CutMeshPlanarNormalDiskChambers CutMeshPlanarNormalChamberFrontier CutMeshPlanarNormalChamberEnds
open CutMeshPlanarNormalActualChamberEnds CutMeshPlanarNormalBandWindowMatch CutMeshPlanarNormalLevelWindow

variable {Y : Type} [TopologicalSpace Y] {v e f b : ℕ}
variable {K : CWComplex (univ : Set Y)} {M : SurfaceMesh v e f b} {removed : Finset (Fin e)}

/-- The closed bands and closed chamber pieces cover the full round disk. -/
theorem bands_and_closed_chambers_cover {ι : Type*} (p q : ι → ℂ) (r : ι → ℝ)
    (hr : ∀ i, 0 < r i) :
    (⋃ i, closedBand (p i) (q i) (r i)) ∪ (⋃ c, closure (strictChamber p q r c)) =
      closedBall (0 : ℂ) 1 := by
  ext z
  constructor
  · rintro (h | h)
    · obtain ⟨i, hi⟩ := mem_iUnion.mp h
      exact hi.1
    · obtain ⟨c, hc⟩ := mem_iUnion.mp h
      exact closure_minimal (fun x (hx : x ∈ strictChamber p q r c) => hx.1) isClosed_closedBall hc
  · intro hz
    by_cases h : z ∈ ⋃ i, closedBand (p i) (q i) (r i)
    · exact Or.inl h
    · have hmem : z ∈ closedBall (0 : ℂ) 1 \ ⋃ i, closedBand (p i) (q i) (r i) := ⟨hz, h⟩
      obtain ⟨c, hc⟩ := connectedComponentIn_eq_strictChamber p q r hr hmem
      have hs : z ∈ strictChamber p q r c := by rw [← hc]; exact mem_connectedComponentIn hmem
      exact Or.inr (mem_iUnion.mpr ⟨c, subset_closure hs⟩)

private theorem band_end_meets_rim (R : CellRealization K M) (E : TreeCut R removed ≃ₜ Disk)
    (hE : ∀ z : TreeCut R removed, (E z).val ∈ sphere (0 : Plane) 1 ↔ z ∈ retainedRim R removed)
    (p q : RetainedSlot M removed) {r : ℝ} (B : BandWindowMatch R E hE p q r) (c : Bool) :
    let P := roundPoint (circleMidpoint R E hE p)
    let Q := roundPoint (circleMidpoint R E hE q)
    ∃ z ∈ sphere (0 : ℂ) 1, z ∈ bandEnd P Q B.width c := by
  let P := roundPoint (circleMidpoint R E hE p)
  let Q := roundPoint (circleMidpoint R E hE q)
  have he : -B.width ≤ B.width := (neg_nonpos.mpr B.positive.le).trans B.positive.le
  have hlevel (t : LevelInterval B.width) :
      chordSide P Q (roundSlot R E hE p (edgeInterval.symm (B.leftParam t))) = t.val := B.left_level t
  cases c
  · let t : LevelInterval B.width := ⟨-B.width, le_rfl, he⟩
    let z := roundSlot R E hE p (edgeInterval.symm (B.leftParam t))
    have hz : z ∈ sphere (0 : ℂ) 1 := roundSlot_mem_sphere R E hE p _
    refine ⟨z, hz, sphere_subset_closedBall hz, ?_⟩
    change -chordSide P Q z = B.width
    have ht : chordSide P Q z = -B.width := hlevel t
    rw [ht, neg_neg]
  · let t : LevelInterval B.width := ⟨B.width, he, le_rfl⟩
    let z := roundSlot R E hE p (edgeInterval.symm (B.leftParam t))
    have hz : z ∈ sphere (0 : ℂ) 1 := roundSlot_mem_sphere R E hE p _
    exact ⟨z, hz, sphere_subset_closedBall hz, hlevel t⟩

/-- Every nonempty complementary chamber reaches the round rim. A
frontier point on a band end gives the entire transverse segment,
and its labelled slot endpoints lie on the rim. -/
theorem actual_chamber_closure_meets_rim (R : CellRealization K M) (E : TreeCut R removed ≃ₜ Disk)
    (hE : ∀ z : TreeCut R removed, (E z).val ∈ sphere (0 : Plane) 1 ↔ z ∈ retainedRim R removed)
    {ι : Type*} [Finite ι] (p q : ι → RetainedSlot M removed) (r : ι → ℝ)
    (B : ∀ i, BandWindowMatch R E hE (p i) (q i) (r i)) (hpq : ∀ i, p i ≠ q i) :
    let m := roundPoint ∘ circleMidpoint R E hE
    let P := m ∘ p
    let Q := m ∘ q
    let w := fun i => (B i).width
    (Pairwise fun i j => Disjoint (closedBand (P i) (Q i) (w i)) (closedBand (P j) (Q j) (w j))) →
    ∀ c : ι → Bool, (strictChamber P Q w c).Nonempty →
      ∃ z ∈ sphere (0 : ℂ) 1, z ∈ closure (strictChamber P Q w c) := by
  let m := roundPoint ∘ circleMidpoint R E hE
  let P := m ∘ p
  let Q := m ∘ q
  let w (i : ι) := (B i).width
  change (Pairwise fun i j => Disjoint (closedBand (P i) (Q i) (w i))
    (closedBand (P j) (Q j) (w j))) → ∀ c, (strictChamber P Q w c).Nonempty →
      ∃ z ∈ sphere (0 : ℂ) 1, z ∈ closure (strictChamber P Q w c)
  intro hd c hc
  have hne (i : ι) : P i ≠ Q i := fun h => hpq i
    (CutMeshPlanarNormalRoundPartition.circle_midpoint_injective R E hE (roundPoint_injective h))
  have hS := closure_strictChamber_eq_weak P Q w c hc
  have hproper : closure (strictChamber P Q w c) ≠ univ := by
    intro he
    have hx : (2 : ℂ) ∈ closure (strictChamber P Q w c) := by rw [he]; exact mem_univ _
    rw [hS] at hx
    have hx' := mem_closedBall_zero_iff.mp hx.1
    norm_num [Complex.norm_two] at hx'
  obtain ⟨x, hx⟩ := nonempty_frontier_iff.mpr ⟨hc.mono subset_closure, hproper⟩
  rw [hS, frontier_weakChamber P Q w c hne] at hx
  have hxc : x ∈ closure (strictChamber P Q w c) := by rw [hS]; exact hx.1
  rcases hx.2 with hR | hEq
  · exact ⟨x, hR, hxc⟩
  obtain ⟨i, hi⟩ := mem_iUnion.mp hEq
  have hxe : x ∈ bandEnd (P i) (Q i) (w i) (c i) := ⟨hx.1.1, hi⟩
  obtain ⟨d, ⟨_, _, he⟩, _⟩ := actual_bandEnds_chambers R E hE p q r B hpq hd i (c i)
  have hxd : x ∈ closure (strictChamber P Q w d) := by
    have hm : x ∈ closure (strictChamber P Q w d) ∩ closedBand (P i) (Q i) (w i) := by
      rw [he]
      exact hxe
    exact hm.1
  have hdc : d = c := by
    by_contra hne
    exact Set.disjoint_left.mp (strictChamber_closure_disjoint P Q w (fun i => (B i).positive) hne) hxd hxc
  obtain ⟨z, hzR, hzE⟩ := band_end_meets_rim R E hE (p i) (q i) (B i) (c i)
  have hz : z ∈ closure (strictChamber P Q w d) ∩ closedBand (P i) (Q i) (w i) := by
    rw [he]
    exact hzE
  have hz' : z ∈ closure (strictChamber P Q w d) := hz.1
  rw [hdc] at hz'
  exact ⟨z, hzR, hz'⟩

end Bolza.CutMeshPlanarNormalChamberRimContact
