/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.DoubleDecomposition.CuffCurve
public import Bolza.ThetaFamily.DoubleDecomposition.SideArea
public import Bolza.ThetaFamily.DoubleCuffs

@[expose] public section
noncomputable section

namespace Bolza.ThetaFamily.DoubleDecomposition.ThetaDecomposition

open Set Topology
open PaperSkeleton.Model PaperSkeleton.Geodesics PaperSkeleton.Theta
open ThetaFamily.CuffCircle ThetaFamily.Double ThetaFamily.DoubleTopology
open ThetaFamily.DoubleCuffs
open ThetaFamily.DoubleDecomposition.SewnSides
open ThetaFamily.DoubleDecomposition.SideArea
open ThetaFamily.DoubleDecomposition.CuffCurve
open ThetaFamily.OrbitSurface.ClosedDouble
open ThetaFamily.OrbitSurface.ConcreteAtlas
open ThetaFamily.OrbitSurface.DoubleArea

variable (l : Lengths) (t : Triple)

/-- The genus-two object supplied by the closed-double construction. -/
def surface : GenusTwo :=
  ⟨closedDoubleSurface l t, closedDouble_hasGenusTwo l t⟩

/-- The open copy of one pants in the packed surface. -/
def closedDoubleSide (b : Bool) : Set (closedDoubleSurface l t).carrier :=
  closedDoubleHomeomorph l t ⁻¹' sewnSide (thetaHexagon l) t b

theorem closedDoubleCuffs_disjoint :
    Pairwise (fun i j => Disjoint (range (closedDoubleCuff l t i).path)
      (range (closedDoubleCuff l t j).path)) := by
  intro i j hij
  rw [closedDoubleCuff_range, closedDoubleCuff_range]
  apply disjoint_left.mpr
  rintro x ⟨u, hu⟩ ⟨v, hv⟩
  have he : cuffParam (thetaHexagon l) j v = cuffParam (thetaHexagon l) i u :=
    (incl_closedEmbedding (thetaHexagon l) t false).injective (hv.trans hu.symm)
  exact (disjoint_left.mp (cuffParam_disjoint (thetaHexagon l) hij))
    (mem_range_self u) ⟨v, he⟩

theorem closedDoubleSides_complement :
    closedDoubleSide l t false ∪ closedDoubleSide l t true =
      (⋃ i, range (closedDoubleCuff l t i).path)ᶜ := by
  simp only [closedDoubleSide, ← preimage_union, sewnSides_complement, preimage_compl,
    sewnCuffs, preimage_iUnion, closedDoubleCuff_range]

theorem closedDoubleSide_frontier (b : Bool) :
    frontier (closedDoubleSide l t b) = ⋃ i, range (closedDoubleCuff l t i).path := by
  rw [closedDoubleSide, ← (closedDoubleHomeomorph l t).preimage_frontier, frontier_sewnSide,
    sewnCuffs, preimage_iUnion]
  simp only [closedDoubleCuff_range]

theorem closedDoubleSide_closure_pants (b : Bool) :
    Nonempty (closure (closedDoubleSide l t b) ≃ₜ pantsRegion) := by
  let e := closedDoubleHomeomorph l t
  let U := sewnSide (thetaHexagon l) t b
  obtain ⟨p⟩ := sewnSide_closure_pants (thetaHexagon l) t b
  exact ⟨(Homeomorph.setCongr (e.preimage_closure U).symm).trans
    ((e.subtype (fun _ => Iff.rfl)).trans p)⟩

/-- The balanced cut by the three actual cuffs of the sewn double. -/
def closedDoubleBalancedCut : BalancedCut (closedDoubleSurface l t) where
  count := 3
  count_eq := Or.inr rfl
  curves := closedDoubleCuff l t
  disjoint := closedDoubleCuffs_disjoint l t
  side := closedDoubleSide l t
  sides_disjoint := by
    apply disjoint_left.mpr
    intro x hx hy
    exact disjoint_left.mp (sewnSides_disjoint (thetaHexagon l) t) hx hy
  openSide b := (sewnSide_open (thetaHexagon l) t b).preimage
    (closedDoubleHomeomorph l t).continuous
  connectedSide b := (closedDoubleHomeomorph l t).isConnected_preimage.mpr
    (sewnSide_connected (thetaHexagon l) t b)
  complement := closedDoubleSides_complement l t
  boundsEachSide := closedDoubleSide_frontier l t
  halfArea := closedDouble_open_side_half_area l t

/-- The doubly sewn pants supply the required labelled theta decomposition. -/
theorem closedDouble_thetaDecomposition : Nonempty (ThetaDecomposition (surface l t) l) := by
  refine ⟨⟨closedDoubleBalancedCut l t, rfl, ?_, closedDoubleSide_closure_pants l t⟩⟩
  intro i
  change (closedDoubleCuff l t i).length = l.val i
  exact closedDoubleCuff_length l t i

end Bolza.ThetaFamily.DoubleDecomposition.ThetaDecomposition
