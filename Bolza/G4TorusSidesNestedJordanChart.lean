/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4TorusSidesJordanBanks
public import Bolza.G4TorusSidesAnnulusBank
import all Bolza.G4AmbientBridgeCylinderAnnulus
import Bolza.G4AnnularRemainderPlanarSewing
import Bolza.G4TorusSidesNestedRayCut

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4TorusSidesNestedJordanChart

open Set Metric Topology TauCeti
open PaperSkeleton.MetricPants.PlanarCrosscutExhaustion.Domain (inside inside_open)
open G4TorusSidesAnnulusBank G4TorusSidesJordanBanks
open G4AmbientBridgeCylinderAnnulus (planar_frontier level_mark)
open G4TorusSidesNestedRayCut (exists_nested_ray_cut)
open PeakTriple.AnnularHull (closedAnnulus)

/-- Read the bounded open side as the ambient interior of the hull. -/
theorem interior_hull_eq_inside {J : Set ℂ} (hJ : IsJordanCurve J) :
    interior (filledHull J) = inside J := by
  have hc := hJ.isClosed.isClosed_filledHull
  have hb := hJ.frontier_filledHull
  rw [hc.frontier_eq] at hb
  have hsub : interior (filledHull J) ⊆ filledHull J := interior_subset
  calc
    interior (filledHull J) = filledHull J \ (filledHull J \ interior (filledHull J)) :=
      (sdiff_sdiff_cancel_left hsub).symm
    _ = inside J := congrArg (fun R : Set ℂ => filledHull J \ R) hb

private theorem nested_frontier {I O : Set ℂ} (hI : IsJordanCurve I) (hO : IsJordanCurve O)
    (hn : filledHull I ⊆ inside O) :
    frontier (filledHull O \ inside I) = I ∪ O := by
  have hA := hO.isClosed.isClosed_filledHull.sdiff (inside_open hI)
  have hclose : closure (inside I) = filledHull I := hI.closure_filledHull_sdiff
  have hInt : interior (filledHull O \ inside I) = inside O \ filledHull I := by
    rw [Set.sdiff_eq, interior_inter, interior_hull_eq_inside hO, interior_compl,
      hclose, ← Set.sdiff_eq]
  rw [hA.frontier_eq, hInt]
  ext z
  constructor
  · rintro ⟨⟨hz, hzI⟩, hnot⟩
    by_cases hzO : z ∈ O
    · exact Or.inr hzO
    · have hf : z ∈ filledHull I := by
        by_contra he
        exact hnot ⟨⟨hz, hzO⟩, he⟩
      have he : z ∈ frontier (filledHull I) := by
        rw [hI.isClosed.isClosed_filledHull.frontier_eq, interior_hull_eq_inside hI]
        exact ⟨hf, hzI⟩
      exact Or.inl (hI.frontier_filledHull.subset he)
  · rintro (hz | hz)
    · have hf : z ∈ frontier (filledHull I) := hI.frontier_filledHull.symm.subset hz
      rw [hI.isClosed.isClosed_filledHull.frontier_eq, interior_hull_eq_inside hI] at hf
      exact ⟨⟨(hn hf.1).1, hf.2⟩, fun h => h.2 hf.1⟩
    · exact ⟨⟨subset_filledHull hz, fun hi => (hn hi.1).2 hz⟩, fun h => h.1.2 hz⟩

/-- The band between nested planar Jordan rims has closed product
coordinates with the inner rim at zero and the outer rim at one. -/
theorem exists_marked_nested_band {I O : Set ℂ} (hI : IsJordanCurve I) (hO : IsJordanCurve O)
    (hn : filledHull I ⊆ inside O) (hIn : I.Nonempty) (hOn : O.Nonempty) :
    ∃ E : unitInterval × UnitAddCircle ≃ₜ (filledHull O \ inside I : Set ℂ),
      level E 0 = I ∧ level E 1 = O := by
  obtain ⟨P, hPO, hPI⟩ := exists_nested_ray_cut hO hI hn
  obtain ⟨C⟩ := G4AnnularRemainderPlanarSewing.planar_annulus_of_cut P
  have hEq : closedAnnulus P = filledHull O \ inside I := by
    rw [closedAnnulus, hPO, hPI]
  let E := C.trans (Homeomorph.setCongr hEq)
  have hA := hO.isClosed.isClosed_filledHull.sdiff (inside_open hI)
  have hd : Disjoint I O := disjoint_left.mpr (fun _ hi ho => (hn (subset_filledHull hi)).2 ho)
  exact level_mark E hI.isClosed hO.isClosed hd hIn hOn
    ((planar_frontier hA E).symm.trans (nested_frontier hI hO hn))

end Bolza.G4TorusSidesNestedJordanChart
