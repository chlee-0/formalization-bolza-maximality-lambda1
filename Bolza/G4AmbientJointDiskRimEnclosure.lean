/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4AmbientJointDiskRimBandPieces
import Bolza.G4AmbientJointDiskRimInterfaces
import Bolza.G4TorusSidesNestedJordanChart

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AmbientJointDiskRimEnclosure

open Set TauCeti
open G4AmbientJointDiskRimBandPieces (pieces pieces_geometry piece_rim_subset)
open G4AmbientJointDiskRimCyclicSplices (FourSectorPaths hull_overlap_on_rims)
open G4AmbientJointDiskRimInterfaces (band_interfaces rim_in_closure_of_outer_side)
open G4AmbientJointDiskRimPushedCycle (PushedCycle marks)
open G4AmbientJointDiskRimSewing (filledHull_of_sewn_band)
open G4TorusSidesJordanBanks (filledHull_marked_banks)
open G4TorusSidesNestedJordanChart (interior_hull_eq_inside)
open PaperSkeleton.MetricPants.PlanarCrosscutExhaustion.Domain (inside)

private theorem lower_compact {W T : Set ℂ} (P : G4AmbientJointDiskRimBandPieces.Piece W T) :
    IsCompact P.inner := (filledHull_marked_banks P.innerJordan).1

/-- Glue the old inner disk to the four lower collar pieces. The
resulting filled Jordan hull is contained in the outer open disk,
with the old region in its interior. -/
theorem pushed_cycle_encloses {W T Ω Γ I O : Set ℂ} {D : FourSectorPaths W T Ω Γ}
    (E : PushedCycle D) (hJ : IsJordanCurve E.rim) (hI : IsCompact I) (hIn : I.Nonempty)
    (hO : IsOpen O) (hIO : I ⊆ O) (hWO : W ⊆ O)
    (hcover : O ⊆ I ∪ Ω) (hIT : I ∩ Ω ⊆ T) (houter : Ω \ O ⊆ Γ)
    (hmarks : Disjoint I (marks D)) :
    I ⊆ interior (filledHull E.rim) ∧ filledHull E.rim ⊆ O := by
  let P := pieces E
  let K (i : Fin 4) := (P i).hull
  let L (i : Fin 4) := (P i).inner
  let R (i : Fin 4) := (P i).newArc
  let H (i : Fin 4) := (P i).outer
  let B := I ∪ ⋃ i, L i
  let C := ⋃ i, H i
  obtain ⟨hΩ, hR, hd, ha⟩ := pieces_geometry E
  change (⋃ i, K i) = Ω at hΩ
  change (⋃ i, R i) = E.rim at hR
  have hK (i : Fin 4) : K i ⊆ Ω := fun z hz => hΩ.subset (mem_iUnion.mpr ⟨i, hz⟩)
  have hL (i : Fin 4) : L i ⊆ K i := subset_union_left.trans (P i).cover.subset
  have hH (i : Fin 4) : H i ⊆ K i := subset_union_right.trans (P i).cover.subset
  have hIT' (i : Fin 4) : I ∩ K i ⊆ T := (inter_subset_inter_right _ (hK i)).trans hIT
  have hKmeet (i j : Fin 4) (hne : i ≠ j) :
      K i ∩ K j ⊆ (P i).sector ∩ (P j).sector :=
    hull_overlap_on_rims (P i).jordan (P j).jordan (hd i j hne)
  have hLtrace (i j : Fin 4) (hne : i ≠ j) : L i ∩ K j ⊆ T := by
    intro z hz
    have h₁ := (hKmeet i j hne ⟨hL i hz.1, hz.2⟩).1
    have h₂ := (P i).innerTrace.subset ⟨hz.1, h₁⟩
    exact ((P i).trace.symm.subset h₂).1
  have hIR : Disjoint I (⋃ i, R i) := by
    apply disjoint_left.mpr
    intro z hz hRz
    obtain ⟨i, hi⟩ := mem_iUnion.mp hRz
    have hn : z ∈ K i := hL i (subset_filledHull (Or.inl hi : z ∈ R i ∪ (P i).oldArc))
    have ht := (P i).trace.subset ⟨hIT' i ⟨hz, hn⟩, hn⟩
    have hg := piece_rim_subset E i ((P i).oldOnRim ht)
    exact disjoint_left.mp hmarks hz (E.rim_hits_old ⟨hR.subset hRz, hg⟩)
  obtain ⟨hIB, hBC⟩ := band_interfaces K L H (fun i => (P i).oldArc) R
    hH (fun i => (P i).meet) hIT' hLtrace (fun i => (P i).trace.subset)
    (fun i => (P i).outerTrace) hIR
  have hIavoid (i : Fin 4) : Disjoint I (interior (K i)) := by
    change Disjoint I (interior (filledHull (P i).sector))
    rw [interior_hull_eq_inside (P i).jordan]
    exact disjoint_left.mpr fun z hz hi =>
      hi.2 ((P i).oldOnRim ((P i).trace.subset ⟨hIT' i ⟨hz, hi.1⟩, hi.1⟩))
  have hOther (i j : Fin 4) (hne : i ≠ j) : Disjoint (K i) (interior (K j)) := by
    change Disjoint (K i) (interior (filledHull (P j).sector))
    rw [interior_hull_eq_inside (P j).jordan]
    exact disjoint_left.mpr fun z hi hj => hj.2 (hKmeet i j hne ⟨hi, hj.1⟩).2
  have hexterior := rim_in_closure_of_outer_side K L (fun i => (P i).outerRim) R
    (fun i => (P i).outerJordan) hH hL hIavoid hOther (fun i => (P i).meet)
    (fun i => subset_union_left)
  have hBO : B ⊆ O := by
    rintro z (hz | hz)
    · exact hIO hz
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hz
      by_contra hn
      have hk := hL i hi
      have hg := houter ⟨hK i hk, hn⟩
      have hb : z ∈ (P i).sector := Classical.byContradiction fun h =>
        disjoint_left.mp (ha i) ⟨hk, h⟩ hg
      exact hn (hWO ((P i).oldInWindow ((P i).innerTrace.subset ⟨hi, hb⟩)))
  have hBOC : O ⊆ B ∪ C := by
    intro z hz
    rcases hcover hz with hi | ho
    · exact Or.inl (Or.inl hi)
    · obtain ⟨i, hi⟩ := mem_iUnion.mp (hΩ.symm.subset ho)
      rcases (P i).cover.symm.subset hi with hl | hh
      · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨i, hl⟩))
      · exact Or.inr (mem_iUnion.mpr ⟨i, hh⟩)
  have hBc : IsCompact B := hI.union (isCompact_iUnion fun i => lower_compact (P i))
  have hCompactC : IsCompact C := isCompact_iUnion fun i =>
    (filledHull_marked_banks (P i).outerJordan).1
  have hCc : IsClosed C := hCompactC.isClosed
  have hBd : B ∩ C = E.rim := hBC.trans hR
  have hExt : E.rim ⊆ closure (C \ B) := hR.symm.subset.trans hexterior
  obtain ⟨hEq, hInR⟩ := filledHull_of_sewn_band hJ hBc hCc hO hBO hBOC hIB hIn hBd hExt
  exact ⟨hInR, hEq.symm.subset.trans hBO⟩

end Bolza.G4AmbientJointDiskRimEnclosure
